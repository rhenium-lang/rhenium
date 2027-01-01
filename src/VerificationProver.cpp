#include "VerificationProver.h"

#include "PlatformThread.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cerrno>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <windows.h>
#include <chrono>
#include <random>
#else
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#endif
#include <filesystem>
#include <fstream>
#include <functional>
#include <limits>
#include <locale>
#include <memory>
#include <numeric>
#include <optional>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		using TermId = std::uint32_t;
		constexpr TermId InvalidTerm = 0;

		__extension__ using Int128  = __int128;
		__extension__ using UInt128 = unsigned __int128;

		constexpr Int128 kInt128Max = static_cast<Int128>((~UInt128{0}) >> 1);
		constexpr Int128 kInt128Min = -kInt128Max - 1;

		std::string FormatInt128(Int128 value)
		{
			if (value == 0)
				return "0";
			const bool negative = value < 0;
			UInt128    magnitude = negative ? (UInt128{0} - static_cast<UInt128>(value))
			                                : static_cast<UInt128>(value);
			std::string digits;
			while (magnitude != 0)
			{
				digits.push_back(static_cast<char>('0' + static_cast<unsigned>(magnitude % 10)));
				magnitude /= 10;
			}
			if (negative)
				digits.push_back('-');
			std::reverse(digits.begin(), digits.end());
			return digits;
		}

		bool FitsNonnegativeU64(Int128 value)
		{
			return value >= 0
			    && value <= static_cast<Int128>(std::numeric_limits<std::uint64_t>::max());
		}

		std::optional<Int128> Add128(Int128 a, Int128 b)
		{
			if ((b > 0 && a > kInt128Max - b) || (b < 0 && a < kInt128Min - b))
				return std::nullopt;
			return a + b;
		}

		std::optional<Int128> Sub128(Int128 a, Int128 b)
		{
			if ((b < 0 && a > kInt128Max + b) || (b > 0 && a < kInt128Min + b))
				return std::nullopt;
			return a - b;
		}

		std::optional<Int128> Neg128(Int128 a)
		{
			if (a == kInt128Min)
				return std::nullopt;
			return -a;
		}

		std::optional<Int128> Mul128(Int128 a, Int128 b)
		{
			if (a == 0 || b == 0)
				return Int128{0};
			const bool    negative = (a < 0) != (b < 0);
			const UInt128 abs_a    = a < 0 ? (UInt128{0} - static_cast<UInt128>(a))
			                               : static_cast<UInt128>(a);
			const UInt128 abs_b    = b < 0 ? (UInt128{0} - static_cast<UInt128>(b))
			                               : static_cast<UInt128>(b);
			const UInt128 limit = negative ? (static_cast<UInt128>(kInt128Max) + 1)
			                               : static_cast<UInt128>(kInt128Max);
			if (abs_a > limit / abs_b)
				return std::nullopt;
			const UInt128 product = abs_a * abs_b;
			return negative ? static_cast<Int128>(UInt128{0} - product)
			                : static_cast<Int128>(product);
		}

		Int128 ArithmeticShiftRight128(Int128 value, std::uint32_t shift)
		{
			if (shift == 0)
				return value;
			if (shift >= 128)
				return value < 0 ? Int128{-1} : Int128{0};
			if (value >= 0)
				return static_cast<Int128>(static_cast<UInt128>(value) >> shift);
			const UInt128 inv = ~static_cast<UInt128>(value);
			return static_cast<Int128>(~(inv >> shift));
		}

		Int128 FloorDiv128(Int128 numerator, Int128 denominator)
		{
			Int128 q = numerator / denominator;
			Int128 r = numerator % denominator;
			if (r < 0)
				--q;
			return q;
		}

		Int128 CeilDiv128(Int128 numerator, Int128 denominator)
		{
			Int128 q = numerator / denominator;
			Int128 r = numerator % denominator;
			if (r > 0)
				++q;
			return q;
		}

		struct Interval
		{
			bool   known = false;
			Int128 lower = 0;
			Int128 upper = 0;

			bool operator==(const Interval& other) const
			{
				return known == other.known && lower == other.lower && upper == other.upper;
			}

			static Interval Unknown() { return {}; }
			static Interval Exact(Int128 value) { return Interval{true, value, value}; }
		};

		// Sound IEEE-754 floating-point abstract domain.
		// Invariants:
		//  - `finite` implies `not_nan`.
		//  - `has_lower` implies `not_nan && std::isfinite(lower)`.
		//  - `has_upper` implies `not_nan && std::isfinite(upper)`.
		//  - `has_lower && has_upper && !empty` implies `lower <= upper && finite`.
		struct FloatRange
		{
			bool   empty     = false;
			bool   not_nan   = false;
			bool   finite    = false;
			bool   has_lower = false;
			bool   has_upper = false;
			double lower     = 0.0;
			double upper     = 0.0;

			bool Known() const { return empty || not_nan || finite || has_lower || has_upper; }
			bool IsExact() const
			{
				return !empty && finite && has_lower && has_upper && lower == upper;
			}

			bool operator==(const FloatRange& other) const
			{
				return empty == other.empty && not_nan == other.not_nan && finite == other.finite
				    && has_lower == other.has_lower && has_upper == other.has_upper
				    && (!has_lower || lower == other.lower)
				    && (!has_upper || upper == other.upper);
			}

			static FloatRange Unknown() { return {}; }
			static FloatRange Empty() { return FloatRange{true, true, true, false, false, 0.0, 0.0}; }
			static FloatRange Exact(double v)
			{
				if (std::isnan(v))
					return {};
				if (!std::isfinite(v))
					return FloatRange{false, true, false, false, false, 0.0, 0.0};
				return FloatRange{false, true, true, true, true, v, v};
			}
		};

		bool FloatRangeEqual(const FloatRange& a, const FloatRange& b)
		{
			return a.empty == b.empty && a.not_nan == b.not_nan && a.finite == b.finite
			    && a.has_lower == b.has_lower && a.has_upper == b.has_upper
			    && (!a.has_lower || a.lower == b.lower)
			    && (!a.has_upper || a.upper == b.upper);
		}

		FloatRange JoinFloatRanges(const FloatRange& a, const FloatRange& b)
		{
			if (a.empty)
				return b;
			if (b.empty)
				return a;
			FloatRange out;
			out.not_nan   = a.not_nan && b.not_nan;
			out.finite    = a.finite && b.finite;
			out.has_lower = a.has_lower && b.has_lower;
			out.has_upper = a.has_upper && b.has_upper;
			if (out.has_lower)
				out.lower = std::min(a.lower, b.lower);
			if (out.has_upper)
				out.upper = std::max(a.upper, b.upper);
			if (out.has_lower && out.has_upper && out.lower <= out.upper)
			{
				out.finite  = true;
				out.not_nan = true;
			}
			return out;
		}

		FloatRange IntersectFloatRanges(const FloatRange& a, const FloatRange& b)
		{
			if (a.empty || b.empty)
				return FloatRange::Empty();
			FloatRange out;
			out.not_nan   = a.not_nan || b.not_nan;
			out.finite    = a.finite || b.finite;
			out.has_lower = a.has_lower || b.has_lower;
			out.has_upper = a.has_upper || b.has_upper;
			if (a.has_lower && b.has_lower)
				out.lower = std::max(a.lower, b.lower);
			else if (a.has_lower)
				out.lower = a.lower;
			else if (b.has_lower)
				out.lower = b.lower;
			if (a.has_upper && b.has_upper)
				out.upper = std::min(a.upper, b.upper);
			else if (a.has_upper)
				out.upper = a.upper;
			else if (b.has_upper)
				out.upper = b.upper;
			if (out.has_lower || out.has_upper || out.finite)
				out.not_nan = true;
			if (out.has_lower && out.has_upper)
			{
				if (out.lower > out.upper)
					return FloatRange::Empty();
				out.finite = true;
			}
			return out;
		}

		bool IsExactSmallIntegerDecimal(std::string_view cleaned, double parsed)
		{
			if (!std::isfinite(parsed) || parsed != std::trunc(parsed)
			    || std::fabs(parsed) > 9007199254740992.0)
				return false;
			// Any hexadecimal float or scientific notation with negative exponent
			// or nonzero fractional digit after `.` could differ in binary128 from
			// its double approximation (e.g. `1e-400`, `1.00000000000000000001`).
			if (cleaned.find('p') != std::string_view::npos
			    || cleaned.find('P') != std::string_view::npos
			    || cleaned.find('x') != std::string_view::npos
			    || cleaned.find('X') != std::string_view::npos)
				return false;
			if (cleaned.find('e') != std::string_view::npos
			    || cleaned.find('E') != std::string_view::npos)
				return false;
			const std::size_t dot = cleaned.find('.');
			if (dot != std::string_view::npos)
			{
				for (std::size_t i = dot + 1; i < cleaned.size(); ++i)
					if (cleaned[i] != '0')
						return false;
			}
			// Also verify integer part is <= 15 digits so no rounding happened in strtod.
			std::size_t i = 0;
			if (i < cleaned.size() && (cleaned[i] == '+' || cleaned[i] == '-'))
				++i;
			while (i < cleaned.size() && cleaned[i] == '0')
				++i;
			const std::size_t end = dot == std::string_view::npos ? cleaned.size() : dot;
			return end >= i && (end - i) <= 15;
		}

		bool ParseFloatLiteralValue(
			std::string_view text,
			std::uint32_t    bit_width,
			std::uint64_t&   bits_out,
			bool*            exact_out = nullptr
		)
		{
			if (exact_out)
				*exact_out = true;
			for (std::string_view suffix: {"float128", "float64", "float32", "float16"})
			{
				if (text.size() > suffix.size()
				    && text.substr(text.size() - suffix.size()) == suffix)
				{
					text.remove_suffix(suffix.size());
					break;
				}
			}
			std::string cleaned;
			cleaned.reserve(text.size());
			for (char c: text)
				if (c != '_')
					cleaned.push_back(c);
			if (cleaned.empty())
				return false;
			char*  end = nullptr;
			double val = 0.0;
			errno      = 0;
			if (bit_width == 32)
			{
				const float fv = std::strtof(cleaned.c_str(), &end);
				if (end == cleaned.c_str() || *end != '\0')
					return false;
				val = static_cast<double>(fv);
			}
			else
			{
				val = std::strtod(cleaned.c_str(), &end);
				if (end == cleaned.c_str() || *end != '\0')
					return false;
				if (bit_width == 128 && exact_out)
					*exact_out = (errno == 0) && IsExactSmallIntegerDecimal(cleaned, val);
			}
			std::memcpy(&bits_out, &val, sizeof(bits_out));
			return true;
		}

		double DecodeFloatBits(std::uint64_t bits)
		{
			double val = 0.0;
			std::memcpy(&val, &bits, sizeof(val));
			return val;
		}

		double StepFloatDown(double v, std::uint32_t bit_width)
		{
			if (bit_width == 64)
				return std::nextafter(v, -std::numeric_limits<double>::infinity());
			if (bit_width == 32)
			{
				const float fv = static_cast<float>(v);
				if (static_cast<double>(fv) < v)
					return static_cast<double>(fv);
				return static_cast<double>(
					std::nextafterf(fv, -std::numeric_limits<float>::infinity())
				);
			}
			return v;
		}

		double StepFloatUp(double v, std::uint32_t bit_width)
		{
			if (bit_width == 64)
				return std::nextafter(v, std::numeric_limits<double>::infinity());
			if (bit_width == 32)
			{
				const float fv = static_cast<float>(v);
				if (static_cast<double>(fv) > v)
					return static_cast<double>(fv);
				return static_cast<double>(
					std::nextafterf(fv, std::numeric_limits<float>::infinity())
				);
			}
			return v;
		}

		FloatRange QuantizeFloatInterval(double lo, double hi, std::uint32_t bit_width)
		{
			if (!std::isfinite(lo) || !std::isfinite(hi) || lo > hi)
				return FloatRange::Unknown();
			if (bit_width == 64)
				return FloatRange{false, true, true, true, true, lo, hi};
			if (bit_width == 32)
			{
				float flo = static_cast<float>(lo);
				if (static_cast<double>(flo) > lo)
					flo = std::nextafterf(flo, -std::numeric_limits<float>::infinity());
				float fhi = static_cast<float>(hi);
				if (static_cast<double>(fhi) < hi)
					fhi = std::nextafterf(fhi, std::numeric_limits<float>::infinity());
				if (!std::isfinite(flo) || !std::isfinite(fhi))
					return FloatRange::Unknown();
				return FloatRange{
					false,
					true,
					true,
					true,
					true,
					static_cast<double>(flo),
					static_cast<double>(fhi),
				};
			}
			if (bit_width == 16)
			{
				constexpr double kF16Max = 65504.0;
				auto f16_exact = [](double v)
				{
					return v == std::trunc(v) && std::fabs(v) <= 2048.0;
				};
				if (!f16_exact(lo))
					lo -= std::fabs(lo) * (1.0 / 1024.0) + (1.0 / 16777216.0);
				if (!f16_exact(hi))
					hi += std::fabs(hi) * (1.0 / 1024.0) + (1.0 / 16777216.0);
				if (!std::isfinite(lo) || !std::isfinite(hi) || lo < -kF16Max || hi > kF16Max)
					return FloatRange::Unknown();
				return FloatRange{false, true, true, true, true, lo, hi};
			}
			if (bit_width == 128)
			{
				auto f64_exact_int = [](double v)
				{
					return v == std::trunc(v) && std::fabs(v) <= 9007199254740992.0;
				};
				if (!f64_exact_int(lo))
					lo = std::nextafter(lo, -std::numeric_limits<double>::infinity());
				if (!f64_exact_int(hi))
					hi = std::nextafter(hi, std::numeric_limits<double>::infinity());
				if (!std::isfinite(lo) || !std::isfinite(hi))
					return FloatRange::Unknown();
				return FloatRange{false, true, true, true, true, lo, hi};
			}
			return FloatRange::Unknown();
		}

		double FloatToIntMinBound(const VerificationType& type)
		{
			if (!type.is_signed)
				return 0.0;
			return -std::ldexp(1.0, static_cast<int>(type.bit_width - 1));
		}

		double FloatToIntMaxBound(const VerificationType& type)
		{
			const std::uint32_t pos_bits = type.is_signed ? (type.bit_width - 1) : type.bit_width;
			if (pos_bits <= 53)
				return static_cast<double>((std::uint64_t{1} << pos_bits) - 1);
			// For >53 value bits (e.g. u64/i64), 2^pos_bits - 1 rounds UP to 2^pos_bits
			// in binary64, which would exceed the target integer maximum. Step down
			// to the largest binary64 value strictly below 2^pos_bits.
			return std::nextafter(std::ldexp(1.0, static_cast<int>(pos_bits)), 0.0);
		}

		Int128 DoubleToInt128Trunc(double v)
		{
			const double t = std::trunc(v);
			if (t >= 0.0)
				return static_cast<Int128>(static_cast<std::uint64_t>(t));
			return static_cast<Int128>(static_cast<std::int64_t>(t));
		}

		std::string FormatFloatBound(double v)
		{
			char buf[64];
			std::snprintf(buf, sizeof(buf), "%.17g", v == 0.0 ? 0.0 : v);
			return std::string(buf);
		}

		struct Congruence
		{
			// modulus == 0 denotes an exact value.  modulus == 1 carries no
			// information and is canonicalized to unknown.
			bool          known   = false;
			std::uint64_t modulus = 1;
			std::uint64_t residue = 0;

			bool operator==(const Congruence& other) const
			{
				return known == other.known && modulus == other.modulus
				    && residue == other.residue;
			}

			static Congruence Unknown() { return {}; }
			static Congruence Exact(std::uint64_t value)
			{
				return Congruence{true, 0, value};
			}
		};

		struct KnownBits
		{
			bool          known_zero_or_one = false;
			std::uint32_t width             = 0;
			std::uint64_t zero              = 0;
			std::uint64_t one               = 0;
		};

		// Affine reduction needs exact intermediate constants even when the source
		// type is u64.  Keep those constants in two machine words: this avoids both
		// host overflow and allocating a general-purpose big integer for the common
		// proof domain.
		struct WideUnsigned
		{
			std::uint64_t high = 0;
			std::uint64_t low  = 0;

			static WideUnsigned From(std::uint64_t value) { return WideUnsigned{0, value}; }
			bool IsZero() const { return high == 0 && low == 0; }

			bool operator==(const WideUnsigned& other) const
			{
				return high == other.high && low == other.low;
			}
			bool operator<(const WideUnsigned& other) const
			{
				return high < other.high || (high == other.high && low < other.low);
			}
		};

		bool AddWide(WideUnsigned& target, const WideUnsigned& addition)
		{
			const std::uint64_t old_low = target.low;
			target.low += addition.low;
			const std::uint64_t carry = target.low < old_low ? 1 : 0;
			if (target.high > std::numeric_limits<std::uint64_t>::max() - addition.high
			    || target.high + addition.high
			           > std::numeric_limits<std::uint64_t>::max() - carry)
				return false;
			target.high += addition.high + carry;
			return true;
		}

		WideUnsigned SubtractWide(WideUnsigned left, const WideUnsigned& right)
		{
			const std::uint64_t borrow = left.low < right.low ? 1 : 0;
			left.low -= right.low;
			left.high -= right.high + borrow;
			return left;
		}

		bool MultiplyWide(WideUnsigned value, std::uint64_t factor, WideUnsigned& result)
		{
			result = {};
			while (factor != 0)
			{
				if ((factor & 1u) != 0 && !AddWide(result, value))
					return false;
				factor >>= 1;
				if (factor == 0)
					break;
				if ((value.high & (std::uint64_t{1} << 63)) != 0)
					return false;
				value.high = (value.high << 1) | (value.low >> 63);
				value.low <<= 1;
			}
			return true;
		}

		struct WideSigned
		{
			WideUnsigned magnitude;
			bool         negative = false;

			bool operator==(const WideSigned& other) const
			{
				return magnitude == other.magnitude
			    && (magnitude.IsZero() || negative == other.negative);
			}
		};

		bool AddWideSigned(WideSigned& target, WideSigned addition)
		{
			if (addition.magnitude.IsZero())
				return true;
			if (target.magnitude.IsZero())
			{
				target = addition;
				return true;
			}
			if (target.negative == addition.negative)
				return AddWide(target.magnitude, addition.magnitude);
			if (target.magnitude < addition.magnitude)
			{
				target.magnitude = SubtractWide(addition.magnitude, target.magnitude);
				target.negative  = addition.negative;
			}
			else
				target.magnitude = SubtractWide(target.magnitude, addition.magnitude);
			if (target.magnitude.IsZero())
				target.negative = false;
			return true;
		}

		bool WideSignedLessEqual(const WideSigned& left, const WideSigned& right)
		{
			if (left.negative != right.negative)
				return left.negative;
			if (!left.negative)
				return !(right.magnitude < left.magnitude);
			return !(left.magnitude < right.magnitude);
		}

		WideSigned WideSignedFromInt128(Int128 value)
		{
			const bool    negative  = value < 0;
			const UInt128 magnitude = negative ? (UInt128{0} - static_cast<UInt128>(value))
			                                   : static_cast<UInt128>(value);
			return WideSigned{
				WideUnsigned{
					static_cast<std::uint64_t>(magnitude >> 64),
					static_cast<std::uint64_t>(magnitude),
				},
				negative,
			};
		}

		std::optional<Int128> WideSignedToInt128(const WideSigned& value)
		{
			const UInt128 magnitude = (static_cast<UInt128>(value.magnitude.high) << 64)
			                        | static_cast<UInt128>(value.magnitude.low);
			if (!value.negative)
			{
				if (magnitude > static_cast<UInt128>(kInt128Max))
					return std::nullopt;
				return static_cast<Int128>(magnitude);
			}
			const UInt128 min_magnitude = static_cast<UInt128>(kInt128Max) + 1;
			if (magnitude > min_magnitude)
				return std::nullopt;
			return static_cast<Int128>(UInt128{0} - magnitude);
		}

		template<typename Id>
		bool InRange(Id id, std::size_t size)
		{
			return id.IsValid() && id.value < size;
		}

		std::uint64_t UnsignedMaximum(std::uint32_t width)
		{
			return width >= 64 ? std::numeric_limits<std::uint64_t>::max()
			                   : (std::uint64_t{1} << width) - 1;
		}

		std::uint32_t PositiveValueBits(const VerificationType& type)
		{
			return type.bit_width - (type.is_signed ? 1u : 0u);
		}

		std::uint32_t BitLength(std::uint64_t value)
		{
			std::uint32_t bits = 0;
			while (value != 0)
			{
				++bits;
				value >>= 1;
			}
			return bits;
		}

		KnownBits BitsFromInterval(const Interval& interval, std::uint32_t width)
		{
			if (!interval.known || width == 0 || width > 64 || !FitsNonnegativeU64(interval.lower)
			    || !FitsNonnegativeU64(interval.upper))
				return {};
			const std::uint64_t lower         = static_cast<std::uint64_t>(interval.lower);
			const std::uint64_t upper         = static_cast<std::uint64_t>(interval.upper);
			const std::uint64_t mask          = UnsignedMaximum(width);
			const std::uint64_t differing     = lower ^ upper;
			const std::uint32_t changing_bits = BitLength(differing);
			const std::uint64_t changing_mask = changing_bits >= 64
			                                    ? std::numeric_limits<std::uint64_t>::max()
			                                    : changing_bits == 0
			                                        ? 0
			                                        : (std::uint64_t{1} << changing_bits) - 1;
			const std::uint64_t fixed = mask & ~changing_mask;
			return KnownBits{
				true,
				width,
				fixed & ~lower,
				fixed & lower,
			};
		}

		Interval IntervalFromBits(const KnownBits& bits)
		{
			if (!bits.known_zero_or_one || bits.width == 0 || bits.width > 64
			    || (bits.zero & bits.one) != 0)
				return Interval::Unknown();
			const std::uint64_t mask = UnsignedMaximum(bits.width);
			return Interval{
				true,
				static_cast<Int128>(bits.one),
				static_cast<Int128>(bits.one | (mask & ~bits.zero & ~bits.one)),
			};
		}

		Congruence JoinCongruences(Congruence left, Congruence right)
		{
			if (!left.known || !right.known)
				return Congruence::Unknown();
			if (left.modulus == 0 && right.modulus == 0 && left.residue == right.residue)
				return left;
			const std::uint64_t difference = left.residue >= right.residue
			                               ? left.residue - right.residue
			                               : right.residue - left.residue;
			std::uint64_t modulus = difference;
			if (left.modulus != 0)
				modulus = std::gcd(modulus, left.modulus);
			if (right.modulus != 0)
				modulus = std::gcd(modulus, right.modulus);
			if (modulus <= 1)
				return Congruence::Unknown();
			return Congruence{true, modulus, left.residue % modulus};
		}

		std::uint64_t CommonCongruenceGap(Congruence left, Congruence right)
		{
			if (!left.known || !right.known)
				return 1;
			if (left.modulus == 0 && right.modulus > 1)
				return left.residue % right.modulus == right.residue % right.modulus
			         ? right.modulus
			         : 1;
			if (right.modulus == 0 && left.modulus > 1)
				return right.residue % left.modulus == left.residue % left.modulus
			         ? left.modulus
			         : 1;
			if (left.modulus <= 1 || right.modulus <= 1)
				return 1;
			const std::uint64_t common = std::gcd(left.modulus, right.modulus);
			return common > 1 && left.residue % common == right.residue % common ? common : 1;
		}

		bool HasCompactDomain(const VerificationType& type)
		{
			return type.kind == VerificationTypeKind::Bool
			    || ((type.kind == VerificationTypeKind::Integer
			         || type.kind == VerificationTypeKind::Enum)
			        && type.bit_width >= 1 && type.bit_width <= 64);
		}

		Int128 TypeMinimum(const VerificationType& type)
		{
			if (type.kind == VerificationTypeKind::Bool || !type.is_signed || type.bit_width == 0)
				return 0;
			if (type.bit_width >= 128)
				return kInt128Min;
			return -static_cast<Int128>(UInt128{1} << (type.bit_width - 1));
		}

		Int128 TypeMaximum(const VerificationType& type)
		{
			if (type.kind == VerificationTypeKind::Bool)
				return 1;
			if (type.bit_width == 0)
				return 0;
			if (!type.is_signed)
			{
				if (type.bit_width >= 127)
					return kInt128Max;
				return static_cast<Int128>((UInt128{1} << type.bit_width) - 1);
			}
			if (type.bit_width >= 128)
				return kInt128Max;
			return static_cast<Int128>((UInt128{1} << (type.bit_width - 1)) - 1);
		}

		bool FitsType(Int128 value, const VerificationType& type)
		{
			if (type.kind == VerificationTypeKind::Bool)
				return value == 0 || value == 1;
			if (type.kind != VerificationTypeKind::Integer
			    && type.kind != VerificationTypeKind::Enum)
				return false;
			if (type.bit_width == 0)
				return false;
			if (!type.is_signed)
			{
				if (value < 0)
					return false;
				if (type.bit_width >= 127)
					return true;
				return static_cast<UInt128>(value) <= ((UInt128{1} << type.bit_width) - 1);
			}
			if (type.bit_width >= 128)
				return true;
			const Int128 minimum = -static_cast<Int128>(UInt128{1} << (type.bit_width - 1));
			const Int128 maximum = static_cast<Int128>((UInt128{1} << (type.bit_width - 1)) - 1);
			return value >= minimum && value <= maximum;
		}

		bool EnumValueMatchesCases(
			Int128                            value,
			std::uint32_t                     target_bit_width,
			bool                              target_is_signed,
			bool                              in_wrapping,
			const std::vector<std::uint64_t>& cases
		)
		{
			if (target_bit_width == 0 || target_bit_width > 128)
				return false;
			auto fits_target = [&](Int128 v) -> bool
			{
				if (target_is_signed)
				{
					if (target_bit_width == 128)
						return true;
					const Int128 tmin =
						-static_cast<Int128>(UInt128{1} << (target_bit_width - 1u));
					const Int128 tmax =
						static_cast<Int128>((UInt128{1} << (target_bit_width - 1u)) - 1u);
					return v >= tmin && v <= tmax;
				}
				if (v < 0)
					return false;
				if (target_bit_width == 128)
					return true;
				return static_cast<UInt128>(v) <= ((UInt128{1} << target_bit_width) - 1u);
			};

			Int128 candidate = value;
			if (!in_wrapping)
			{
				if (!fits_target(value))
					return false;
			}
			else if (target_bit_width == 128)
			{
				// For `u128`, any negative `Int128` wraps to `2^128 + value >= 2^127`,
				// which exceeds every declared `uint64_t` enum case value.
				if (!target_is_signed && value < 0)
					return false;
			}
			else
			{
				const UInt128 mask     = (UInt128{1} << target_bit_width) - 1u;
				const UInt128 low      = static_cast<UInt128>(value) & mask;
				const UInt128 sign_bit = UInt128{1} << (target_bit_width - 1u);
				if (target_is_signed && (low & sign_bit) != 0)
					candidate =
						static_cast<Int128>(low - sign_bit) - static_cast<Int128>(sign_bit);
				else
					candidate = static_cast<Int128>(low);
			}

			for (std::uint64_t cv: cases)
			{
				const Int128 case_val =
					target_is_signed
						? (cv >= (std::uint64_t{1} << 63)
						       ? (static_cast<Int128>(cv - (std::uint64_t{1} << 63))
						          - static_cast<Int128>(std::uint64_t{1} << 63))
						       : static_cast<Int128>(cv))
						: static_cast<Int128>(cv);
				if (fits_target(case_val) && case_val == candidate)
					return true;
			}
			return false;
		}

		Interval DeclaredInterval(const VerificationType& type)
		{
			if (!HasCompactDomain(type))
				return Interval::Unknown();
			return Interval{true, TypeMinimum(type), TypeMaximum(type)};
		}

		std::optional<std::uint64_t> AutomaticElementSizeUpperBound(
			VerificationTypeId         type_id,
			const VerificationModule& module
		)
		{
			if (!InRange(type_id, module.types.size()))
				return std::nullopt;
			const VerificationType& type = module.types[type_id.value];
			auto rounded_integer_bytes = [](std::uint32_t bit_width)
				-> std::optional<std::uint64_t>
			{
				std::uint64_t bytes = std::max<std::uint64_t>(1, (bit_width + 7u) / 8u);
				std::uint64_t rounded = 1;
				while (rounded < bytes)
				{
					if (rounded > std::numeric_limits<std::uint64_t>::max() / 2)
						return std::nullopt;
					rounded *= 2;
				}
				return rounded;
			};

			switch (type.kind)
			{
				case VerificationTypeKind::Bool: return 1;
				case VerificationTypeKind::Integer:
				case VerificationTypeKind::Enum: return rounded_integer_bytes(type.bit_width);
				case VerificationTypeKind::Float: return type.bit_width / 8u;
				case VerificationTypeKind::Vector:
				case VerificationTypeKind::VectorMask: return type.byte_size;
				case VerificationTypeKind::Pointer: return 8;
				case VerificationTypeKind::Slice: return 16;
				case VerificationTypeKind::Struct:
				case VerificationTypeKind::Union: return type.byte_size;
				case VerificationTypeKind::Array:
					{
						auto element = AutomaticElementSizeUpperBound(type.element, module);
						if (!element
						    || (type.array_length != 0
						        && *element > std::numeric_limits<std::uint64_t>::max()
						                          / type.array_length))
							return std::nullopt;
						return *element * type.array_length;
					}
				case VerificationTypeKind::Error:
				case VerificationTypeKind::UntypedInteger:
				case VerificationTypeKind::UntypedFloat:
				case VerificationTypeKind::Void:
				case VerificationTypeKind::DynamicArray: return std::nullopt;
			}
			return std::nullopt;
		}

		Interval JoinIntervals(const Interval& left, const Interval& right)
		{
			if (!left.known || !right.known)
				return Interval::Unknown();
			return Interval{
				true,
				std::min(left.lower, right.lower),
				std::max(left.upper, right.upper),
			};
		}

		Interval IntersectIntervals(const Interval& left, const Interval& right)
		{
			if (!left.known)
				return right;
			if (!right.known)
				return left;
			const Int128 lower = std::max(left.lower, right.lower);
			const Int128 upper = std::min(left.upper, right.upper);
			return lower <= upper ? Interval{true, lower, upper} : Interval::Unknown();
		}

		bool BinaryResultFits(
			VerificationOperation   operation,
			const VerificationType& type,
			const Interval&         left,
			const Interval&         right
		)
		{
			if (!left.known || !right.known)
				return false;
			if (!FitsType(left.lower, type) || !FitsType(left.upper, type))
				return false;
			if (operation == VerificationOperation::CheckedShiftLeft)
			{
				if (right.lower < 0)
					return false;
				if (left.lower == 0 && left.upper == 0)
					return true;
				if (!type.is_signed)
				{
					if (left.lower < 0 || !FitsNonnegativeU64(left.upper))
						return false;
					return right.upper <= static_cast<Int128>(std::numeric_limits<std::uint32_t>::max())
					    && BitLength(static_cast<std::uint64_t>(left.upper))
					               + static_cast<std::uint32_t>(right.upper)
					           <= PositiveValueBits(type);
				}
				if (right.upper >= 127)
					return false;
				const Int128 scale_lo =
					static_cast<Int128>(UInt128{1} << static_cast<std::uint32_t>(right.lower));
				const Int128 scale_hi =
					static_cast<Int128>(UInt128{1} << static_cast<std::uint32_t>(right.upper));
				const auto   p1       = Mul128(left.lower, scale_lo);
				const auto   p2       = Mul128(left.lower, scale_hi);
				const auto   p3       = Mul128(left.upper, scale_lo);
				const auto   p4       = Mul128(left.upper, scale_hi);
				if (!p1 || !p2 || !p3 || !p4)
					return false;
				const Int128 lo = std::min({*p1, *p2, *p3, *p4});
				const Int128 hi = std::max({*p1, *p2, *p3, *p4});
				return FitsType(lo, type) && FitsType(hi, type);
			}
			if (!FitsType(right.lower, type) || !FitsType(right.upper, type))
				return false;
			if (operation == VerificationOperation::CheckedAdd)
			{
				const auto lo = Add128(left.lower, right.lower);
				const auto hi = Add128(left.upper, right.upper);
				if (lo && hi)
					return FitsType(*lo, type) && FitsType(*hi, type);
				return !type.is_signed && left.lower >= 0 && right.lower >= 0
				    && type.bit_width >= 128;
			}
			if (operation == VerificationOperation::CheckedSubtract)
			{
				const auto lo = Sub128(left.lower, right.upper);
				const auto hi = Sub128(left.upper, right.lower);
				return lo && hi && FitsType(*lo, type) && FitsType(*hi, type);
			}
			if (operation == VerificationOperation::CheckedMultiply)
			{
				if ((left.lower == 0 && left.upper == 0) || (right.lower == 0 && right.upper == 0))
					return true;
				const auto p1 = Mul128(left.lower, right.lower);
				const auto p2 = Mul128(left.lower, right.upper);
				const auto p3 = Mul128(left.upper, right.lower);
				const auto p4 = Mul128(left.upper, right.upper);
				if (p1 && p2 && p3 && p4)
				{
					const Int128 lo = std::min({*p1, *p2, *p3, *p4});
					const Int128 hi = std::max({*p1, *p2, *p3, *p4});
					return FitsType(lo, type) && FitsType(hi, type);
				}
				if (!type.is_signed && left.lower >= 0 && right.lower >= 0
				    && FitsNonnegativeU64(left.upper) && FitsNonnegativeU64(right.upper))
					return BitLength(static_cast<std::uint64_t>(left.upper))
					           + BitLength(static_cast<std::uint64_t>(right.upper))
					       <= PositiveValueBits(type);
				return false;
			}
			return true;
		}

		template<typename T, std::size_t InlineCapacity>
		class SmallVector
		{
		public:
			using value_type     = T;
			using iterator       = T*;
			using const_iterator = const T*;

			std::size_t size() const
			{
				return m_spilled ? m_overflow.size() : m_inline_size;
			}
			bool empty() const { return size() == 0; }
			T* data() { return m_spilled ? m_overflow.data() : m_inline.data(); }
			const T* data() const
			{
				return m_spilled ? m_overflow.data() : m_inline.data();
			}
			iterator begin() { return data(); }
			iterator end() { return data() + size(); }
			const_iterator begin() const { return data(); }
			const_iterator end() const { return data() + size(); }
			T& operator[](std::size_t index) { return data()[index]; }
			const T& operator[](std::size_t index) const { return data()[index]; }
			T& back() { return (*this)[size() - 1]; }
			const T& back() const { return (*this)[size() - 1]; }

			void reserve(std::size_t requested)
			{
				if (requested > InlineCapacity)
					Spill(requested);
			}

			template<typename... Args>
			T& emplace_back(Args&&... args)
			{
				if (!m_spilled && m_inline_size < InlineCapacity)
				{
					m_inline[m_inline_size] = T(std::forward<Args>(args)...);
					return m_inline[m_inline_size++];
				}
				if (!m_spilled)
					Spill(InlineCapacity * 2);
				return m_overflow.emplace_back(std::forward<Args>(args)...);
			}

			void push_back(const T& value) { emplace_back(value); }
			void push_back(T&& value) { emplace_back(std::move(value)); }
			void pop_back()
			{
				if (m_spilled)
					m_overflow.pop_back();
				else
					--m_inline_size;
			}
			void clear()
			{
				if (m_spilled)
					m_overflow.clear();
				else
					m_inline_size = 0;
			}

			iterator insert(iterator position, const T& value)
			{
				const std::size_t index = static_cast<std::size_t>(position - begin());
				if (m_spilled)
				{
					m_overflow.insert(
						m_overflow.begin() + static_cast<std::ptrdiff_t>(index),
						value
					);
					return m_overflow.data() + index;
				}
				if (m_inline_size == InlineCapacity)
				{
					Spill(InlineCapacity * 2);
					m_overflow.insert(
						m_overflow.begin() + static_cast<std::ptrdiff_t>(index),
						value
					);
					return m_overflow.data() + index;
				}
				for (std::size_t item = m_inline_size; item > index; --item)
					m_inline[item] = std::move(m_inline[item - 1]);
				m_inline[index] = value;
				++m_inline_size;
				return m_inline.data() + index;
			}

			iterator erase(iterator position)
			{
				const std::size_t index = static_cast<std::size_t>(position - begin());
				if (m_spilled)
				{
					m_overflow.erase(m_overflow.begin() + static_cast<std::ptrdiff_t>(index));
					return m_overflow.data() + index;
				}
				for (std::size_t item = index + 1; item < m_inline_size; ++item)
					m_inline[item - 1] = std::move(m_inline[item]);
				--m_inline_size;
				return m_inline.data() + index;
			}

			iterator erase(iterator first, iterator last)
			{
				const std::size_t first_index = static_cast<std::size_t>(first - begin());
				const std::size_t last_index  = static_cast<std::size_t>(last - begin());
				if (m_spilled)
				{
					m_overflow.erase(
						m_overflow.begin() + static_cast<std::ptrdiff_t>(first_index),
						m_overflow.begin() + static_cast<std::ptrdiff_t>(last_index)
					);
					return m_overflow.data() + first_index;
				}
				const std::size_t removed = last_index - first_index;
				for (std::size_t item = last_index; item < m_inline_size; ++item)
					m_inline[item - removed] = std::move(m_inline[item]);
				m_inline_size -= removed;
				return m_inline.data() + first_index;
			}

		private:
			void Spill(std::size_t capacity)
			{
				if (m_spilled)
				{
					m_overflow.reserve(capacity);
					return;
				}
				m_overflow.reserve(capacity);
				for (std::size_t index = 0; index < m_inline_size; ++index)
					m_overflow.push_back(std::move(m_inline[index]));
				m_spilled = true;
			}

			std::array<T, InlineCapacity> m_inline{};
			std::vector<T>                m_overflow;
			std::size_t                   m_inline_size = 0;
			bool                          m_spilled     = false;
		};

		template<typename T, std::size_t Capacity>
		void InsertSortedUnique(SmallVector<T, Capacity>& values, const T& value)
		{
			const auto position = std::lower_bound(values.begin(), values.end(), value);
			if (position == values.end() || *position != value)
				values.insert(position, value);
		}

		// Compile-time mutation-tracked wrapper around SmallVector: exposes only
		// read-only iterators/accessors directly so every mutation is statically
		// guaranteed to bump `m_version` via the shared monotonic counter.
		template<typename T, std::size_t Capacity>
		class TrackedSmallVector
		{
		public:
			explicit TrackedSmallVector(std::uint64_t& counter)
				: m_counter(&counter)
			{}
			TrackedSmallVector(const TrackedSmallVector&)            = default;
			TrackedSmallVector& operator=(const TrackedSmallVector&) = default;
			TrackedSmallVector(TrackedSmallVector&&) noexcept        = default;
			TrackedSmallVector& operator=(TrackedSmallVector&&) noexcept = default;

			const T*      begin() const { return m_data.begin(); }
			const T*      end() const { return m_data.end(); }
			const T*      cbegin() const { return m_data.begin(); }
			const T*      cend() const { return m_data.end(); }
			const T*      data() const { return m_data.data(); }
			bool          empty() const { return m_data.empty(); }
			std::size_t   size() const { return m_data.size(); }
			const T&      operator[](std::size_t index) const { return m_data[index]; }
			const T&      front() const { return m_data.front(); }
			const T&      back() const { return m_data.back(); }
			std::uint64_t Version() const { return m_version; }

			void reserve(std::size_t n) { m_data.reserve(n); }

			void push_back(const T& value)
			{
				m_data.push_back(value);
				Bump();
			}

			void push_back(T&& value)
			{
				m_data.push_back(std::move(value));
				Bump();
			}

			template<typename... Args>
			void emplace_back(Args&&... args)
			{
				m_data.emplace_back(std::forward<Args>(args)...);
				Bump();
			}

			void clear()
			{
				if (!m_data.empty())
				{
					m_data.clear();
					Bump();
				}
			}

			bool InsertSortedUnique(const T& value)
			{
				const auto position = std::lower_bound(m_data.begin(), m_data.end(), value);
				if (position == m_data.end() || *position != value)
				{
					m_data.insert(position, value);
					Bump();
					return true;
				}
				return false;
			}

			bool EraseSorted(const T& value)
			{
				const auto position = std::lower_bound(m_data.begin(), m_data.end(), value);
				if (position != m_data.end() && *position == value)
				{
					m_data.erase(position);
					Bump();
					return true;
				}
				return false;
			}

			template<typename Pred>
			bool EraseIf(Pred&& pred)
			{
				if (m_data.empty())
					return false;
				const std::size_t before = m_data.size();
				m_data.erase(
					std::remove_if(m_data.begin(), m_data.end(), std::forward<Pred>(pred)),
					m_data.end()
				);
				if (m_data.size() != before)
				{
					Bump();
					return true;
				}
				return false;
			}

			void SortUnique()
			{
				if (m_data.size() <= 1)
					return;
				bool strictly_sorted = true;
				for (std::size_t i = 1; i < m_data.size(); ++i)
					if (!(m_data[i - 1] < m_data[i]))
					{
						strictly_sorted = false;
						break;
					}
				if (strictly_sorted)
					return;
				if (!std::is_sorted(m_data.begin(), m_data.end()))
					std::sort(m_data.begin(), m_data.end());
				m_data.erase(std::unique(m_data.begin(), m_data.end()), m_data.end());
				Bump();
			}

			void IntersectSorted(const TrackedSmallVector& right)
			{
				if (m_counter == right.m_counter && m_version == right.m_version)
					return;
				if (m_data.empty())
					return;
				const std::size_t before      = m_data.size();
				std::size_t       left_index  = 0;
				std::size_t       right_index = 0;
				std::size_t       output      = 0;
				while (left_index < m_data.size() && right_index < right.m_data.size())
				{
					if (m_data[left_index] < right.m_data[right_index])
						++left_index;
					else if (right.m_data[right_index] < m_data[left_index])
						++right_index;
					else
					{
						m_data[output++] = m_data[left_index++];
						++right_index;
					}
				}
				if (output != before)
				{
					m_data.erase(m_data.begin() + static_cast<std::ptrdiff_t>(output), m_data.end());
					Bump();
				}
			}

			void ReplaceWith(SmallVector<T, Capacity>&& replacement)
			{
				if (m_data.empty() && replacement.empty())
					return;
				m_data = std::move(replacement);
				Bump();
			}

		private:
			void Bump() { m_version = m_counter ? ++(*m_counter) : (m_version + 1u); }

			SmallVector<T, Capacity> m_data;
			std::uint64_t*           m_counter = nullptr;
			std::uint64_t            m_version = 0;
		};

		template<typename T, std::size_t Capacity>
		void InsertSortedUnique(TrackedSmallVector<T, Capacity>& values, const T& value)
		{
			(void)values.InsertSortedUnique(value);
		}

		template<typename T, std::size_t Capacity>
		void IntersectSorted(
			TrackedSmallVector<T, Capacity>&       left,
			const TrackedSmallVector<T, Capacity>& right
		)
		{
			left.IntersectSorted(right);
		}

		struct AffineCoefficient
		{
			TermId       term        = InvalidTerm;
			std::int64_t coefficient = 0;

			bool operator==(const AffineCoefficient& other) const
			{
				return term == other.term && coefficient == other.coefficient;
			}
		};

		struct AffineExpression
		{
			SmallVector<AffineCoefficient, 8> coefficients;
			WideSigned                        constant;
			bool                              valid = true;

			bool operator==(const AffineExpression& other) const
			{
				return valid == other.valid && constant == other.constant
			    && coefficients.size() == other.coefficients.size()
			    && std::equal(
				       coefficients.begin(),
				       coefficients.end(),
				       other.coefficients.begin()
			       );
			}
		};

		struct ScaledQuotient
		{
			TermId        dividend = InvalidTerm;
			std::uint64_t divisor  = 0;
			std::uint64_t scale    = 0;
			std::uint64_t offset   = 0;
			bool          valid    = false;
		};

		std::uint64_t AbsoluteCoefficient(std::int64_t value)
		{
			return value < 0 ? static_cast<std::uint64_t>(-(value + 1)) + 1
			                 : static_cast<std::uint64_t>(value);
		}

		bool MergeAffineCoefficient(
			AffineExpression& expression,
			TermId            term,
			std::int64_t      addition
		)
		{
			if (addition == 0)
				return true;
			auto position = std::lower_bound(
				expression.coefficients.begin(),
				expression.coefficients.end(),
				term,
				[](const AffineCoefficient& coefficient, TermId candidate)
				{ return coefficient.term < candidate; }
			);
			if (position == expression.coefficients.end() || position->term != term)
			{
				expression.coefficients.insert(position, AffineCoefficient{term, addition});
				return true;
			}
			if ((addition > 0
			     && position->coefficient > std::numeric_limits<std::int64_t>::max() - addition)
			    || (addition < 0
			        && position->coefficient < std::numeric_limits<std::int64_t>::min() - addition))
				return false;
			position->coefficient += addition;
			if (position->coefficient == 0)
				expression.coefficients.erase(position);
			return true;
		}

		template<typename T, std::size_t Capacity>
		void IntersectSorted(
			SmallVector<T, Capacity>&       left,
			const SmallVector<T, Capacity>& right
		)
		{
			std::size_t left_index = 0;
			std::size_t right_index = 0;
			std::size_t output = 0;
			while (left_index < left.size() && right_index < right.size())
			{
				if (left[left_index] < right[right_index])
					++left_index;
				else if (right[right_index] < left[left_index])
					++right_index;
				else
				{
					left[output++] = left[left_index++];
					++right_index;
				}
			}
			left.erase(left.begin() + static_cast<std::ptrdiff_t>(output), left.end());
		}

		template<typename T, std::size_t ChunkSize = 64, std::size_t ChunksPerPage = 32>
		class ChunkArena
		{
			static_assert(ChunkSize <= 64, "ChunkArena bitmask supports up to 64 slots per chunk");

		public:
			struct Chunk
			{
				std::array<T, ChunkSize> values{};
				std::uint64_t            present = 0;
				std::uint64_t            owner   = 0;
			};

			using Index = std::uint32_t;
			static constexpr Index InvalidIndex = std::numeric_limits<Index>::max();

			std::uint64_t NewOwner() { return ++m_next_owner; }
			std::uint64_t NextVersion() { return ++m_next_version; }

			Index Allocate(std::uint64_t owner)
			{
				if (m_size >= InvalidIndex)
					return InvalidIndex;
				if (m_size % ChunksPerPage == 0)
				{
					const std::size_t page = m_size / ChunksPerPage;
					if (page == m_pages.size())
						m_pages.push_back(std::make_unique<Chunk[]>(ChunksPerPage));
				}
				const Index index = static_cast<Index>(m_size++);
				Chunk& chunk = At(index);
				chunk.present = 0;
				chunk.owner   = owner;
				m_peak_size = std::max(m_peak_size, m_size);
				return index;
			}

			Index Clone(Index source, std::uint64_t owner)
			{
				const Index result = Allocate(owner);
				if (result != InvalidIndex)
				{
					const Chunk& src = At(source);
					Chunk&       dst = At(result);
					dst.values       = src.values;
					dst.present      = src.present;
					dst.owner        = owner;
				}
				return result;
			}

			Chunk& At(Index index)
			{
				return m_pages[index / ChunksPerPage][index % ChunksPerPage];
			}
			const Chunk& At(Index index) const
			{
				return m_pages[index / ChunksPerPage][index % ChunksPerPage];
			}
			void Reset()
			{
				m_size       = 0;
				m_next_owner = 0;
			}
			std::size_t Size() const { return m_size; }
			std::size_t PeakSize() const { return m_peak_size; }
			std::size_t PageCount() const { return m_pages.size(); }

		private:
			std::vector<std::unique_ptr<Chunk[]>> m_pages;
			std::size_t                           m_size         = 0;
			std::size_t                           m_peak_size    = 0;
			std::uint64_t                         m_next_owner   = 0;
			std::uint64_t                         m_next_version = 0;
		};

		template<typename T, std::size_t ChunkSize = 64>
		class CowTable
		{
		public:
			using Arena = ChunkArena<T, ChunkSize>;
			using Index = typename Arena::Index;

			CowTable() = delete;
			explicit CowTable(Arena& arena)
				: m_arena(&arena)
				, m_owner(arena.NewOwner())
			{}
			CowTable(const CowTable& other) { CopyFrom(other); }
			CowTable& operator=(const CowTable& other)
			{
				if (this != &other)
					CopyFrom(other);
				return *this;
			}
			CowTable(CowTable&&) noexcept = default;
			CowTable& operator=(CowTable&&) noexcept = default;

			const T* Get(TermId id) const
			{
				const std::size_t chunk = id / ChunkSize;
				const std::size_t slot  = id % ChunkSize;
				if (chunk >= m_chunks.size() || m_chunks[chunk] == Arena::InvalidIndex)
					return nullptr;
				const auto& c = m_arena->At(m_chunks[chunk]);
				if ((c.present & (std::uint64_t{1} << slot)) == 0)
					return nullptr;
				return &c.values[slot];
			}

			void Set(TermId id, T value)
			{
				if (!m_arena)
					return;
				const std::size_t   chunk = id / ChunkSize;
				const std::size_t   slot  = id % ChunkSize;
				const std::uint64_t bit   = std::uint64_t{1} << slot;
				if (chunk < m_chunks.size() && m_chunks[chunk] != Arena::InvalidIndex)
				{
					const auto& existing = m_arena->At(m_chunks[chunk]);
					if ((existing.present & bit) != 0 && existing.values[slot] == value)
						return;
				}
				if (chunk >= m_chunks.size())
					m_chunks.resize(chunk + 1, Arena::InvalidIndex);
				Index& index = m_chunks[chunk];
				if (index == Arena::InvalidIndex)
					index = m_arena->Allocate(m_owner);
				else if (m_arena->At(index).owner != m_owner)
					index = m_arena->Clone(index, m_owner);
				if (index != Arena::InvalidIndex)
				{
					auto& c        = m_arena->At(index);
					c.values[slot] = std::move(value);
					c.present |= bit;
				}
				m_version = m_arena->NextVersion();
			}

			void Erase(TermId id)
			{
				const std::size_t   chunk = id / ChunkSize;
				const std::size_t   slot  = id % ChunkSize;
				const std::uint64_t bit   = std::uint64_t{1} << slot;
				if (!m_arena || chunk >= m_chunks.size()
				    || m_chunks[chunk] == Arena::InvalidIndex
				    || (m_arena->At(m_chunks[chunk]).present & bit) == 0)
					return;
				Index& index = m_chunks[chunk];
				if (m_arena->At(index).owner != m_owner)
					index = m_arena->Clone(index, m_owner);
				if (index != Arena::InvalidIndex)
					m_arena->At(index).present &= ~bit;
				m_version = m_arena->NextVersion();
			}

			std::uint64_t Version() const { return m_version; }

			bool Empty() const
			{
				for (Index idx: m_chunks)
					if (idx != Arena::InvalidIndex && m_arena->At(idx).present != 0)
						return false;
				return true;
			}

			std::size_t ChunkCount() const { return m_chunks.size(); }
			const Arena* ArenaPtr() const { return m_arena; }
			Index ChunkIndex(std::size_t chunk) const
			{
				return chunk < m_chunks.size() ? m_chunks[chunk] : Arena::InvalidIndex;
			}
			std::uint64_t ChunkMask(std::size_t chunk) const
			{
				if (chunk >= m_chunks.size() || m_chunks[chunk] == Arena::InvalidIndex)
					return 0;
				return m_arena->At(m_chunks[chunk]).present;
			}
			const std::array<T, ChunkSize>& ChunkValues(Index idx) const
			{
				return m_arena->At(idx).values;
			}

			SmallVector<TermId, 64> Keys() const
			{
				SmallVector<TermId, 64> result;
				for (std::size_t chunk = 0; chunk < m_chunks.size(); ++chunk)
				{
					const Index idx = m_chunks[chunk];
					if (idx == Arena::InvalidIndex)
						continue;
					std::uint64_t mask = m_arena->At(idx).present;
					const TermId  base = static_cast<TermId>(chunk * ChunkSize);
					while (mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(mask));
						result.push_back(base + slot);
						mask &= (mask - 1);
					}
				}
				return result;
			}

			template<typename Fn>
			void ForEach(Fn&& fn) const
			{
				for (std::size_t chunk = 0; chunk < m_chunks.size(); ++chunk)
				{
					const Index idx = m_chunks[chunk];
					if (idx == Arena::InvalidIndex)
						continue;
					const auto&   c    = m_arena->At(idx);
					std::uint64_t mask = c.present;
					const TermId  base = static_cast<TermId>(chunk * ChunkSize);
					while (mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(mask));
						fn(base + slot, c.values[slot]);
						mask &= (mask - 1);
					}
				}
			}

			template<typename Fn>
			bool ForEachUntil(Fn&& fn) const
			{
				for (std::size_t chunk = 0; chunk < m_chunks.size(); ++chunk)
				{
					const Index idx = m_chunks[chunk];
					if (idx == Arena::InvalidIndex)
						continue;
					const auto&   c    = m_arena->At(idx);
					std::uint64_t mask = c.present;
					const TermId  base = static_cast<TermId>(chunk * ChunkSize);
					while (mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(mask));
						if (fn(base + slot, c.values[slot]))
							return true;
						mask &= (mask - 1);
					}
				}
				return false;
			}

			template<typename Pred>
			void EraseIf(Pred&& pred)
			{
				if (!m_arena)
					return;
				for (std::size_t chunk = 0; chunk < m_chunks.size(); ++chunk)
				{
					const Index idx = m_chunks[chunk];
					if (idx == Arena::InvalidIndex)
						continue;
					const auto&   c    = m_arena->At(idx);
					std::uint64_t mask = c.present;
					if (mask == 0)
						continue;
					std::uint64_t erase_mask = 0;
					const TermId  base       = static_cast<TermId>(chunk * ChunkSize);
					while (mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(mask));
						if (pred(base + slot, c.values[slot]))
							erase_mask |= (std::uint64_t{1} << slot);
						mask &= (mask - 1);
					}
					if (erase_mask != 0)
					{
						Index& mut_idx = m_chunks[chunk];
						if (m_arena->At(mut_idx).owner != m_owner)
							mut_idx = m_arena->Clone(mut_idx, m_owner);
						if (mut_idx != Arena::InvalidIndex)
							m_arena->At(mut_idx).present &= ~erase_mask;
						m_version = m_arena->NextVersion();
					}
				}
			}

		private:
			void CopyFrom(const CowTable& other)
			{
				m_arena   = other.m_arena;
				m_chunks  = other.m_chunks;
				m_version = other.m_version;
				if (m_arena)
				{
					// Neither side may retain the chunk owner's epoch after sharing.
					// Consequently the first write by either side clones into the arena,
					// without per-chunk reference counts or allocator traffic.
					other.m_owner = m_arena->NewOwner();
					m_owner       = m_arena->NewOwner();
				}
			}

			Arena*                m_arena   = nullptr;
			std::vector<Index>    m_chunks;
			mutable std::uint64_t m_owner   = 0;
			std::uint64_t         m_version = 0;
		};

		enum class TermOperation : std::uint8_t
		{
			Invalid,
			Place,
			Constant,
			Sequence,
			Opaque,
			Length,
			Convert,
			Negate,
			BitNot,
			LogicalNot,
			LogicalAnd,
			LogicalOr,
			// Choice packs paired children of multi-operand terms (conditional arms,
			// SpecCall argument chains, and Forall [lo, hi] bounds). This keeps the
			// hash-consed term record compact.
			Choice,
			Conditional,
			Add,
			Subtract,
			Multiply,
			Divide,
			Remainder,
			BitAnd,
			BitOr,
			BitXor,
			ShiftLeft,
			ShiftRight,
			Equal,
			NotEqual,
			Less,
			LessEqual,
			Greater,
			GreaterEqual,
			SpecCall,
			Forall,
			Element,
			FloatConstant,
			FloatConvert,
			FloatToInt,
			FloatIsFinite,
			FloatTrunc,
			FloatFloor,
			FloatCeil,
			FloatRound,
			FloatNegate,
			FloatAdd,
			FloatSubtract,
			FloatMultiply,
			FloatDivide,
			FloatEqual,
			FloatNotEqual,
			FloatLess,
			FloatLessEqual,
			FloatGreater,
			FloatGreaterEqual,
		};

		struct Term
		{
			TermOperation       operation   = TermOperation::Invalid;
			TermId              left        = InvalidTerm;
			TermId              right       = InvalidTerm;
			VerificationTypeId  type;
			FunctionId          function;
			PlaceId             place;
			std::uint64_t       value       = 0;
			bool                is_wrapping = false;
			bool                is_negative = false;

			bool operator==(const Term& other) const
			{
				return operation == other.operation && left == other.left && right == other.right
				    && type == other.type && function == other.function && place == other.place
				    && value == other.value && is_wrapping == other.is_wrapping
				    && is_negative == other.is_negative;
			}
		};

		Int128 ConstantTermValue(const Term& term)
		{
			return term.is_negative ? -static_cast<Int128>(term.value)
			                        : static_cast<Int128>(term.value);
		}

		struct TermHash
		{
			std::size_t operator()(const Term& term) const
			{
				std::size_t result = static_cast<std::size_t>(term.operation);
				auto mix = [&](std::uint64_t value)
				{
					result ^= static_cast<std::size_t>(value) + 0x9e3779b97f4a7c15ull
					        + (result << 6) + (result >> 2);
				};
				mix(term.left);
				mix(term.right);
				mix(term.type.value);
				mix(term.function.value);
				mix(term.place.value);
				mix(term.value);
				mix(term.is_wrapping);
				mix(term.is_negative);
				return result;
			}
		};

		struct PlaceKey
		{
			FunctionId function;
			PlaceId    place;

			bool operator==(const PlaceKey& other) const
			{
				return function == other.function && place == other.place;
			}
		};

		struct Substitution
		{
			static constexpr std::size_t InlineCapacity = 16;
			std::array<std::pair<PlaceKey, TermId>, InlineCapacity> inline_places{};
			std::vector<std::pair<PlaceKey, TermId>> overflow_places;
			std::size_t size          = 0;
			TermId      return_result = InvalidTerm;

			void Add(PlaceKey place, TermId term)
			{
				if (size < InlineCapacity)
					inline_places[size] = {place, term};
				else
					overflow_places.emplace_back(place, term);
				++size;
			}

			TermId Find(FunctionId function, PlaceId place) const
			{
				const std::size_t inline_size = std::min(size, InlineCapacity);
				for (std::size_t index = 0; index < inline_size; ++index)
					if (inline_places[index].first.function == function
					    && inline_places[index].first.place == place)
						return inline_places[index].second;
				for (const auto& item: overflow_places)
					if (item.first.function == function && item.first.place == place)
						return item.second;
				return InvalidTerm;
			}
		};

		class TermArena
		{
		public:
			struct DependencyQuery
			{
				FunctionId    function;
				PlaceId       place;
				std::uint32_t generation = 0;
				std::uint64_t place_bit  = 0;
			};

			static std::uint64_t PlaceBit(FunctionId function, PlaceId place)
			{
				const std::uint32_t h =
					(function.value * 2654435761u) ^ (place.value * 40503u);
				return std::uint64_t{1} << (h & 63u);
			}

			explicit TermArena(const VerificationModule& module)
				: m_module(module)
			{
				m_value_offsets.resize(module.functions.size() + 1, 0);
				std::size_t place_count = 0;
				for (std::size_t index = 0; index < module.functions.size(); ++index)
				{
					m_value_offsets[index + 1] =
						m_value_offsets[index] + module.functions[index].values.size();
					place_count += module.functions[index].places.size();
				}
				const std::size_t value_count = m_value_offsets.back();
				m_value_terms.resize(value_count, InvalidTerm);
				m_substitution_terms.resize(value_count, InvalidTerm);
				m_substitution_generations.resize(value_count, 0);
				m_terms.push_back(Term{});
				m_term_flags.push_back(kFlagAtomicAffine);
				m_term_place_masks.push_back(0u);
				Rehash(2 * (1 + value_count + place_count));
			}

			TermId Intern(Term term)
			{
				if (term.operation != TermOperation::Place && term.operation != TermOperation::Opaque
				    && term.operation != TermOperation::SpecCall
				    && term.operation != TermOperation::Forall
				    && term.operation != TermOperation::Sequence)
					term.function = FunctionId::Invalid();
				if ((m_terms.size() + 1) * 10 >= m_term_buckets.size() * 7)
					Rehash(m_term_buckets.size() * 2);
				const std::size_t mask = m_term_buckets.size() - 1;
				std::size_t bucket = TermHash{}(term) & mask;
				for (;;)
				{
					const TermId existing = m_term_buckets[bucket];
					if (existing == InvalidTerm)
						break;
					if (m_terms[existing] == term)
						return existing;
					bucket = (bucket + 1) & mask;
				}
				if (m_terms.size() >= std::numeric_limits<TermId>::max())
					return InvalidTerm;
				const TermId id = static_cast<TermId>(m_terms.size());
				m_terms.push_back(term);
				const std::uint8_t left_flags =
					term.left != InvalidTerm ? m_term_flags[term.left] : kFlagStable;
				const std::uint8_t right_flags =
					term.right != InvalidTerm ? m_term_flags[term.right] : kFlagStable;
				std::uint8_t flags = 0;
				if (term.operation != TermOperation::Invalid
				    && term.operation != TermOperation::Opaque
				    && (left_flags & kFlagStable) != 0 && (right_flags & kFlagStable) != 0)
					flags |= kFlagStable;
				if (term.operation == TermOperation::SpecCall
				    || term.operation == TermOperation::Element
				    || (left_flags & kFlagReadsMemory) != 0
				    || (right_flags & kFlagReadsMemory) != 0)
				{
					flags |= kFlagReadsMemory;
					m_any_memory_read = true;
				}
				if (term.operation == TermOperation::Conditional
				    || (left_flags & kFlagHasConditional) != 0
				    || (right_flags & kFlagHasConditional) != 0)
					flags |= kFlagHasConditional;
				if (term.operation != TermOperation::Constant
				    && term.operation != TermOperation::Add
				    && term.operation != TermOperation::Subtract
				    && term.operation != TermOperation::Multiply
				    && term.operation != TermOperation::Negate
				    && term.operation != TermOperation::ShiftLeft
				    && term.operation != TermOperation::Convert)
					flags |= kFlagAtomicAffine;
				if ((left_flags & kFlagHasConstDivide) != 0
				    || (right_flags & kFlagHasConstDivide) != 0)
					flags |= kFlagHasConstDivide;
				else if (term.operation == TermOperation::Divide && term.right != InvalidTerm)
				{
					const Term& rhs = m_terms[term.right];
					if (rhs.operation == TermOperation::Constant && !rhs.is_negative
					    && rhs.value != 0)
						flags |= kFlagHasConstDivide;
				}
				m_term_flags.push_back(flags);
				std::uint64_t pmask = 0;
				if (term.operation == TermOperation::Place)
					pmask = PlaceBit(term.function, term.place);
				else
				{
					if (term.left != InvalidTerm)
						pmask |= m_term_place_masks[term.left];
					if (term.right != InvalidTerm)
						pmask |= m_term_place_masks[term.right];
				}
				m_term_place_masks.push_back(pmask);
				m_term_buckets[bucket] = id;
				return id;
			}

			TermId Place(FunctionId function_id, PlaceId place)
			{
				if (!InRange(function_id, m_module.functions.size()))
					return InvalidTerm;
				const VerificationFunction& function = m_module.functions[function_id.value];
				if (!InRange(place, function.places.size()))
					return InvalidTerm;
				return Intern(
					Term{
						TermOperation::Place,
						InvalidTerm,
						InvalidTerm,
						function.places[place.value].type,
						function_id,
						place,
						0,
						false,
					}
				);
			}

			TermId ForValue(FunctionId function, ValueId value)
			{
				return ForValue(function, value, nullptr, 0);
			}

			TermId ForValue(
				FunctionId          function,
				ValueId             value,
				const Substitution& substitution
			)
			{
				if (++m_substitution_generation == 0)
				{
					std::fill(
						m_substitution_generations.begin(),
						m_substitution_generations.end(),
						0
					);
					m_substitution_generation = 1;
				}
				return ForValue(function, value, &substitution, m_substitution_generation);
			}

			const Term* Get(TermId id) const
			{
				return id == InvalidTerm || id >= m_terms.size() ? nullptr : &m_terms[id];
			}

			const VerificationType* Type(TermId id) const
			{
				const Term* term = Get(id);
				return term && InRange(term->type, m_module.types.size())
				         ? &m_module.types[term->type.value]
				         : nullptr;
			}

			std::size_t Size() const { return m_terms.size(); }

			DependencyQuery BeginDependencyQuery(FunctionId function, PlaceId place) const
			{
				if (++m_dependency_generation == 0)
				{
					std::fill(m_dependency_generations.begin(), m_dependency_generations.end(), 0);
					m_dependency_generation = 1;
				}
				if (m_dependency_generations.size() < m_terms.size())
				{
					m_dependency_generations.resize(m_terms.size(), 0);
					m_dependency_results.resize(m_terms.size(), false);
				}
				return DependencyQuery{
					function,
					place,
					m_dependency_generation,
					PlaceBit(function, place),
				};
			}

			bool DependsOn(TermId id, const DependencyQuery& query) const
			{
				if (id == InvalidTerm || id >= m_term_place_masks.size())
					return false;
				if ((m_term_place_masks[id] & query.place_bit) == 0)
					return false;
				const Term* term = Get(id);
				if (!term)
					return false;
				if (id >= m_dependency_generations.size())
				{
					m_dependency_generations.resize(m_terms.size(), 0);
					m_dependency_results.resize(m_terms.size(), false);
				}
				if (m_dependency_generations[id] == query.generation)
					return m_dependency_results[id];
				bool result = false;
				if (term->operation == TermOperation::Place)
					result = term->function == query.function && term->place == query.place;
				else if (term->operation == TermOperation::Forall)
				{
					const bool bound_shadowed =
						term->function == query.function && term->place == query.place;
					result = DependsOn(term->right, query)
					      || (!bound_shadowed && DependsOn(term->left, query));
				}
				else
					result = DependsOn(term->left, query) || DependsOn(term->right, query);
				m_dependency_generations[id] = query.generation;
				m_dependency_results[id]     = result;
				return result;
			}

			TermId PackSpecCall(
				FunctionId                   callee,
				VerificationTypeId           return_type,
				const SmallVector<TermId, 8>& args
			)
			{
				Term term;
				term.operation = TermOperation::SpecCall;
				term.type      = return_type;
				term.function  = callee;
				term.value     = args.size();
				if (args.size() == 1)
					term.left = args[0];
				else if (args.size() == 2)
				{
					term.left  = args[0];
					term.right = args[1];
				}
				else if (args.size() >= 3)
				{
					term.left   = args[0];
					TermId tail = args.back();
					for (std::size_t idx = args.size() - 1; idx >= 2; --idx)
						tail = Intern(Term{
							TermOperation::Choice,
							args[idx - 1],
							tail,
							return_type,
							callee,
							PlaceId::Invalid(),
							0,
							false,
						});
					term.right = tail;
				}
				return Intern(term);
			}

			bool UnpackSpecCall(TermId spec_term, SmallVector<TermId, 8>& out) const
			{
				out.clear();
				const Term* term = Get(spec_term);
				if (!term || term->operation != TermOperation::SpecCall)
					return false;
				const std::size_t arity = static_cast<std::size_t>(term->value);
				if (arity == 0)
					return true;
				if (arity == 1)
				{
					if (term->left == InvalidTerm)
						return false;
					out.push_back(term->left);
					return true;
				}
				if (arity == 2)
				{
					if (term->left == InvalidTerm || term->right == InvalidTerm)
						return false;
					out.push_back(term->left);
					out.push_back(term->right);
					return true;
				}
				if (arity > 16 || term->left == InvalidTerm || term->right == InvalidTerm)
					return false;
				out.push_back(term->left);
				TermId cur = term->right;
				for (std::size_t idx = 1; idx + 1 < arity; ++idx)
				{
					const Term* pair = Get(cur);
					if (!pair || pair->operation != TermOperation::Choice
					    || pair->left == InvalidTerm || pair->right == InvalidTerm)
						return false;
					out.push_back(pair->left);
					cur = pair->right;
				}
				if (cur == InvalidTerm)
					return false;
				out.push_back(cur);
				return true;
			}

			bool IsStableExpression(TermId id) const
			{
				return id != InvalidTerm && id < m_term_flags.size()
				    && (m_term_flags[id] & kFlagStable) != 0;
			}

			bool HasAnyMemoryRead() const { return m_any_memory_read; }

			bool ReadsMemory(TermId id) const
			{
				return id != InvalidTerm && id < m_term_flags.size()
				    && (m_term_flags[id] & kFlagReadsMemory) != 0;
			}

			bool ContainsConditional(TermId id) const
			{
				return id != InvalidTerm && id < m_term_flags.size()
				    && (m_term_flags[id] & kFlagHasConditional) != 0;
			}

			bool IsAtomicForAffine(TermId id) const
			{
				return id == InvalidTerm || id >= m_term_flags.size()
				    || (m_term_flags[id] & kFlagAtomicAffine) != 0;
			}

			bool HasConstDivide(TermId id) const
			{
				return id != InvalidTerm && id < m_term_flags.size()
				    && (m_term_flags[id] & kFlagHasConstDivide) != 0;
			}

		private:
			void Rehash(std::size_t requested_capacity)
			{
				std::size_t capacity = 16;
				while (capacity < requested_capacity)
					capacity *= 2;
				std::vector<TermId> buckets(capacity, InvalidTerm);
				const std::size_t mask = capacity - 1;
				for (TermId id = 1; id < m_terms.size(); ++id)
				{
					std::size_t bucket = TermHash{}(m_terms[id]) & mask;
					while (buckets[bucket] != InvalidTerm)
						bucket = (bucket + 1) & mask;
					buckets[bucket] = id;
				}
				m_term_buckets.swap(buckets);
			}

			TermId ForValue(
				FunctionId                function_id,
				ValueId                   value,
				const Substitution*        substitution,
				std::uint32_t              substitution_generation
			)
			{
				if (!InRange(function_id, m_module.functions.size()))
					return InvalidTerm;
				const VerificationFunction& function = m_module.functions[function_id.value];
				if (!InRange(value, function.values.size()))
					return InvalidTerm;
				const std::size_t memo_index = m_value_offsets[function_id.value] + value.value;
				TermId& memo = substitution ? m_substitution_terms[memo_index]
				                            : m_value_terms[memo_index];
				if (substitution)
				{
					if (m_substitution_generations[memo_index] == substitution_generation
					    && memo != InvalidTerm)
						return memo;
					m_substitution_generations[memo_index] = substitution_generation;
					memo = InvalidTerm;
				}
				else if (memo != InvalidTerm)
					return memo;
				const VerificationValue& lowered_value = function.values[value.value];
				if (!InRange(lowered_value.definition, function.instructions.size()))
					return InvalidTerm;
				const VerificationInstruction& instruction =
					function.instructions[lowered_value.definition.value];
				auto operand = [&](std::uint32_t index)
				{
					if (index >= instruction.operand_count)
						return InvalidTerm;
					return ForValue(
						function_id,
						function.operands[instruction.first_operand + index],
						substitution,
						substitution_generation
					);
				};
				auto place_term = [&](PlaceId place)
				{
					if (substitution)
						if (const TermId replacement = substitution->Find(function_id, place))
							return replacement;
					return Place(function_id, place);
				};

				Term term;
				term.type        = instruction.type;
				term.function    = function_id;
				term.value       = instruction.immediate;
				term.is_wrapping = instruction.in_wrapping;
				term.is_negative = instruction.immediate_negative;
				switch (instruction.operation)
				{
					case VerificationOperation::Parameter:
						{
							std::size_t parameter = 0;
							for (const VerificationSymbol& symbol: function.symbols)
								if (symbol.kind == VerificationSymbolKind::Parameter)
								{
									if (parameter++ == instruction.immediate)
									{
										memo = place_term(symbol.place);
										return memo;
									}
								}
							return InvalidTerm;
						}
					case VerificationOperation::IntegerConstant:
					case VerificationOperation::BoolConstant:
						term.operation = TermOperation::Constant;
						break;
					case VerificationOperation::FloatConstant:
						{
							term.operation = TermOperation::FloatConstant;
							const std::uint32_t bw =
								InRange(instruction.type, m_module.types.size())
									? m_module.types[instruction.type.value].bit_width
									: 64;
							std::uint64_t bits  = 0;
							bool          exact = true;
							if (instruction.member
							    && ParseFloatLiteralValue(
									   m_module.String(instruction.member),
									   bw,
									   bits,
									   &exact
								   ))
							{
								term.value       = bits;
								term.is_negative = false;
								term.is_wrapping = !exact;
							}
							else
							{
								term.value       = 0;
								term.is_negative = true;  // sentinel: unparsed literal
							}
							break;
						}
					case VerificationOperation::FloatingConvert:
						term.operation = TermOperation::FloatConvert;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatToInt:
						term.operation = TermOperation::FloatToInt;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatingIsFinite:
						term.operation = TermOperation::FloatIsFinite;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatingTrunc:
						term.operation = TermOperation::FloatTrunc;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatingFloor:
						term.operation = TermOperation::FloatFloor;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatingCeil:
						term.operation = TermOperation::FloatCeil;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatingRound:
						term.operation = TermOperation::FloatRound;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatingNegate:
						term.operation = TermOperation::FloatNegate;
						term.left      = operand(0);
						break;
					case VerificationOperation::FloatingAdd:
						term.operation = TermOperation::FloatAdd;
						break;
					case VerificationOperation::FloatingSubtract:
						term.operation = TermOperation::FloatSubtract;
						break;
					case VerificationOperation::FloatingMultiply:
						term.operation = TermOperation::FloatMultiply;
						break;
					case VerificationOperation::FloatingDivide:
						term.operation = TermOperation::FloatDivide;
						break;
					case VerificationOperation::FloatingEqual:
						term.operation = TermOperation::FloatEqual;
						break;
					case VerificationOperation::FloatingNotEqual:
						term.operation = TermOperation::FloatNotEqual;
						break;
					case VerificationOperation::FloatingLess:
						term.operation = TermOperation::FloatLess;
						break;
					case VerificationOperation::FloatingLessEqual:
						term.operation = TermOperation::FloatLessEqual;
						break;
					case VerificationOperation::FloatingGreater:
						term.operation = TermOperation::FloatGreater;
						break;
					case VerificationOperation::FloatingGreaterEqual:
						term.operation = TermOperation::FloatGreaterEqual;
						break;
					case VerificationOperation::ByteStringConstant:
					case VerificationOperation::StringConstant:
					case VerificationOperation::LookupTable:
						term.operation = TermOperation::Sequence;
						break;
					case VerificationOperation::Load:
						memo = place_term(instruction.place);
						return memo;
					case VerificationOperation::Length:
						term.operation = TermOperation::Length;
						term.left      = operand(0);
						break;
					case VerificationOperation::Convert:
						term.operation = TermOperation::Convert;
						term.left      = operand(0);
						break;
					case VerificationOperation::Declassify:
						memo = operand(0);
						return memo;
					case VerificationOperation::RawPointer:
					case VerificationOperation::WideLoad:
					case VerificationOperation::WideStore:
					case VerificationOperation::CountTrailingZeros:
					case VerificationOperation::CountLeadingZeros:
					case VerificationOperation::PopCount:
					case VerificationOperation::ByteSwap:
					case VerificationOperation::BitReverse:
					case VerificationOperation::RotateLeft:
					case VerificationOperation::RotateRight:
					case VerificationOperation::BitExtractBits:
					case VerificationOperation::BitDeposit:
					case VerificationOperation::CarrylessMul:
					case VerificationOperation::AddWithCarry:
					case VerificationOperation::SubWithBorrow:
					case VerificationOperation::MulWide:
					case VerificationOperation::MulHigh:
					case VerificationOperation::ConstantTimeSelect:
					case VerificationOperation::Prefetch:
					case VerificationOperation::CpuHas:
					case VerificationOperation::SimdMismatch16:
					case VerificationOperation::SimdMismatch32:
					case VerificationOperation::VectorSplat:
					case VerificationOperation::VectorConstruct:
					case VerificationOperation::VectorExtract:
					case VerificationOperation::VectorInsert:
					case VerificationOperation::VectorLoad:
					case VerificationOperation::VectorStore:
					case VerificationOperation::VectorSaturatingAdd:
					case VerificationOperation::VectorSaturatingSub:
					case VerificationOperation::VectorMin:
					case VerificationOperation::VectorMax:
					case VerificationOperation::VectorAbs:
					case VerificationOperation::VectorAbsDiff:
					case VerificationOperation::VectorAvg:
					case VerificationOperation::VectorFma:
					case VerificationOperation::VectorCast:
					case VerificationOperation::VectorWidenLo:
					case VerificationOperation::VectorWidenHi:
					case VerificationOperation::VectorNarrowSat:
					case VerificationOperation::VectorNarrowTrunc:
					case VerificationOperation::VectorBitcast:
					case VerificationOperation::VectorSelect:
					case VerificationOperation::VectorMoveMask:
					case VerificationOperation::VectorAny:
					case VerificationOperation::VectorAll:
					case VerificationOperation::VectorMaskFirst:
					case VerificationOperation::VectorMaskFromBits:
					case VerificationOperation::VectorShuffle:
					case VerificationOperation::VectorTableLookup:
					case VerificationOperation::VectorZipLo:
					case VerificationOperation::VectorZipHi:
					case VerificationOperation::VectorUnzipLo:
					case VerificationOperation::VectorUnzipHi:
					case VerificationOperation::VectorShiftLanesLeft:
					case VerificationOperation::VectorShiftLanesRight:
					case VerificationOperation::VectorHorizontalSum:
					case VerificationOperation::VectorHorizontalSumWide:
					case VerificationOperation::VectorHorizontalMin:
					case VerificationOperation::VectorHorizontalMax:
					case VerificationOperation::VectorSad:
					case VerificationOperation::VectorDot:
					case VerificationOperation::NullConstant:
						term.operation = TermOperation::Opaque;
						term.value     = value.value;
						break;
					case VerificationOperation::CheckedNegate:
					case VerificationOperation::WrappingNegate:
						term.operation = TermOperation::Negate;
						term.left      = operand(0);
						break;
					case VerificationOperation::BitNot:
						term.operation = TermOperation::BitNot;
						term.left      = operand(0);
						break;
					case VerificationOperation::LogicalNot:
						term.operation = TermOperation::LogicalNot;
						term.left      = operand(0);
						break;
					case VerificationOperation::CheckedAdd:
					case VerificationOperation::WrappingAdd: term.operation = TermOperation::Add; break;
					case VerificationOperation::CheckedSubtract:
					case VerificationOperation::WrappingSubtract:
						term.operation = TermOperation::Subtract;
						break;
					case VerificationOperation::CheckedMultiply:
					case VerificationOperation::WrappingMultiply:
						term.operation = TermOperation::Multiply;
						break;
					case VerificationOperation::Divide: term.operation = TermOperation::Divide; break;
					case VerificationOperation::Remainder: term.operation = TermOperation::Remainder; break;
					case VerificationOperation::BitAnd: term.operation = TermOperation::BitAnd; break;
					case VerificationOperation::BitOr: term.operation = TermOperation::BitOr; break;
					case VerificationOperation::BitXor: term.operation = TermOperation::BitXor; break;
					case VerificationOperation::CheckedShiftLeft:
					case VerificationOperation::WrappingShiftLeft:
						term.operation = TermOperation::ShiftLeft;
						break;
					case VerificationOperation::ShiftRight:
						term.operation = TermOperation::ShiftRight;
						break;
					case VerificationOperation::Equal: term.operation = TermOperation::Equal; break;
					case VerificationOperation::NotEqual: term.operation = TermOperation::NotEqual; break;
					case VerificationOperation::Less: term.operation = TermOperation::Less; break;
					case VerificationOperation::LessEqual: term.operation = TermOperation::LessEqual; break;
					case VerificationOperation::Greater: term.operation = TermOperation::Greater; break;
					case VerificationOperation::GreaterEqual:
						term.operation = TermOperation::GreaterEqual;
						break;
					case VerificationOperation::SpecCall:
						{
							SmallVector<TermId, 8> args;
							for (std::uint32_t idx = 0; idx < instruction.operand_count; ++idx)
								args.push_back(operand(idx));
							memo = PackSpecCall(instruction.callee, instruction.type, args);
							return memo;
						}
					case VerificationOperation::Forall:
						{
							const TermId lo = operand(0);
							const TermId hi = operand(1);
							ValueId      body_cond;
							if (instruction.sub_block
							    && InRange(instruction.sub_block, function.blocks.size()))
							{
								SmallVector<BlockId, 16> pending_blocks;
								SmallVector<BlockId, 16> visited_blocks;
								pending_blocks.push_back(instruction.sub_block);
								while (!pending_blocks.empty() && visited_blocks.size() < 32
								       && !body_cond)
								{
									const BlockId blk_id = pending_blocks.back();
									pending_blocks.pop_back();
									if (!InRange(blk_id, function.blocks.size())
									    || std::find(
											   visited_blocks.begin(),
											   visited_blocks.end(),
											   blk_id
										   ) != visited_blocks.end())
										continue;
									visited_blocks.push_back(blk_id);
									const VerificationBlock& blk = function.blocks[blk_id.value];
									for (InstructionId iid = blk.first_instruction; iid;
									     iid = function.instructions[iid.value].next)
									{
										const VerificationInstruction& ins =
											function.instructions[iid.value];
										if (ins.operation == VerificationOperation::EnsuresClause
										    && ins.operand_count == 1)
										{
											body_cond = function.operands[ins.first_operand];
											break;
										}
									}
									const VerificationTerminator& t = blk.terminator;
									for (std::uint32_t ei = t.first_edge;
									     ei < t.first_edge + t.edge_count;
									     ++ei)
										if (ei < function.edges.size())
											pending_blocks.push_back(function.edges[ei].to);
								}
							}
							TermId body_term = InvalidTerm;
							if (body_cond)
							{
								Substitution body_sub =
									substitution ? *substitution : Substitution{};
								body_term = ForValue(function_id, body_cond, body_sub);
							}
							const TermId bounds = Intern(Term{
								TermOperation::Choice,
								lo,
								hi,
								instruction.type,
								function_id,
								PlaceId::Invalid(),
								0,
								false,
							});
							term.operation = TermOperation::Forall;
							term.left      = body_term;
							term.right     = bounds;
							term.function  = function_id;
							term.place     = instruction.place;
							term.value     = instruction.immediate != 0 ? 1u : 0u;
							break;
						}
					case VerificationOperation::LemmaCall:
						memo = InvalidTerm;
						return memo;
					case VerificationOperation::Phi:
						{
							if (instruction.phi_input_count == 2)
							{
								const VerificationPhiInput& first =
									function.phi_inputs[instruction.first_phi_input];
								const VerificationPhiInput& second =
									function.phi_inputs[instruction.first_phi_input + 1];
								if (instruction.sub_block
								    && InRange(instruction.sub_block, function.blocks.size())
								    && function.blocks[instruction.sub_block.value].terminator.kind
								           == VerificationTerminatorKind::Branch)
								{
									const VerificationTerminator& branch =
										function.blocks[instruction.sub_block.value].terminator;
									const TermId cond_term = ForValue(
										function_id,
										branch.value,
										substitution,
										substitution_generation
									);
									const TermId then_term = ForValue(
										function_id,
										first.value,
										substitution,
										substitution_generation
									);
									const TermId else_term = ForValue(
										function_id,
										second.value,
										substitution,
										substitution_generation
									);
									const TermId choice = Intern(Term{
										TermOperation::Choice,
										then_term,
										else_term,
										instruction.type,
										function_id,
										PlaceId::Invalid(),
										0,
										false,
									});
									term.operation = TermOperation::Conditional;
									term.left      = cond_term;
									term.right     = choice;
									break;
								}
								const TermId first_term = ForValue(
									function_id,
									first.value,
									substitution,
									substitution_generation
								);
								const Term* constant = Get(first_term);
								if (constant && constant->operation == TermOperation::Constant
								    && InRange(first.predecessor, function.blocks.size()))
								{
									const VerificationTerminator& branch =
										function.blocks[first.predecessor.value].terminator;
									if (branch.kind == VerificationTerminatorKind::Branch)
									{
										term.operation = constant->value == 0
										                   ? TermOperation::LogicalAnd
										                   : TermOperation::LogicalOr;
										term.left = ForValue(
											function_id,
											branch.value,
											substitution,
											substitution_generation
										);
										term.right = ForValue(
											function_id,
											second.value,
											substitution,
											substitution_generation
										);
										break;
									}
								}
							}
							if (term.operation == TermOperation::Invalid)
								term.operation = TermOperation::Opaque;
							break;
						}
					case VerificationOperation::Store:
					case VerificationOperation::Assume:
					case VerificationOperation::Assert:
					case VerificationOperation::EnsuresCheck:
					case VerificationOperation::EnsuresClause:
					case VerificationOperation::TerminationCheck:
					case VerificationOperation::LoopInvariant:
					case VerificationOperation::StructInvariant:
					case VerificationOperation::RefinementCheck:
					case VerificationOperation::Discard:
					case VerificationOperation::Invalid: return InvalidTerm;
					case VerificationOperation::ReturnResult:
						if (substitution && substitution->return_result != InvalidTerm)
						{
							memo = substitution->return_result;
							return memo;
						}
						term.operation = TermOperation::Opaque;
						term.value     = value.value;
						break;
					case VerificationOperation::Member:
						{
							if (instruction.operand_count == 1)
							{
								const ValueId base_val =
									function.operands[instruction.first_operand];
								if (InRange(base_val, function.values.size()))
								{
									const InstructionId def_id =
										function.values[base_val.value].definition;
									if (InRange(def_id, function.instructions.size()))
									{
										const VerificationInstruction& def =
											function.instructions[def_id.value];
										if (def.operation
										        == VerificationOperation::ConstructAggregate
										    && instruction.immediate < def.operand_count)
										{
											memo = ForValue(
												function_id,
												function.operands[def.first_operand
												                  + instruction.immediate],
												substitution,
												substitution_generation
											);
											return memo;
										}
									}
								}
							}
							term.operation = TermOperation::Opaque;
							term.value     = value.value;
							break;
						}
					case VerificationOperation::UnionTag:
						{
							if (instruction.operand_count == 1)
							{
								const ValueId base_val =
									function.operands[instruction.first_operand];
								if (InRange(base_val, function.values.size()))
								{
									const InstructionId def_id =
										function.values[base_val.value].definition;
									if (InRange(def_id, function.instructions.size()))
									{
										const VerificationInstruction& def =
											function.instructions[def_id.value];
										if (def.operation
										    == VerificationOperation::ConstructUnion)
										{
											term.operation = TermOperation::Constant;
											term.value     = def.immediate;
											break;
										}
									}
								}
							}
							term.operation = TermOperation::Opaque;
							term.value     = value.value;
							break;
						}
					case VerificationOperation::UnionPayload:
						{
							if (instruction.operand_count == 1)
							{
								const ValueId base_val =
									function.operands[instruction.first_operand];
								if (InRange(base_val, function.values.size()))
								{
									const InstructionId def_id =
										function.values[base_val.value].definition;
									if (InRange(def_id, function.instructions.size()))
									{
										const VerificationInstruction& def =
											function.instructions[def_id.value];
										if (def.operation
										        == VerificationOperation::ConstructUnion
										    && def.immediate == instruction.immediate
										    && def.operand_count == 1)
										{
											memo = ForValue(
												function_id,
												function.operands[def.first_operand],
												substitution,
												substitution_generation
											);
											return memo;
										}
									}
								}
							}
							term.operation = TermOperation::Opaque;
							term.value     = value.value;
							break;
						}
					case VerificationOperation::Index:
						if (substitution != nullptr && instruction.operand_count == 2)
						{
							term.operation = TermOperation::Element;
							term.left      = operand(0);
							term.right     = operand(1);
							break;
						}
						term.operation = TermOperation::Opaque;
						term.value     = value.value;
						break;
					case VerificationOperation::AllocateAutomatic:
					case VerificationOperation::AllocationFailed:
					case VerificationOperation::SubSlice:
					case VerificationOperation::BitExtract:
					case VerificationOperation::ConstructAggregate:
					case VerificationOperation::ConstructUnion:
					case VerificationOperation::Call:
					case VerificationOperation::RangeHasNext:
					case VerificationOperation::RangeElement:
						term.operation = TermOperation::Opaque;
						term.value     = value.value;
						break;
				}
				if (term.operation == TermOperation::Add || term.operation == TermOperation::Subtract
				    || term.operation == TermOperation::Multiply
				    || term.operation == TermOperation::Divide
				    || term.operation == TermOperation::Remainder
				    || term.operation == TermOperation::BitAnd || term.operation == TermOperation::BitOr
				    || term.operation == TermOperation::BitXor
				    || term.operation == TermOperation::ShiftLeft
				    || term.operation == TermOperation::ShiftRight
				    || term.operation == TermOperation::Equal
				    || term.operation == TermOperation::NotEqual
				    || term.operation == TermOperation::Less
				    || term.operation == TermOperation::LessEqual
				    || term.operation == TermOperation::Greater
				    || term.operation == TermOperation::GreaterEqual
				    || term.operation == TermOperation::FloatAdd
				    || term.operation == TermOperation::FloatSubtract
				    || term.operation == TermOperation::FloatMultiply
				    || term.operation == TermOperation::FloatDivide
				    || term.operation == TermOperation::FloatEqual
				    || term.operation == TermOperation::FloatNotEqual
				    || term.operation == TermOperation::FloatLess
				    || term.operation == TermOperation::FloatLessEqual
				    || term.operation == TermOperation::FloatGreater
				    || term.operation == TermOperation::FloatGreaterEqual)
				{
					term.left  = operand(0);
					term.right = operand(1);
				}
				memo = Intern(term);
				return memo;
			}

			static constexpr std::uint8_t kFlagStable         = 1u << 0;
			static constexpr std::uint8_t kFlagReadsMemory    = 1u << 1;
			static constexpr std::uint8_t kFlagHasConditional = 1u << 2;
			static constexpr std::uint8_t kFlagAtomicAffine   = 1u << 3;
			static constexpr std::uint8_t kFlagHasConstDivide = 1u << 4;

			const VerificationModule&  m_module;
			std::deque<Term>           m_terms;
			std::vector<TermId>        m_term_buckets;
			std::vector<std::uint8_t>  m_term_flags;
			std::vector<std::uint64_t> m_term_place_masks;
			bool                       m_any_memory_read = false;
			std::vector<std::size_t>   m_value_offsets;
			std::vector<TermId>        m_value_terms;
			std::vector<TermId>        m_substitution_terms;
			std::vector<std::uint32_t> m_substitution_generations;
			std::uint32_t              m_substitution_generation = 0;
			mutable std::vector<std::uint32_t> m_dependency_generations;
			mutable std::vector<bool>          m_dependency_results;
			mutable std::uint32_t              m_dependency_generation = 0;
		};

		struct FactStorage
		{
			ChunkArena<Interval>      intervals;
			ChunkArena<FloatRange>    float_ranges;
			ChunkArena<Congruence>    congruences;
			ChunkArena<TermId>        terms;
			ChunkArena<std::uint64_t> lengths;
			ChunkArena<std::uint8_t>  flags;
			std::uint64_t             vec_version = 0;

			void Reset()
			{
				intervals.Reset();
				float_ranges.Reset();
				congruences.Reset();
				terms.Reset();
				lengths.Reset();
				flags.Reset();
			}

			std::size_t PeakChunkCount() const
			{
				return intervals.PeakSize() + float_ranges.PeakSize() + congruences.PeakSize()
				     + terms.PeakSize() + lengths.PeakSize() + flags.PeakSize();
			}

			std::size_t PageCount() const
			{
				return intervals.PageCount() + float_ranges.PageCount() + congruences.PageCount()
				     + terms.PageCount() + lengths.PageCount() + flags.PageCount();
			}
		};

		struct FactsQueryStamp
		{
			std::uint64_t intervals        = 0;
			std::uint64_t float_ranges     = 0;
			std::uint64_t congruences      = 0;
			std::uint64_t region_intervals = 0;
			std::uint64_t value_sources    = 0;
			std::uint64_t aliases          = 0;
			std::uint64_t at_most_length   = 0;
			std::uint64_t less_than_length = 0;
			std::uint64_t less_equal       = 0;
			std::uint64_t less_than        = 0;
			std::uint64_t minimum_lengths  = 0;
			std::uint64_t length_intervals = 0;
			std::uint64_t length_sources   = 0;
			std::uint64_t nonzero          = 0;
			std::uint64_t not_equal_const  = 0;
			std::uint64_t not_equal        = 0;
			std::uint64_t element_facts    = 0;
			std::uint64_t forall_facts     = 0;
			std::uint64_t disjunctions     = 0;

			bool operator==(const FactsQueryStamp& o) const
			{
				return intervals == o.intervals && float_ranges == o.float_ranges
				    && congruences == o.congruences && region_intervals == o.region_intervals
				    && value_sources == o.value_sources && aliases == o.aliases
				    && at_most_length == o.at_most_length
				    && less_than_length == o.less_than_length && less_equal == o.less_equal
				    && less_than == o.less_than && minimum_lengths == o.minimum_lengths
				    && length_intervals == o.length_intervals && length_sources == o.length_sources
				    && nonzero == o.nonzero && not_equal_const == o.not_equal_const
				    && not_equal == o.not_equal && element_facts == o.element_facts
				    && forall_facts == o.forall_facts && disjunctions == o.disjunctions;
			}
			bool operator!=(const FactsQueryStamp& o) const { return !(*this == o); }
		};

		struct FactsReduceStamp
		{
			std::uint64_t intervals        = 0;
			std::uint64_t congruences      = 0;
			std::uint64_t aliases          = 0;
			std::uint64_t value_sources    = 0;
			std::uint64_t less_equal       = 0;
			std::uint64_t less_than        = 0;
			std::uint64_t nonzero          = 0;
			std::uint64_t not_equal_const  = 0;
			std::uint64_t minimum_lengths  = 0;
			std::uint64_t length_intervals = 0;
			std::uint64_t length_sources   = 0;

			bool operator==(const FactsReduceStamp& o) const
			{
				return intervals == o.intervals && congruences == o.congruences
				    && aliases == o.aliases && value_sources == o.value_sources
				    && less_equal == o.less_equal && less_than == o.less_than
				    && nonzero == o.nonzero && not_equal_const == o.not_equal_const
				    && minimum_lengths == o.minimum_lengths
				    && length_intervals == o.length_intervals && length_sources == o.length_sources;
			}
		};

		struct Facts
		{
			explicit Facts(FactStorage& storage)
				: intervals(storage.intervals)
				, float_ranges(storage.float_ranges)
				, congruences(storage.congruences)
				, region_intervals(storage.intervals)
				, value_sources(storage.terms)
				, aliases(storage.terms)
				, live_places(storage.flags)
				, at_most_length(storage.terms)
				, less_than_length(storage.terms)
				, less_equal(storage.vec_version)
				, less_than(storage.vec_version)
				, minimum_lengths(storage.lengths)
				, length_intervals(storage.intervals)
				, length_sources(storage.terms)
				, nonzero(storage.vec_version)
				, not_equal_const(storage.vec_version)
				, not_equal(storage.vec_version)
				, element_facts(storage.vec_version)
				, forall_facts(storage.vec_version)
				, disjunctions(storage.vec_version)
			{}

			FactsQueryStamp QueryStamp() const
			{
				return FactsQueryStamp{
					intervals.Version(),
					float_ranges.Version(),
					congruences.Version(),
					region_intervals.Version(),
					value_sources.Version(),
					aliases.Version(),
					at_most_length.Version(),
					less_than_length.Version(),
					less_equal.Version(),
					less_than.Version(),
					minimum_lengths.Version(),
					length_intervals.Version(),
					length_sources.Version(),
					nonzero.Version(),
					not_equal_const.Version(),
					not_equal.Version(),
					element_facts.Version(),
					forall_facts.Version(),
					disjunctions.Version(),
				};
			}

			FactsReduceStamp ReduceStamp() const
			{
				return FactsReduceStamp{
					intervals.Version(),
					congruences.Version(),
					aliases.Version(),
					value_sources.Version(),
					less_equal.Version(),
					less_than.Version(),
					nonzero.Version(),
					not_equal_const.Version(),
					minimum_lengths.Version(),
					length_intervals.Version(),
					length_sources.Version(),
				};
			}

			CowTable<Interval>      intervals;
			CowTable<FloatRange>    float_ranges;
			CowTable<Congruence>    congruences;
			// One conservative scalar-value interval per memory region. This is a
			// deliberately bounded first tier: it does not create per-index facts.
			CowTable<Interval>      region_intervals;
			// A compact equality source for a place or opaque SSA value. This is
			// primarily how a cached conditional call result remains correlated
			// with the caller's later branches.
			CowTable<TermId>        value_sources;
			// Flat depth-1 equivalence-class map from aliased Place terms to their
			// canonical root Place. Keeping aliases out of `less_equal` keeps local
			// alias chains O(N) instead of O(N^3 - N^4).
			CowTable<TermId>        aliases;
			// Places that have been introduced into `facts` so fresh local
			// declarations skip O(|facts|) ForgetPlace scans.
			CowTable<std::uint8_t>  live_places;
			CowTable<TermId>        at_most_length;
			CowTable<TermId>        less_than_length;
			TrackedSmallVector<std::pair<TermId, TermId>, 32> less_equal;
			TrackedSmallVector<std::pair<TermId, TermId>, 16> less_than;
			CowTable<std::uint64_t> minimum_lengths;
			CowTable<Interval>      length_intervals;
			CowTable<TermId>        length_sources;
			TrackedSmallVector<TermId, 32> nonzero;
			TrackedSmallVector<std::pair<TermId, Int128>, 16> not_equal_const;
			TrackedSmallVector<std::pair<TermId, TermId>, 8>  not_equal;
			struct RecurrenceUpdate
			{
				TermId       term  = InvalidTerm;
				std::int64_t delta = 0;
				bool          valid = true;

				bool operator==(const RecurrenceUpdate& other) const
				{
					return term == other.term && delta == other.delta && valid == other.valid;
				}
			};
			struct ElementFact
			{
				TermId   sequence = InvalidTerm;
				TermId   index    = InvalidTerm;
				TermId   value    = InvalidTerm;
				RegionId region;

				bool operator==(const ElementFact& other) const
				{
					return sequence == other.sequence && index == other.index
					    && value == other.value && region == other.region;
				}
			};
			TrackedSmallVector<ElementFact, 16> element_facts;
			struct ForallFact
			{
				TermId     lo        = InvalidTerm;
				TermId     hi        = InvalidTerm;
				TermId     body      = InvalidTerm;
				FunctionId owner;
				PlaceId    var_place;
				bool       inclusive = false;

				bool operator==(const ForallFact& other) const
				{
					return lo == other.lo && hi == other.hi && body == other.body
					    && owner == other.owner && var_place == other.var_place
					    && inclusive == other.inclusive;
				}
			};
			TrackedSmallVector<ForallFact, 8> forall_facts;
			// Guarded disjunctions (`lhs || rhs`) assumed from `ensures`/`requires`; discharged
			// when one side becomes provably false along a branch.
			TrackedSmallVector<std::pair<TermId, TermId>, 8> disjunctions;
			SmallVector<RecurrenceUpdate, 16> recurrence_updates;
			bool                              has_reduced_stamp   = false;
			FactsReduceStamp                  last_reduced_stamp;
			std::uint64_t                     last_iv_to_cong_ver = std::numeric_limits<std::uint64_t>::max();
			std::uint64_t                     last_cong_to_iv_ver = std::numeric_limits<std::uint64_t>::max();
			std::uint64_t                     last_cong_iv_ver    = std::numeric_limits<std::uint64_t>::max();
		};

		struct ProofIntervalCacheEntry
		{
			Interval      value;
			std::uint32_t generation = 0;
			std::uint8_t  state      = 0;
		};

		struct ProofRelationCacheEntry
		{
			TermId       left   = InvalidTerm;
			TermId       right  = InvalidTerm;
			std::uint8_t state  = 0;
			bool         result = false;
		};

		struct ProofCongruenceCacheEntry
		{
			Congruence    value;
			std::uint32_t generation = 0;
			std::uint8_t  state      = 0;
		};

		struct ProofAffineCacheEntry
		{
			AffineExpression expr;
			std::uint64_t    coeff_hash = 0;
			std::uint8_t     state      = 0;
		};

		struct QueryEdgeHashEntry
		{
			std::uint64_t coeff_hash  = 0;
			std::uint32_t edge_index  = 0;
			std::uint32_t affine_slot = 0;

			bool operator<(const QueryEdgeHashEntry& other) const
			{
				return coeff_hash < other.coeff_hash
				    || (coeff_hash == other.coeff_hash && edge_index < other.edge_index);
			}
		};

		struct QueryRelDiffEntry
		{
			std::uint64_t    coeff_hash = 0;
			std::uint32_t    edge_index = 0;
			AffineExpression diff;
		};

		// Per-Facts isolated cache frame. Nested queries on a different `Facts`
		// (e.g. `EvaluateFloatTerm` on `Conditional` `then_facts`/`else_facts`)
		// push a fresh frame onto a pointer-stable `std::deque<QueryFrame>`, leaving
		// every outer iterator, relation slot, interval/congruence table, and edge
		// index completely untouched.
		struct QueryFrame
		{
			std::vector<ProofIntervalCacheEntry>   intervals;
			std::vector<ProofCongruenceCacheEntry> congruences;
			std::vector<ProofRelationCacheEntry>   relations;
			std::vector<std::uint32_t>             rel_buckets;
			std::uint32_t                          edge_index_gen         = 0;
			bool                                   has_const_divide_eq    = false;
			std::vector<QueryEdgeHashEntry>        le_entries;
			std::vector<QueryEdgeHashEntry>        lt_entries;
			std::vector<std::uint32_t>             spec_le_edges;
			std::vector<std::uint32_t>             wrap_le_edges;
			std::vector<std::uint32_t>             wrap_lt_edges;
			std::vector<std::uint32_t>             invalid_le_edges;
			std::vector<std::uint32_t>             invalid_lt_edges;
			std::vector<std::uint64_t>             lt_gaps;
			std::uint32_t                          lt_gaps_gen            = 0;
			std::uint32_t                          rel_diff_gen           = 0;
			std::vector<QueryRelDiffEntry>         le_diffs;
			std::vector<QueryRelDiffEntry>         lt_diffs;
			std::uint32_t                          query_generation       = 0;
			std::uint32_t                          affine_generation      = 0;
			bool                                   cached_query_valid     = false;
			FactsQueryStamp                        cached_query_stamp;
			int                                    cached_unfold_depth    = 0;
			bool                                   cached_checking_contra = false;
			bool                                   cached_affine_valid    = false;
			bool                                   affine_used_quick_iv   = false;
			std::uint64_t                          cached_affine_aliases  = 0;
			std::uint64_t                          cached_affine_le       = 0;
			std::uint64_t                          cached_affine_lt       = 0;
			std::uint64_t                          cached_affine_iv       = 0;
			std::uint64_t                          cached_affine_vs       = 0;
			std::uint64_t                          cached_affine_len_iv   = 0;
			std::uint64_t                          cached_affine_len_src  = 0;
			std::uint64_t                          cached_affine_min_len  = 0;
		};

		struct ProofQueryCache
		{
			std::uint32_t                         generation        = 0;
			std::uint32_t                         affine_generation = 0;
			std::uint32_t*                        depth_ptr         = nullptr;
			std::uint32_t*                        cycle_hits_ptr    = nullptr;
			QueryFrame**                          active_frame_ptr  = nullptr;
			QueryFrame*                           prev_frame        = nullptr;
			std::deque<QueryFrame>*               nested_frames_ptr = nullptr;
			std::unordered_map<TermId, KnownBits> known_bits;
			std::unordered_set<TermId>            known_bits_active;

			ProofQueryCache(
				std::uint32_t           gen,
				std::uint32_t           af_gen,
				std::uint32_t*          depth,
				std::uint32_t*          cycle_hits,
				QueryFrame**            active_frame,
				QueryFrame*             previous_frame,
				std::deque<QueryFrame>* nested_frames
			)
				: generation(gen)
				, affine_generation(af_gen)
				, depth_ptr(depth)
				, cycle_hits_ptr(cycle_hits)
				, active_frame_ptr(active_frame)
				, prev_frame(previous_frame)
				, nested_frames_ptr(nested_frames)
			{}
			ProofQueryCache(const ProofQueryCache&)            = delete;
			ProofQueryCache& operator=(const ProofQueryCache&) = delete;
			ProofQueryCache(ProofQueryCache&& other) noexcept
				: generation(other.generation)
				, affine_generation(other.affine_generation)
				, depth_ptr(other.depth_ptr)
				, cycle_hits_ptr(other.cycle_hits_ptr)
				, active_frame_ptr(other.active_frame_ptr)
				, prev_frame(other.prev_frame)
				, nested_frames_ptr(other.nested_frames_ptr)
				, known_bits(std::move(other.known_bits))
				, known_bits_active(std::move(other.known_bits_active))
			{
				other.depth_ptr         = nullptr;
				other.cycle_hits_ptr    = nullptr;
				other.active_frame_ptr  = nullptr;
				other.prev_frame        = nullptr;
				other.nested_frames_ptr = nullptr;
			}
			~ProofQueryCache()
			{
				if (prev_frame != nullptr && active_frame_ptr != nullptr
				    && nested_frames_ptr != nullptr && !nested_frames_ptr->empty())
				{
					*active_frame_ptr = prev_frame;
					nested_frames_ptr->pop_back();
				}
				if (depth_ptr && --(*depth_ptr) == 0 && cycle_hits_ptr && *cycle_hits_ptr != 0)
				{
					*cycle_hits_ptr = 0;
					if (active_frame_ptr && *active_frame_ptr)
						(*active_frame_ptr)->cached_query_valid = false;
				}
			}
		};

		std::uint64_t HashAffineCoefficients(const AffineExpression& expr)
		{
			std::uint64_t h = 14695981039346656037ULL;
			h ^= expr.coefficients.size();
			h *= 1099511628211ULL;
			for (const AffineCoefficient& c: expr.coefficients)
			{
				h ^= c.term;
				h *= 1099511628211ULL;
				h ^= static_cast<std::uint64_t>(c.coefficient);
				h *= 1099511628211ULL;
			}
			return h;
		}

		struct GuardedResultCase
		{
			TermId guard  = InvalidTerm;
			TermId result = InvalidTerm;
		};

		struct BoundedTermRewrite
		{
			static constexpr std::size_t Capacity = 128;
			std::array<std::pair<TermId, TermId>, Capacity> memo{};
			std::size_t memo_size = 0;
			std::size_t work      = 0;
			bool        exhausted = false;

			bool Spend()
			{
				if (work >= Capacity)
				{
					exhausted = true;
					return false;
				}
				++work;
				return true;
			}
		};

		struct FunctionSummary
		{
			SmallVector<PlaceId, 8> upper_bound_parameters;
			SmallVector<GuardedResultCase, 8> guarded_results;
			ValueId                       expression_result;
			bool                          has_result       = false;
			bool                          guarded_complete = false;
			bool                          supported        = true;
		};

		struct SpecEvalKey
		{
			FunctionId              callee;
			SmallVector<Int128, 6>  args;

			bool operator==(const SpecEvalKey& other) const
			{
				return callee == other.callee && args.size() == other.args.size()
				    && std::equal(args.begin(), args.end(), other.args.begin());
			}
		};

		struct SpecEvalKeyHash
		{
			std::size_t operator()(const SpecEvalKey& key) const
			{
				std::size_t h = key.callee.value;
				for (Int128 a: key.args)
				{
					const auto lo = static_cast<std::uint64_t>(static_cast<UInt128>(a));
					const auto hi = static_cast<std::uint64_t>(static_cast<UInt128>(a) >> 64);
					h ^= static_cast<std::size_t>(lo) + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
					h ^= static_cast<std::size_t>(hi) + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
				}
				return h;
			}
		};

		class IRProver
		{
		public:
			explicit IRProver(
				const VerificationModule& module,
				const ProofOptions&       options = {},
				ProofCache*               cache   = nullptr
			)
				: m_module(module)
				, m_terms(module)
				, m_options(options)
				, m_proof_cache(cache)
				, m_smt_backend(CreateSmtBackend(options.smt))
			{
				m_function_summaries.resize(module.functions.size());
				m_function_summary_states.resize(module.functions.size(), 0);
				for (std::size_t index = 0; index < module.types.size(); ++index)
					if (module.types[index].kind == VerificationTypeKind::Bool)
					{
						m_bool_type = VerificationTypeId::FromIndex(
							static_cast<std::uint32_t>(index)
						);
						break;
					}
				std::size_t term_capacity = 1;
				for (const VerificationFunction& function: module.functions)
					term_capacity += function.values.size() + function.places.size();
				m_root_frame.intervals.reserve(term_capacity);
				m_root_frame.relations.reserve(term_capacity);
			}

			IRProver(const IRProver& tpl, ProofCache* cache)
				: m_module(tpl.m_module)
				, m_terms(tpl.m_terms)
				, m_options(tpl.m_options)
				, m_proof_cache(cache)
				, m_smt_backend(CreateSmtBackend(tpl.m_options.smt))
				, m_function_summaries(tpl.m_function_summaries)
				, m_function_summary_states(tpl.m_function_summary_states)
				, m_may_alias_cache(tpl.m_may_alias_cache)
				, m_spec_eval_cache(tpl.m_spec_eval_cache)
				, m_bool_type(tpl.m_bool_type)
			{
				const std::size_t cap = std::max<std::size_t>(m_terms.Size(), 64u);
				m_root_frame.intervals.reserve(cap);
				m_root_frame.relations.reserve(cap);
			}

			IRProver(const IRProver&)            = delete;
			IRProver& operator=(const IRProver&) = delete;
			IRProver(IRProver&&)                 = delete;
			IRProver& operator=(IRProver&&)      = delete;

			void                         PrepareCalledSummaries();
			bool                         WasCancelled() const { return m_result.cancelled; }
			const auto&                  Statistics() const { return m_result.statistics; }
			VerificationProofResult      RunOne(std::size_t function_index);

		private:
			struct BlockInput
			{
				std::optional<Facts> facts;
				std::size_t          changes = 0;
			};

			struct TransferResult
			{
				std::vector<std::pair<BlockId, Facts>> successors;
			};

			const VerificationType* Type(VerificationTypeId id) const;
			const VerificationType* Type(TermId term) const { return m_terms.Type(term); }
			SourceSpan Span(OriginId origin) const;
			ProofQueryCache BeginProofQuery(const Facts& facts) const;
			void            InvalidateQueryCaches() const;
			OriginId ValueOrigin(const VerificationFunction& function, ValueId value) const;
			bool OriginIs(OriginId origin, OriginKind kind) const;
			TermId OperandTerm(
				const VerificationFunction&    function,
				const VerificationInstruction& instruction,
				std::uint32_t                  index
			);
			Interval EvaluateTerm(TermId term, const Facts& facts) const;
			Interval EvaluateTerm(
				TermId          term,
				const Facts&    facts,
				ProofQueryCache& cache
			) const;
			FloatRange EvaluateFloatTerm(
				TermId       term,
				const Facts& facts,
				int          depth = 0
			) const;
			std::optional<bool> EvaluateFloatPredicate(
				const Term&  term,
				const Facts& facts
			) const;
			void RefineFloatPredicate(
				const Term& term,
				bool        truth,
				Facts&      facts
			) const;
			bool ContainsFloatPredicate(TermId term, int depth = 0) const;
			Congruence EvaluateCongruence(TermId term, const Facts& facts) const;
			Congruence EvaluateCongruence(
				TermId           term,
				const Facts&     facts,
				ProofQueryCache* cache
			) const;
			Congruence EvaluateCongruenceImpl(
				TermId           term,
				const Facts&     facts,
				ProofQueryCache* cache,
				std::uint32_t    cong_gen
			) const;
			std::uint32_t GetTermAffineSlot(
				TermId           term,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			const ProofAffineCacheEntry& GetTermAffine(
				TermId           term,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			void EnsureQueryEdgeIndex(const Facts& facts, ProofQueryCache& cache) const;
			void EnsureQueryRelDiffIndex(const Facts& facts, ProofQueryCache& cache) const;
			std::uint64_t CachedStrictGap(
				std::uint32_t    edge_index,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			bool AddAffineTermCached(
				AffineExpression& expression,
				TermId            term,
				std::int64_t      multiplier,
				const Facts&      facts,
				ProofQueryCache&  cache
			) const;
			AffineExpression NormalizeAffineCached(
				TermId           left,
				TermId           right,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			AffineExpression NormalizeAffineWithEqualitiesCached(
				TermId           left,
				TermId           right,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			std::size_t LookupOrInsertRelationCache(TermId left, TermId right, bool& hit, bool& cached_val) const;
			KnownBits EvaluateKnownBits(
				TermId           term,
				const Facts&     facts,
				ProofQueryCache* cache = nullptr,
				unsigned         depth = 0
			) const;
			Interval EvaluateLength(TermId sequence, const Facts& facts) const;
			bool ProvesTermLessEqual(TermId left, TermId right, const Facts& facts) const;
			bool ProvesTermLessEqual(
				TermId          left,
				TermId          right,
				const Facts&    facts,
				ProofQueryCache& cache
			) const;
			bool ProvesTermLessEqualWithoutEvaluation(
				TermId           left,
				TermId           right,
				const Facts&     facts,
				ProofQueryCache* cache = nullptr
			) const;
			bool ProvesTermAtMostLength(TermId term, TermId sequence, const Facts& facts) const;
			bool ProvesTermAtMostLength(
				TermId          term,
				TermId          sequence,
				const Facts&    facts,
				ProofQueryCache& cache
			) const;
			bool ProvesTermBelowLength(TermId index, TermId sequence, const Facts& facts) const;
			bool ProvesTermBelowLength(
				TermId           index,
				TermId           sequence,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			TermId CanonicalAlias(TermId term, const Facts& facts) const;
			void   ReparentAliases(Facts& facts, TermId target) const;
			void   MaterializeAlias(Facts& facts, TermId alias) const;
			bool   IsKnownNonzero(
				TermId           term,
				const Facts&     facts,
				ProofQueryCache* cache = nullptr
			) const;
			bool   IsKnownNotEqualConst(TermId term, Int128 value, const Facts& facts) const;
			bool ProveCondition(TermId condition, const Facts& facts) const;
			std::string ImpossibleConditionDetail(TermId condition, const Facts& facts) const;
			void RefineTrue(TermId condition, Facts& facts) const;
			void RefineFalse(TermId condition, Facts& facts) const;
			void RefineComparison(
				TermId        left,
				TermId        right,
				TermOperation operation,
				Facts&        facts
			) const;
			ScaledQuotient ParseScaledQuotient(
				TermId                   term,
				const Facts&             facts,
				SmallVector<TermId, 16>& visited
			) const;
			Interval EvaluateAffineExpression(
				const AffineExpression& expression,
				const Facts&            facts,
				ProofQueryCache&         cache
			) const;
			bool AddScaledAffine(
				AffineExpression&       target,
				const AffineExpression& source,
				std::uint64_t           scale
			) const;
			bool AddSignedScaledAffine(
				AffineExpression&       target,
				const AffineExpression& source,
				std::int64_t            scale
			) const;
			void TightenAffineFacts(Facts& facts) const;
			void ReduceFacts(Facts& facts) const;
			Facts JoinFacts(Facts left, const Facts& right) const;
			Facts WidenFacts(const Facts& previous, Facts next) const;
			Facts NarrowFacts(const Facts& previous, Facts next) const;
			bool FactsEqual(const Facts& left, const Facts& right) const;
			void ForgetPlace(
				Facts&                          facts,
				const TermArena::DependencyQuery& dependency
			) const;
			Facts InitialFacts(const VerificationFunction& function);
			void ProcessInstruction(
				const VerificationFunction&    function,
				const VerificationInstruction& instruction,
				Facts&                         facts,
				bool                           emit
			);
			std::optional<Int128> EvaluateSpecCall(
				FunctionId                    callee_id,
				const SmallVector<Int128, 8>& args,
				std::size_t&                  step_budget,
				std::size_t                   depth = 0
			) const;
			TermId UnfoldSpecTerm(TermId spec_term, const Facts& facts) const;
			TermId SimplifyTerm(TermId term, const Facts& facts, int depth = 0) const;
			TermId SimplifyAdditiveTerm(TermId term) const;
			bool   TermsCongruent(
				TermId           left,
				TermId           right,
				const Facts&     facts,
				ProofQueryCache& cache,
				int              depth = 0
			) const;
			bool   TermsCongruent(
				TermId       left,
				TermId       right,
				const Facts& facts
			) const;
			void UnfoldTrackedSpecCalls(Facts& facts) const;
			bool IsContradictory(const Facts& facts) const;
			void InstantiateForall(
				const Facts::ForallFact& forall_fact,
				TermId                   argument,
				Facts&                   facts
			) const;
			void TryInstantiateForallsForIndex(
				TermId sequence,
				TermId index,
				TermId result_term,
				Facts& facts
			) const;
			bool ProveForall(Term forall_term, const Facts& facts) const;
			void CheckForallBody(
				const VerificationFunction&    function,
				const VerificationInstruction& instruction,
				const Facts&                   facts
			);
			void AddZeroInitForall(
				const VerificationFunction& function,
				PlaceId                     array_place,
				TermId                      extent_term,
				VerificationTypeId          element_type,
				Facts&                      facts
			) const;
			void UpdateForallsOnElementStore(
				const VerificationFunction& function,
				RegionId                    written_region,
				TermId                      written_seq,
				TermId                      written_index,
				Facts&                      facts
			) const;
			bool ForallBodyReadsRegionOnlyAtVar(
				TermId       body,
				FunctionId   owner,
				PlaceId      var_place,
				RegionId     region,
				TermId       written_seq,
				const Facts& facts,
				bool&        reads_region
			) const;
			TransferResult TransferBlock(
				const VerificationFunction& function,
				BlockId                    block,
				Facts                      facts,
				bool                       emit,
				InstructionId              stop_after = InstructionId::Invalid()
			);
			std::vector<BlockInput> ComputeBlockInputs(const VerificationFunction& function);
			std::vector<BlockInput> ComputeBlockInputs(
				const VerificationFunction& function,
				Facts                       entry_facts,
				InstructionId               stop_after = InstructionId::Invalid()
			);
			void AnalyzeFunction(const VerificationFunction& function, bool emit);
			Facts BindCallFacts(
				const VerificationFunction&    caller,
				const VerificationInstruction& call,
				const VerificationFunction&    callee,
				const Facts&                   caller_facts
			);
			FunctionSummary ComputeFunctionSummary(
				const VerificationFunction& function,
				const std::vector<BlockInput>& inputs
			);
			void ComputeGuardedResultSummary(
				const VerificationFunction&    function,
				const std::vector<BlockInput>&  inputs,
				const SmallVector<PlaceId, 8>& stable_parameters,
				FunctionSummary&                summary
			);
			const FunctionSummary& GetFunctionSummary(
				const VerificationFunction& function
			);
			void CheckCallContracts(
				const VerificationFunction&    caller,
				const VerificationInstruction& call,
				const VerificationFunction&    callee,
				const Facts&                   caller_facts
			);
			void ApplyCallEnsures(
				const VerificationFunction&       caller,
				const VerificationInstruction&    call,
				const VerificationFunction&       callee,
				const SmallVector<TermId, 16>&    old_arg_terms,
				Facts&                            caller_facts
			);
			TermId UnwrapValuePreservingConvert(TermId term, const Facts& facts) const;
			TermId UnwrapValuePreservingConvert(
				TermId           term,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			bool ProveStrictLess(TermId left, TermId right, const Facts& facts) const;
			bool ProveStrictLess(
				TermId           left,
				TermId           right,
				const Facts&     facts,
				ProofQueryCache& cache
			) const;
			bool ProveConditionFalse(TermId condition, const Facts& facts) const;
			void DischargeDisjunctions(Facts& facts) const;
			Substitution BuildCallSubstitution(
				const VerificationFunction&    caller,
				const VerificationInstruction& call,
				const VerificationFunction&    callee
			);
			bool IsInstantiableResult(
				TermId                       term,
				FunctionId                   function,
				const SmallVector<PlaceId, 8>& stable_parameters
			) const;
			TermId ResolveValueSources(
				TermId             term,
				const Facts&       facts,
				BoundedTermRewrite& rewrite
			) const;
			TermId SubstituteSummaryTerm(
				TermId              term,
				FunctionId          function,
				const Substitution& substitution,
				BoundedTermRewrite& rewrite,
				bool                keep_unmapped = false
			) const;
			TermId BooleanConstant(bool value) const;
			TermId MakeLogicalNot(TermId term, BoundedTermRewrite& rewrite) const;
			TermId MakeLogicalBinary(
				TermOperation       operation,
				TermId              left,
				TermId              right,
				BoundedTermRewrite& rewrite
			) const;
			TermId MakeConditional(
				TermId              guard,
				TermId              when_true,
				TermId              when_false,
				BoundedTermRewrite& rewrite
			) const;
			void ProcessCall(
				const VerificationFunction&    function,
				const VerificationInstruction& instruction,
				Facts&                         facts,
				bool                           emit
			);
			struct SmtFallbackOutcome
			{
				bool                                             proved = false;
				std::vector<std::pair<std::string, std::string>> counterexample;
				std::optional<KernelFarkasCertificate>           proof;
				std::optional<KernelRupCertificate>              rup_proof;
				std::vector<KernelIrVarBinding>                  ir_bindings;
			};

			static bool AttachSmtProof(ProofWitness& pw, SmtFallbackOutcome& smt_out)
			{
				if (smt_out.proof)
				{
					pw.kind            = ProofWitnessKind::FarkasTree;
					pw.farkas          = std::move(*smt_out.proof);
					pw.has_ir_bindings = true;
					pw.ir_bindings     = std::move(smt_out.ir_bindings);
					return true;
				}
				if (smt_out.rup_proof)
				{
					pw.kind            = ProofWitnessKind::RupProof;
					pw.rup             = std::move(*smt_out.rup_proof);
					pw.has_ir_bindings = true;
					pw.ir_bindings     = std::move(smt_out.ir_bindings);
					return true;
				}
				return false;
			}

			SmtFallbackOutcome RunSmtFallback(
				VerificationObligationKind kind,
				const Facts&               facts,
				const std::function<SmtExprId(
					SmtQuery&,
					const std::function<SmtExprId(TermId)>&,
					const std::function<SmtExprId(TermId)>&
				)>&                        build_goal,
				const std::function<void(
					SmtQuery&,
					const std::function<SmtExprId(TermId)>&,
					const std::function<SmtExprId(TermId)>&,
					bool
				)>&                        add_extra_premises = {}
			);
			SmtFallbackOutcome TrySmtConditionFallback(
				VerificationObligationKind kind,
				TermId                     condition,
				const Facts&               facts
			);
			SmtFallbackOutcome TrySmtArithmeticFallback(
				VerificationOperation   operation,
				TermId                  left_term,
				TermId                  right_term,
				const VerificationType& type,
				const Facts&            facts
			);
			SmtFallbackOutcome TrySmtBoundsFallback(
				TermId                  sequence,
				TermId                  index,
				const VerificationType& sequence_type,
				const Facts&            facts
			);
			SmtFallbackOutcome TrySmtSubSliceFallback(
				TermId                  sequence,
				TermId                  start,
				TermId                  end,
				const VerificationType& sequence_type,
				const Facts&            facts
			);

			const std::vector<RegionId>& MayAliasRegions(
				const VerificationFunction& function,
				RegionId                    region
			) const
			{
				static const std::vector<RegionId> kEmpty;
				if (!InRange(region, function.regions.size()))
					return kEmpty;
				auto it = m_may_alias_cache.find(function.id.value);
				if (it == m_may_alias_cache.end())
				{
					const std::size_t n = function.regions.size();
					std::vector<std::vector<std::uint32_t>> adj(n);
					auto add_edge = [&](std::uint32_t a, std::uint32_t b)
					{
						if (a >= n || b >= n || a == b)
							return;
						adj[a].push_back(b);
						adj[b].push_back(a);
					};
					// Parameter regions may alias unless at least one carries `noalias` or `out`.
					std::vector<std::uint32_t> param_regs;
					for (std::uint32_t ri = 0; ri < n; ++ri)
					{
						const VerificationRegion& reg = function.regions[ri];
						if (reg.kind == VerificationRegionKind::Parameter)
							param_regs.push_back(ri);
					}
					auto param_disjoint = [&](std::uint32_t ri) -> bool
					{
						const VerificationRegion& reg = function.regions[ri];
						if (!InRange(reg.root, function.symbols.size()))
							return false;
						const VerificationSymbol& sym = function.symbols[reg.root.value];
						return sym.noalias || sym.out;
					};
					for (std::size_t i = 0; i < param_regs.size(); ++i)
						for (std::size_t j = i + 1; j < param_regs.size(); ++j)
							if (!param_disjoint(param_regs[i]) && !param_disjoint(param_regs[j]))
								add_edge(param_regs[i], param_regs[j]);
					// Explicit slice/pointer derivation edges (`s = arr[..]`, `s = p`).
					for (const auto& [a, b]: function.region_alias_edges)
						if (InRange(a, n) && InRange(b, n))
							add_edge(a.value, b.value);
					// Unknown-origin local slices/pointers may alias any non-global region
					// (including local arrays whose address/view escaped through a helper or aggregate).
					for (RegionId ur: function.unknown_alias_regions)
					{
						if (!InRange(ur, n))
							continue;
						for (std::uint32_t ri = 0; ri < n; ++ri)
						{
							if (ri != ur.value
							    && function.regions[ri].kind != VerificationRegionKind::Global)
								add_edge(ur.value, ri);
						}
					}
					std::vector<std::vector<RegionId>> table(n);
					for (std::uint32_t start = 0; start < n; ++start)
					{
						std::vector<std::uint8_t>  vis(n, 0);
						std::vector<std::uint32_t> q;
						vis[start] = 1;
						q.push_back(start);
						for (std::size_t head = 0; head < q.size(); ++head)
						{
							const std::uint32_t cur = q[head];
							// Never invalidate immutable global const tables on safe writes.
							if (cur == start
							    || function.regions[cur].kind != VerificationRegionKind::Global)
								table[start].push_back(RegionId::FromIndex(cur));
							for (std::uint32_t nxt: adj[cur])
								if (!vis[nxt])
								{
									vis[nxt] = 1;
									q.push_back(nxt);
								}
						}
					}
					it = m_may_alias_cache.emplace(function.id.value, std::move(table)).first;
				}
				return it->second[region.value];
			}

			static void RequireQueryInvariant(bool condition)
			{
				assert(condition);
				if (!condition)
					std::abort();
			}

			bool TermReadsRegion(TermId term_id, RegionId region) const
			{
				if (!m_terms.ReadsMemory(term_id))
					return false;
				if (!region)
					return true;
				auto elem_seq_touches_region = [&](TermId seq_id) -> bool
				{
					const Term* seq = m_terms.Get(seq_id);
					if (!seq)
						return true;
					// Immutable string / byte-string / lookup-table literals cannot be written.
					if (seq->operation == TermOperation::Sequence)
					{
						if (seq->left == InvalidTerm)
							return false;
						seq = m_terms.Get(seq->left);
					}
					if (seq && seq->operation == TermOperation::Place
					    && InRange(seq->function, m_module.functions.size()))
					{
						const VerificationFunction& fn = m_module.functions[seq->function.value];
						if (InRange(seq->place, fn.places.size()))
						{
							const RegionId seq_region = fn.places[seq->place.value].region;
							if (seq_region)
								return seq_region == region;
						}
					}
					// Sequence base could not be resolved to a specific region: fail closed.
					return true;
				};
				std::array<TermId, 128> stack{};
				std::size_t             sp = 0;
				stack[sp++]                = term_id;
				while (sp != 0)
				{
					const TermId cur_id = stack[--sp];
					const Term*  t      = m_terms.Get(cur_id);
					if (!t)
						continue;
					if (t->operation == TermOperation::Element)
					{
						if (elem_seq_touches_region(t->left))
							return true;
						if (t->left != InvalidTerm && m_terms.ReadsMemory(t->left))
						{
							if (sp >= stack.size())
								return true;
							stack[sp++] = t->left;
						}
						if (t->right != InvalidTerm && m_terms.ReadsMemory(t->right))
						{
							if (sp >= stack.size())
								return true;
							stack[sp++] = t->right;
						}
						continue;
					}
					if (t->operation == TermOperation::SpecCall)
					{
						SmallVector<TermId, 8> args;
						if (!m_terms.UnpackSpecCall(cur_id, args))
							return true;
						for (TermId arg: args)
						{
							std::array<TermId, 64> astack{};
							std::size_t            asp = 0;
							astack[asp++]              = arg;
							while (asp != 0)
							{
								const Term* at = m_terms.Get(astack[--asp]);
								if (!at)
									continue;
								if (at->operation == TermOperation::Place
								    && InRange(at->function, m_module.functions.size()))
								{
									const VerificationFunction& fn =
										m_module.functions[at->function.value];
									if (InRange(at->place, fn.places.size()))
									{
										const RegionId pl_region =
											fn.places[at->place.value].region;
										if (pl_region == region)
											return true;
										if (!pl_region)
										{
											const VerificationType* ty = Type(at->type);
											if (ty
											    && (ty->kind == VerificationTypeKind::Slice
											        || ty->kind == VerificationTypeKind::Array
											        || ty->kind == VerificationTypeKind::Pointer))
												return true;
										}
									}
								}
								else if (at->operation == TermOperation::Element)
								{
									if (elem_seq_touches_region(at->left))
										return true;
								}
								else if (at->operation == TermOperation::Sequence)
								{
									if (at->left != InvalidTerm
									    && elem_seq_touches_region(at->left))
										return true;
								}
								else if (at->operation == TermOperation::Opaque)
								{
									const VerificationType* ty = Type(at->type);
									if (ty
									    && (ty->kind == VerificationTypeKind::Slice
									        || ty->kind == VerificationTypeKind::Array
									        || ty->kind == VerificationTypeKind::Pointer))
										return true;
								}
								if (at->left != InvalidTerm)
								{
									if (asp >= astack.size())
										return true;
									astack[asp++] = at->left;
								}
								if (at->right != InvalidTerm)
								{
									if (asp >= astack.size())
										return true;
									astack[asp++] = at->right;
								}
							}
						}
						continue;
					}
					if (t->left != InvalidTerm && m_terms.ReadsMemory(t->left))
					{
						if (sp >= stack.size())
							return true;
						stack[sp++] = t->left;
					}
					if (t->right != InvalidTerm && m_terms.ReadsMemory(t->right))
					{
						if (sp >= stack.size())
							return true;
						stack[sp++] = t->right;
					}
				}
				return false;
			}

			void InvalidateMemoryFactsForRegion(RegionId region, Facts& facts) const
			{
				if (!m_terms.HasAnyMemoryRead())
					return;
				auto depends = [&](TermId term)
				{ return TermReadsRegion(term, region); };
				facts.intervals.EraseIf([&](TermId term, const Interval&) { return depends(term); });
				facts.float_ranges.EraseIf(
					[&](TermId term, const FloatRange&) { return depends(term); }
				);
				facts.congruences.EraseIf(
					[&](TermId term, const Congruence&) { return depends(term); }
				);
				facts.value_sources.EraseIf(
					[&](TermId term, TermId src) { return depends(term) || depends(src); }
				);
				facts.aliases.EraseIf(
					[&](TermId term, TermId root) { return depends(term) || depends(root); }
				);
				facts.less_than_length.EraseIf(
					[&](TermId term, TermId seq) { return depends(term) || depends(seq); }
				);
				facts.at_most_length.EraseIf(
					[&](TermId term, TermId seq) { return depends(term) || depends(seq); }
				);
				facts.minimum_lengths.EraseIf(
					[&](TermId term, std::uint64_t) { return depends(term); }
				);
				facts.less_equal.EraseIf(
					[&](const auto& rel) { return depends(rel.first) || depends(rel.second); }
				);
				facts.less_than.EraseIf(
					[&](const auto& rel) { return depends(rel.first) || depends(rel.second); }
				);
				facts.nonzero.EraseIf(depends);
				facts.not_equal_const.EraseIf([&](const auto& ne) { return depends(ne.first); });
				facts.not_equal.EraseIf(
					[&](const auto& ne) { return depends(ne.first) || depends(ne.second); }
				);
				facts.disjunctions.EraseIf(
					[&](const auto& dj) { return depends(dj.first) || depends(dj.second); }
				);
				facts.element_facts.EraseIf(
					[&](const Facts::ElementFact& ef)
					{ return depends(ef.value) || depends(ef.index); }
				);
				facts.forall_facts.EraseIf(
					[&](const Facts::ForallFact& ff)
					{ return depends(ff.lo) || depends(ff.hi); }
				);
				facts.length_intervals.EraseIf(
					[&](TermId term, const Interval&) { return depends(term); }
				);
				facts.length_sources.EraseIf(
					[&](TermId term, TermId src) { return depends(term) || depends(src); }
				);
			}

			void InvalidateSingleRegion(RegionId region, Facts& facts) const
			{
				if (!region)
					return;
				facts.region_intervals.Erase(region.value);
				facts.element_facts.EraseIf(
					[&](const Facts::ElementFact& ef) { return ef.region == region; }
				);
				facts.forall_facts.EraseIf(
					[&](const Facts::ForallFact& ff)
					{
						bool reads_region = false;
						(void)ForallBodyReadsRegionOnlyAtVar(
							ff.body,
							ff.owner,
							ff.var_place,
							region,
							InvalidTerm,
							facts,
							reads_region
						);
						return reads_region;
					}
				);
				InvalidateMemoryFactsForRegion(region, facts);
			}

			void InvalidateRegionAndAliases(
				const VerificationFunction& function,
				RegionId                    region,
				Facts&                      facts
			) const
			{
				if (!region)
					return;
				if (InRange(region, function.regions.size())
				    && function.regions[region.value].kind == VerificationRegionKind::Unknown)
				{
					for (TermId r: facts.region_intervals.Keys())
						facts.region_intervals.Erase(r);
					facts.element_facts.clear();
					facts.forall_facts.clear();
					facts.disjunctions.clear();
					InvalidateAddressTakenPlaces(function, facts);
					return;
				}
				const auto& aliases = MayAliasRegions(function, region);
				if (aliases.empty())
				{
					InvalidateSingleRegion(region, facts);
					return;
				}
				for (RegionId alias_reg: aliases)
					InvalidateSingleRegion(alias_reg, facts);
				if (!function.unknown_alias_regions.empty()
				    && InRange(region, function.regions.size())
				    && function.regions[region.value].kind != VerificationRegionKind::Global)
					InvalidateAddressTakenPlaces(function, facts);
			}

			void InvalidateAddressTakenPlaces(
				const VerificationFunction& function,
				Facts&                      facts
			) const
			{
				for (PlaceId escaped: function.address_taken_places)
				{
					if (!escaped)
						continue;
					const TermId target = m_terms.Place(function.id, escaped);
					ReparentAliases(facts, target);
					ForgetPlace(facts, m_terms.BeginDependencyQuery(function.id, escaped));
				}
				InvalidateMemoryFactsForRegion(RegionId::Invalid(), facts);
			}

			void Obligation(
				VerificationObligationKind                       kind,
				OriginId                                         origin,
				bool                                             proved,
				std::string                                      message,
				std::string                                      detail         = {},
				std::vector<std::pair<std::string, std::string>> counterexample = {},
				ProofWitness                                     witness        = {}
			);

			const VerificationModule&    m_module;
			FactStorage                  m_fact_storage;
			mutable TermArena            m_terms;
			ProofOptions                 m_options;
			ProofCache*                  m_proof_cache = nullptr;
			std::unique_ptr<SmtBackend>  m_smt_backend;
			VerificationProofResult      m_result;
			FunctionId                   m_current_fn;
			BlockId                      m_current_block;
			InstructionId                m_current_inst;
			std::vector<FunctionSummary> m_function_summaries;
			std::vector<std::uint8_t>    m_function_summary_states;
			mutable std::unordered_map<std::uint32_t, std::vector<std::vector<RegionId>>>
			                             m_may_alias_cache;
			mutable std::unordered_map<SpecEvalKey, std::optional<Int128>, SpecEvalKeyHash>
			                             m_spec_eval_cache;
			VerificationTypeId           m_bool_type;
			mutable QueryFrame                        m_root_frame;
			mutable std::deque<QueryFrame>            m_nested_frames;
			mutable QueryFrame*                       m_frame                  = &m_root_frame;
			mutable std::uint32_t                     m_next_query_gen         = 0;
			mutable std::uint32_t                     m_next_affine_gen        = 0;
			mutable std::uint32_t                     m_cong_generation        = 0;
			mutable std::vector<std::uint32_t>        m_query_affine_gen;
			mutable std::vector<std::uint32_t>        m_query_affine_slot;
			mutable std::deque<ProofAffineCacheEntry> m_query_affine_pool;
			mutable std::uint32_t                     m_active_query_depth     = 0;
			mutable std::uint32_t                     m_query_cycle_hits       = 0;
			mutable bool                              m_discharging_disjunctions = false;
			mutable bool                              m_checking_contradiction   = false;
			mutable bool                              m_building_summary         = false;
			mutable int                               m_unfold_depth             = 0;
			mutable int                               m_forall_depth             = 0;
		};

		const VerificationType* IRProver::Type(VerificationTypeId id) const
		{
			return InRange(id, m_module.types.size()) ? &m_module.types[id.value] : nullptr;
		}

		SourceSpan IRProver::Span(OriginId origin) const
		{
			return InRange(origin, m_module.origins.size()) ? m_module.origins[origin.value].span
			                                                : SourceSpan{};
		}

		void IRProver::InvalidateQueryCaches() const
		{
			RequireQueryInvariant(m_active_query_depth == 0);
			RequireQueryInvariant(m_nested_frames.empty());
			m_frame                         = &m_root_frame;
			m_root_frame.cached_query_valid = false;
			m_root_frame.cached_affine_valid = false;
			m_root_frame.affine_used_quick_iv = false;
			m_root_frame.edge_index_gen     = 0;
			m_root_frame.rel_diff_gen       = 0;
			m_root_frame.lt_gaps_gen        = 0;
			m_root_frame.relations.clear();
			m_root_frame.rel_buckets.clear();
			m_query_affine_pool.clear();
		}

		ProofQueryCache IRProver::BeginProofQuery(const Facts& facts) const
		{
			const FactsQueryStamp stamp = facts.QueryStamp();

			auto allocate_query_gen = [&]() -> std::uint32_t
			{
				m_next_query_gen = (m_next_query_gen + 1u) & 0x7fffffffu;
				if (m_next_query_gen == 0)
				{
					auto reset_frame_gens = [](QueryFrame& frame)
					{
						for (ProofIntervalCacheEntry& entry: frame.intervals)
							entry.generation = 0;
						for (ProofCongruenceCacheEntry& entry: frame.congruences)
							if ((entry.generation & 0x80000000u) == 0)
								entry.generation = 0;
					};
					reset_frame_gens(m_root_frame);
					for (QueryFrame& frame: m_nested_frames)
						reset_frame_gens(frame);
					m_next_query_gen = 1;
				}
				return m_next_query_gen;
			};

			auto allocate_affine_gen = [&]() -> std::uint32_t
			{
				m_next_affine_gen = (m_next_affine_gen + 1u) & 0x7fffffffu;
				if (m_next_affine_gen == 0)
				{
					std::fill(m_query_affine_gen.begin(), m_query_affine_gen.end(), 0);
					m_next_affine_gen = 1;
				}
				return m_next_affine_gen;
			};

			const bool query_match =
				m_frame->cached_query_valid && m_frame->cached_query_stamp == stamp
				&& m_frame->cached_unfold_depth == m_unfold_depth
				&& m_frame->cached_checking_contra == m_checking_contradiction;

			// When nested (`m_active_query_depth > 0`), always compare ALL 8 affine fields
			// so a nested query with different intervals never shares an affine generation
			// with the outer frame (preventing P1-1 false→true quick_interval pollution).
			const bool strict_affine_fields =
				m_frame->cached_affine_iv == stamp.intervals
				&& m_frame->cached_affine_vs == stamp.value_sources
				&& m_frame->cached_affine_len_iv == stamp.length_intervals
				&& m_frame->cached_affine_len_src == stamp.length_sources
				&& m_frame->cached_affine_min_len == stamp.minimum_lengths;
			const bool affine_match =
				m_frame->cached_affine_valid && m_frame->cached_affine_aliases == stamp.aliases
				&& m_frame->cached_affine_le == stamp.less_equal
				&& m_frame->cached_affine_lt == stamp.less_than
				&& ((m_active_query_depth == 0 && !m_frame->affine_used_quick_iv)
				    || strict_affine_fields);

			QueryFrame* prev_frame = nullptr;
			if (m_active_query_depth > 0 && (!query_match || !affine_match))
			{
				// Push an isolated nested frame onto the pointer-stable deque so the outer
				// query's relations, iterators, intervals, congruences, and edge indices
				// remain completely untouched.
				prev_frame = m_frame;
				m_nested_frames.emplace_back();
				m_frame = &m_nested_frames.back();

				m_frame->affine_generation      = allocate_affine_gen();
				m_frame->cached_affine_valid    = true;
				m_frame->affine_used_quick_iv   = false;
				m_frame->cached_affine_aliases  = stamp.aliases;
				m_frame->cached_affine_le       = stamp.less_equal;
				m_frame->cached_affine_lt       = stamp.less_than;
				m_frame->cached_affine_iv       = stamp.intervals;
				m_frame->cached_affine_vs       = stamp.value_sources;
				m_frame->cached_affine_len_iv   = stamp.length_intervals;
				m_frame->cached_affine_len_src  = stamp.length_sources;
				m_frame->cached_affine_min_len  = stamp.minimum_lengths;

				m_frame->query_generation       = allocate_query_gen();
				m_frame->cached_query_valid     = true;
				m_frame->cached_query_stamp     = stamp;
				m_frame->cached_unfold_depth    = m_unfold_depth;
				m_frame->cached_checking_contra = m_checking_contradiction;
			}
			else
			{
				if (!affine_match)
				{
					m_frame->affine_generation = allocate_affine_gen();
					if (m_active_query_depth == 0)
						m_query_affine_pool.clear();
					m_frame->affine_used_quick_iv  = false;
					m_frame->edge_index_gen        = 0;
					m_frame->rel_diff_gen          = 0;
					m_frame->cached_affine_valid   = true;
					m_frame->cached_affine_aliases = stamp.aliases;
					m_frame->cached_affine_le      = stamp.less_equal;
					m_frame->cached_affine_lt      = stamp.less_than;
					m_frame->cached_affine_iv      = stamp.intervals;
					m_frame->cached_affine_vs      = stamp.value_sources;
					m_frame->cached_affine_len_iv  = stamp.length_intervals;
					m_frame->cached_affine_len_src = stamp.length_sources;
					m_frame->cached_affine_min_len = stamp.minimum_lengths;
				}
				else if (m_active_query_depth == 0)
				{
					// Refresh interval/length stamps on a depth-0 reuse with
					// `!affine_used_quick_iv`, so nested queries on the exact same
					// `facts` satisfy `strict_affine_fields` without pushing a frame.
					m_frame->cached_affine_iv      = stamp.intervals;
					m_frame->cached_affine_vs      = stamp.value_sources;
					m_frame->cached_affine_len_iv  = stamp.length_intervals;
					m_frame->cached_affine_len_src = stamp.length_sources;
					m_frame->cached_affine_min_len = stamp.minimum_lengths;
				}
				if (!query_match)
				{
					m_frame->query_generation = allocate_query_gen();
					m_frame->relations.clear();
					m_frame->rel_buckets.clear();
					m_frame->lt_gaps_gen            = 0;
					m_frame->cached_query_valid     = true;
					m_frame->cached_query_stamp     = stamp;
					m_frame->cached_unfold_depth    = m_unfold_depth;
					m_frame->cached_checking_contra = m_checking_contradiction;
				}
			}

			if (m_frame->intervals.size() < m_terms.Size())
				m_frame->intervals.resize(m_terms.Size());
			if (m_active_query_depth == 0)
				m_query_cycle_hits = 0;
			++m_active_query_depth;
			return ProofQueryCache{
				m_frame->query_generation,
				m_frame->affine_generation,
				&m_active_query_depth,
				&m_query_cycle_hits,
				&m_frame,
				prev_frame,
				&m_nested_frames,
			};
		}

		OriginId IRProver::ValueOrigin(
			const VerificationFunction& function,
			ValueId                     value
		) const
		{
			return InRange(value, function.values.size()) ? function.values[value.value].origin
			                                               : OriginId::Invalid();
		}

		bool IRProver::OriginIs(OriginId origin, OriginKind kind) const
		{
			return InRange(origin, m_module.origins.size())
			    && m_module.origins[origin.value].kind == kind;
		}

		TermId IRProver::OperandTerm(
			const VerificationFunction&    function,
			const VerificationInstruction& instruction,
			std::uint32_t                  index
		)
		{
			return index < instruction.operand_count
			         ? m_terms.ForValue(
					   function.id,
					   function.operands[instruction.first_operand + index]
				   )
			         : InvalidTerm;
		}

		TermId IRProver::CanonicalAlias(TermId term, const Facts& facts) const
		{
			if (const TermId* root = facts.aliases.Get(term))
				if (*root != InvalidTerm)
					return *root;
			return term;
		}

		void IRProver::MaterializeAlias(Facts& facts, TermId alias) const
		{
			const TermId* root_ptr = facts.aliases.Get(alias);
			if (!root_ptr || *root_ptr == InvalidTerm || *root_ptr == alias)
				return;
			const TermId root = *root_ptr;
			facts.aliases.Erase(alias);
			if (const Interval* iv = facts.intervals.Get(root); iv && iv->known)
			{
				const Interval* existing = facts.intervals.Get(alias);
				facts.intervals.Set(
					alias,
					existing && existing->known ? IntersectIntervals(*existing, *iv) : *iv
				);
			}
			if (const FloatRange* fr = facts.float_ranges.Get(root); fr && fr->Known())
			{
				const FloatRange* existing = facts.float_ranges.Get(alias);
				facts.float_ranges.Set(
					alias,
					existing && existing->Known() ? IntersectFloatRanges(*existing, *fr) : *fr
				);
			}
			if (const Congruence* cg = facts.congruences.Get(root); cg && cg->known)
				facts.congruences.Set(alias, *cg);
			if (const TermId* src = facts.value_sources.Get(root))
				facts.value_sources.Set(alias, *src);
			if (const TermId* seq = facts.less_than_length.Get(root))
				facts.less_than_length.Set(alias, *seq);
			if (const TermId* seq = facts.at_most_length.Get(root))
				facts.at_most_length.Set(alias, *seq);
			if (const std::uint64_t* min_len = facts.minimum_lengths.Get(root))
				facts.minimum_lengths.Set(alias, *min_len);
			if (const Interval* len_iv = facts.length_intervals.Get(root); len_iv && len_iv->known)
				facts.length_intervals.Set(alias, *len_iv);
			if (const TermId* len_src = facts.length_sources.Get(root))
				facts.length_sources.Set(alias, *len_src);
			if (std::binary_search(facts.nonzero.begin(), facts.nonzero.end(), root))
				InsertSortedUnique(facts.nonzero, alias);
			SmallVector<std::pair<TermId, Int128>, 8> extra_neq;
			for (const auto& entry: facts.not_equal_const)
				if (entry.first == root)
					extra_neq.emplace_back(alias, entry.second);
			for (const auto& entry: extra_neq)
				InsertSortedUnique(facts.not_equal_const, entry);
			// Substitute `root -> alias` inside pure arithmetic/length sub-terms so
			// compound inequalities like `n + 1 <= dst.len - wp` survive when `base = wp`
			// is materialized right before `wp` is overwritten (`wp = base + n + 1`).
			auto substitute_root = [&](const auto& self, TermId tid, int depth) -> TermId
			{
				if (tid == root)
					return alias;
				if (depth >= 4)
					return tid;
				const Term* node = m_terms.Get(tid);
				if (!node)
					return tid;
				switch (node->operation)
				{
					case TermOperation::Add:
					case TermOperation::Subtract:
					case TermOperation::Multiply:
					case TermOperation::Divide:
					case TermOperation::Remainder:
					case TermOperation::Convert:
					case TermOperation::Negate:
					case TermOperation::Length:
						{
							const Term   copy  = *node;
							const TermId nl    = copy.left != InvalidTerm
							                       ? self(self, copy.left, depth + 1)
							                       : InvalidTerm;
							const TermId nr    = copy.right != InvalidTerm
							                       ? self(self, copy.right, depth + 1)
							                       : InvalidTerm;
							if (nl == copy.left && nr == copy.right)
								return tid;
							Term rebuilt  = copy;
							rebuilt.left  = nl;
							rebuilt.right = nr;
							return m_terms.Intern(rebuilt);
						}
					default: return tid;
				}
			};
			SmallVector<std::pair<TermId, TermId>, 16> extra_le;
			std::size_t                                compound_le = 0;
			for (const auto& rel: facts.less_equal)
			{
				if (rel.first == root && rel.second != root && rel.second != alias)
					extra_le.emplace_back(alias, rel.second);
				else if (rel.second == root && rel.first != root && rel.first != alias)
					extra_le.emplace_back(rel.first, alias);
				else if (compound_le < 32)
				{
					const TermId nf = substitute_root(substitute_root, rel.first, 0);
					const TermId ns = substitute_root(substitute_root, rel.second, 0);
					if ((nf != rel.first || ns != rel.second) && nf != ns)
					{
						extra_le.emplace_back(nf, ns);
						++compound_le;
					}
				}
			}
			for (const auto& rel: extra_le)
				InsertSortedUnique(facts.less_equal, rel);
			SmallVector<std::pair<TermId, TermId>, 16> extra_lt;
			std::size_t                                compound_lt = 0;
			for (const auto& rel: facts.less_than)
			{
				if (rel.first == root && rel.second != root && rel.second != alias)
					extra_lt.emplace_back(alias, rel.second);
				else if (rel.second == root && rel.first != root && rel.first != alias)
					extra_lt.emplace_back(rel.first, alias);
				else if (compound_lt < 32)
				{
					const TermId nf = substitute_root(substitute_root, rel.first, 0);
					const TermId ns = substitute_root(substitute_root, rel.second, 0);
					if ((nf != rel.first || ns != rel.second) && nf != ns)
					{
						extra_lt.emplace_back(nf, ns);
						++compound_lt;
					}
				}
			}
			for (const auto& rel: extra_lt)
				InsertSortedUnique(facts.less_than, rel);
		}

		void IRProver::ReparentAliases(Facts& facts, TermId target) const
		{
			SmallVector<TermId, 16> children;
			for (TermId alias: facts.aliases.Keys())
				if (const TermId* root = facts.aliases.Get(alias);
				    root && *root == target && alias != target)
					children.push_back(alias);
			if (children.empty())
				return;
			const TermId rep = children[0];
			MaterializeAlias(facts, rep);
			for (std::size_t index = 1; index < children.size(); ++index)
				facts.aliases.Set(children[index], rep);
		}

		Interval IRProver::EvaluateLength(TermId sequence, const Facts& facts) const
		{
			sequence = CanonicalAlias(sequence, facts);
			Interval result = Interval::Unknown();
			if (const Interval* length = facts.length_intervals.Get(sequence))
				result = *length;
			if (const TermId* source = facts.length_sources.Get(sequence))
			{
				const TermId canonical_source = CanonicalAlias(*source, facts);
				if (const Interval* value = facts.intervals.Get(canonical_source))
					result = IntersectIntervals(result, *value);
				else if (const Term* src_node = m_terms.Get(canonical_source))
				{
					if (src_node->operation == TermOperation::Constant)
						result = IntersectIntervals(
							result,
							Interval::Exact(ConstantTermValue(*src_node))
						);
					else if (src_node->operation == TermOperation::Place
					         || src_node->operation == TermOperation::Opaque)
						if (const VerificationType* t = Type(canonical_source))
							result = IntersectIntervals(result, DeclaredInterval(*t));
				}
			}
			if (const std::uint64_t* minimum = facts.minimum_lengths.Get(sequence))
				result = IntersectIntervals(
					result,
					Interval{
						true,
						static_cast<Int128>(*minimum),
						static_cast<Int128>(std::numeric_limits<std::uint64_t>::max()),
					}
				);
			const Term* term = m_terms.Get(sequence);
			if (!term)
				return result;
			if (term->operation == TermOperation::Sequence)
				return IntersectIntervals(result, Interval::Exact(static_cast<Int128>(term->value)));
			const VerificationType* type = Type(sequence);
			if (type && type->kind == VerificationTypeKind::Array)
				return IntersectIntervals(
					result,
					Interval::Exact(static_cast<Int128>(type->array_length))
				);
			return result;
		}

		Congruence IRProver::EvaluateCongruence(TermId term_id, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return EvaluateCongruence(term_id, facts, &cache);
		}

		Congruence IRProver::EvaluateCongruence(
			TermId           term_id,
			const Facts&     facts,
			ProofQueryCache* cache
		) const
		{
			std::uint32_t cong_gen = 0;
			if (cache != nullptr)
			{
				RequireQueryInvariant(m_frame->query_generation == cache->generation);
				cong_gen = cache->generation;
			}
			else
			{
				m_cong_generation = (m_cong_generation + 1u) & 0x7fffffffu;
				if (m_cong_generation == 0)
				{
					auto reset_standalone = [](QueryFrame& frame)
					{
						for (ProofCongruenceCacheEntry& e: frame.congruences)
							if ((e.generation & 0x80000000u) != 0)
								e.generation = 0;
					};
					reset_standalone(m_root_frame);
					for (QueryFrame& frame: m_nested_frames)
						reset_standalone(frame);
					m_cong_generation = 1;
				}
				// Use high bit so standalone congruence generations never collide with
				// `ProofQueryCache::generation` (masked to lower 31 bits).
				cong_gen = m_cong_generation | 0x80000000u;
			}
			return EvaluateCongruenceImpl(term_id, facts, cache, cong_gen);
		}

		Congruence IRProver::EvaluateCongruenceImpl(
			TermId           term_id,
			const Facts&     facts,
			ProofQueryCache* cache,
			std::uint32_t    cong_gen
		) const
		{
			term_id = CanonicalAlias(term_id, facts);
			const Term* term = m_terms.Get(term_id);
			if (!term)
				return Congruence::Unknown();
			if (term_id >= m_frame->congruences.size())
				m_frame->congruences.resize(m_terms.Size());
			{
				ProofCongruenceCacheEntry& entry = m_frame->congruences[term_id];
				if (entry.generation == cong_gen)
				{
					if (entry.state == 2)
						return entry.value;
					if (entry.state == 1)
					{
						++m_query_cycle_hits;
						return Congruence::Unknown();
					}
				}
				entry.generation = cong_gen;
				entry.state      = 1;
			}
			const Congruence computed = [&]() -> Congruence
			{
			if (const Congruence* known = facts.congruences.Get(term_id))
				if (known->known)
					return *known;
			if (const Interval* interval = facts.intervals.Get(term_id))
				if (interval->known && interval->lower == interval->upper
				    && FitsNonnegativeU64(interval->lower))
					return Congruence::Exact(static_cast<std::uint64_t>(interval->lower));
			if (const TermId* source = facts.value_sources.Get(term_id))
				if (*source != term_id)
					return EvaluateCongruenceImpl(*source, facts, cache, cong_gen);
			if (term->operation == TermOperation::Constant)
				return term->is_negative ? Congruence::Unknown() : Congruence::Exact(term->value);
			if (term->operation == TermOperation::Convert)
			{
				const VerificationType* dst_ty = Type(term_id);
				const VerificationType* src_ty = Type(term->left);
				if (!dst_ty || !src_ty)
					return Congruence::Unknown();
				if (dst_ty->kind == VerificationTypeKind::Bool)
					return src_ty->kind == VerificationTypeKind::Bool
					         ? EvaluateCongruenceImpl(term->left, facts, cache, cong_gen)
					         : Congruence::Unknown();
				if (dst_ty->kind != VerificationTypeKind::Integer
				    && dst_ty->kind != VerificationTypeKind::Enum)
					return Congruence::Unknown();
				const Congruence src_cg =
					EvaluateCongruenceImpl(term->left, facts, cache, cong_gen);
				if (!src_cg.known)
					return Congruence::Unknown();
				if (term->is_wrapping)
				{
					if (dst_ty->is_signed || dst_ty->bit_width == 0 || dst_ty->bit_width > 64)
						return Congruence::Unknown();
					const std::uint64_t mask =
						dst_ty->bit_width == 64
							? ~std::uint64_t{0}
							: ((std::uint64_t{1} << dst_ty->bit_width) - 1u);
					if (src_cg.modulus == 0)
						return Congruence::Exact(src_cg.residue & mask);
					// Only a power-of-two modulus dividing `2^bit_width` survives
					// modulo-`2^bit_width` truncation!
					const bool is_pow2 =
						src_cg.modulus > 1 && (src_cg.modulus & (src_cg.modulus - 1u)) == 0;
					const bool divides_width =
						is_pow2
						&& (dst_ty->bit_width == 64
						    || src_cg.modulus <= (std::uint64_t{1} << dst_ty->bit_width));
					if (divides_width)
						return Congruence{true, src_cg.modulus, src_cg.residue % src_cg.modulus};
					return Congruence::Unknown();
				}
				return src_cg;
			}
			if (term->operation == TermOperation::Conditional)
			{
				const Term* choice = m_terms.Get(term->right);
				if (!choice || choice->operation != TermOperation::Choice)
					return Congruence::Unknown();
				// Do not recursively evaluate the guard here. Interval evaluation
				// already selects a decidable arm with its generation-stamped cache;
				// re-entering it from a relation's congruence query can form a cycle.
				const Congruence left_c =
					EvaluateCongruenceImpl(choice->left, facts, cache, cong_gen);
				if (!left_c.known)
					return Congruence::Unknown();
				return JoinCongruences(
					left_c,
					EvaluateCongruenceImpl(choice->right, facts, cache, cong_gen)
				);
			}
			if (term->is_wrapping)
				return Congruence::Unknown();
			if (term->operation != TermOperation::Add && term->operation != TermOperation::Subtract
			    && term->operation != TermOperation::Multiply
			    && term->operation != TermOperation::Remainder)
				return Congruence::Unknown();

			auto add_modulo = [](std::uint64_t left, std::uint64_t right, std::uint64_t modulus)
			{
				left %= modulus;
				right %= modulus;
				return left >= modulus - right ? left - (modulus - right) : left + right;
			};
			auto multiply_modulo = [&](std::uint64_t left, std::uint64_t right, std::uint64_t modulus)
			{
				std::uint64_t result = 0;
				left %= modulus;
				while (right != 0)
				{
					if ((right & 1u) != 0)
						result = add_modulo(result, left, modulus);
					right >>= 1;
					if (right != 0)
						left = add_modulo(left, left, modulus);
				}
				return result;
			};
			auto combine = [&](Congruence left, Congruence right, bool subtract)
			{
				if (!left.known || !right.known)
					return Congruence::Unknown();
				if (left.modulus == 0 && right.modulus == 0)
				{
					if (subtract)
						return left.residue >= right.residue
						         ? Congruence::Exact(left.residue - right.residue)
						         : Congruence::Unknown();
					if (left.residue > std::numeric_limits<std::uint64_t>::max() - right.residue)
						return Congruence::Unknown();
					return Congruence::Exact(left.residue + right.residue);
				}
				const std::uint64_t modulus = left.modulus == 0
				                               ? right.modulus
				                               : right.modulus == 0
				                                   ? left.modulus
				                                   : std::gcd(left.modulus, right.modulus);
				if (modulus <= 1)
					return Congruence::Unknown();
				const std::uint64_t right_residue = right.residue % modulus;
				const std::uint64_t residue = subtract
				                                ? add_modulo(
						  left.residue,
						  right_residue == 0 ? 0 : modulus - right_residue,
						  modulus
					  )
				                                : add_modulo(left.residue, right.residue, modulus);
				return Congruence{true, modulus, residue};
			};

			switch (term->operation)
			{
				case TermOperation::Add:
				case TermOperation::Subtract:
					{
						const Congruence left =
							EvaluateCongruenceImpl(term->left, facts, cache, cong_gen);
						if (!left.known)
							return Congruence::Unknown();
						const Congruence right =
							EvaluateCongruenceImpl(term->right, facts, cache, cong_gen);
						return combine(left, right, term->operation == TermOperation::Subtract);
					}
				case TermOperation::Multiply:
					{
						const Congruence left =
							EvaluateCongruenceImpl(term->left, facts, cache, cong_gen);
						const Congruence right =
							EvaluateCongruenceImpl(term->right, facts, cache, cong_gen);
						const Congruence* variable = nullptr;
						const Congruence* factor   = nullptr;
						if (left.known && left.modulus == 0)
						{
							factor   = &left;
							variable = &right;
						}
						else if (right.known && right.modulus == 0)
						{
							factor   = &right;
							variable = &left;
						}
						if (!factor || !variable)
							return Congruence::Unknown();
						if (factor->residue == 0)
							return Congruence::Exact(0);
						if (!variable->known)
							return factor->residue > 1
							         ? Congruence{true, factor->residue, 0}
							         : Congruence::Unknown();
						if (variable->modulus == 0)
						{
							if (variable->residue
							    > std::numeric_limits<std::uint64_t>::max() / factor->residue)
								return Congruence::Unknown();
							return Congruence::Exact(variable->residue * factor->residue);
						}
						if (variable->modulus
						    <= std::numeric_limits<std::uint64_t>::max() / factor->residue)
						{
							const std::uint64_t m = variable->modulus * factor->residue;
							return Congruence{
								true,
								m,
								multiply_modulo(variable->residue, factor->residue, m),
							};
						}
						return Congruence{
							true,
							variable->modulus,
							multiply_modulo(
								variable->residue,
								factor->residue,
								variable->modulus
							),
						};
					}
				case TermOperation::Remainder:
					{
						const Congruence right =
							EvaluateCongruenceImpl(term->right, facts, cache, cong_gen);
						if (!right.known || right.modulus != 0 || right.residue == 0)
							return Congruence::Unknown();
						const Congruence left =
							EvaluateCongruenceImpl(term->left, facts, cache, cong_gen);
						if (left.known
						    && (left.modulus == 0 || left.modulus % right.residue == 0))
						{
							const std::uint64_t     rem = left.residue % right.residue;
							const VerificationType* lty = Type(term->left);
							if (!lty || !lty->is_signed || rem == 0)
								return Congruence::Exact(rem);
							// Signed `%` truncates toward zero (e.g. (-1) % 4 == -1 != 3),
							// so non-zero Euclidean residue is only exact when left >= 0.
							const Interval liv = cache != nullptr
							                       ? EvaluateTerm(term->left, facts, *cache)
							                       : EvaluateTerm(term->left, facts);
							if (liv.known && liv.lower >= 0)
								return Congruence::Exact(rem);
						}
						return Congruence::Unknown();
					}
				default: return Congruence::Unknown();
			}
			}();
			if (term_id < m_frame->congruences.size())
			{
				ProofCongruenceCacheEntry& entry = m_frame->congruences[term_id];
				entry.value      = computed;
				entry.generation = cong_gen;
				entry.state      = 2;
			}
			return computed;
		}

		KnownBits IRProver::EvaluateKnownBits(
			TermId           term_id,
			const Facts&     facts,
			ProofQueryCache* cache,
			unsigned         depth
		) const
		{
			if (depth > 32)
				return {};
			term_id = CanonicalAlias(term_id, facts);
			if (cache)
			{
				if (const auto it = cache->known_bits.find(term_id);
				    it != cache->known_bits.end())
					return it->second;
				if (!cache->known_bits_active.insert(term_id).second)
				{
					++m_query_cycle_hits;
					return {};
				}
			}
			auto finish = [&](KnownBits r) -> KnownBits
			{
				if (cache)
				{
					cache->known_bits_active.erase(term_id);
					cache->known_bits.emplace(term_id, r);
				}
				return r;
			};
			const Term* term = m_terms.Get(term_id);
			const VerificationType* type = Type(term_id);
			if (!term || !type || type->kind != VerificationTypeKind::Integer
			    || type->is_signed || type->bit_width == 0 || type->bit_width > 64)
				return finish({});
			const std::uint32_t width = type->bit_width;
			const std::uint64_t mask  = UnsignedMaximum(width);
			if (const TermId* source = facts.value_sources.Get(term_id))
				if (*source != term_id)
					return finish(EvaluateKnownBits(*source, facts, cache, depth + 1));
			auto leaf_bits = [&]()
			{
				Interval interval = DeclaredInterval(*type);
				if (const Interval* known = facts.intervals.Get(term_id))
					interval = IntersectIntervals(interval, *known);
				KnownBits result = BitsFromInterval(interval, width);
				const Congruence congruence = EvaluateCongruence(term_id, facts, cache);
				if (congruence.known && congruence.modulus == 0)
					return BitsFromInterval(
						Interval::Exact(static_cast<Int128>(congruence.residue & mask)),
						width
					);
				if (congruence.known && congruence.modulus > 1
				    && (congruence.modulus & (congruence.modulus - 1)) == 0)
				{
					const std::uint64_t low_mask = congruence.modulus - 1;
					result.known_zero_or_one = true;
					result.zero |= low_mask & ~congruence.residue;
					result.one |= low_mask & congruence.residue;
				}
				return result;
			};
			if (term->operation == TermOperation::Constant)
				return finish(term->is_negative
				         ? KnownBits{}
				         : BitsFromInterval(
							   Interval::Exact(static_cast<Int128>(term->value & mask)),
							   width
						   ));
			if (term->operation == TermOperation::Place || term->operation == TermOperation::Opaque)
				return finish(leaf_bits());
			if (term->operation == TermOperation::Convert)
			{
				KnownBits result = EvaluateKnownBits(term->left, facts, cache, depth + 1);
				result.width = width;
				result.zero &= mask;
				result.one &= mask;
				return finish(result);
			}
			if (term->operation == TermOperation::BitNot)
			{
				KnownBits operand = EvaluateKnownBits(term->left, facts, cache, depth + 1);
				return finish(KnownBits{operand.known_zero_or_one, width, operand.one & mask, operand.zero & mask});
			}
			if (term->operation == TermOperation::Conditional)
			{
				const Term* choice = m_terms.Get(term->right);
				if (!choice || choice->operation != TermOperation::Choice)
					return finish(leaf_bits());
				const KnownBits when_true  = EvaluateKnownBits(choice->left, facts, cache, depth + 1);
				const KnownBits when_false = EvaluateKnownBits(choice->right, facts, cache, depth + 1);
				if (!when_true.known_zero_or_one || !when_false.known_zero_or_one)
					return finish(leaf_bits());
				return finish(KnownBits{
					true,
					width,
					when_true.zero & when_false.zero & mask,
					when_true.one & when_false.one & mask,
				});
			}
			KnownBits left  = EvaluateKnownBits(term->left, facts, cache, depth + 1);
			KnownBits right = EvaluateKnownBits(term->right, facts, cache, depth + 1);
			if (term->operation == TermOperation::BitAnd)
				return finish(KnownBits{
					left.known_zero_or_one || right.known_zero_or_one,
					width,
					(left.zero | right.zero) & mask,
					(left.one & right.one) & mask,
				});
			if (term->operation == TermOperation::BitOr)
				return finish(KnownBits{
					left.known_zero_or_one || right.known_zero_or_one,
					width,
					(left.zero & right.zero) & mask,
					(left.one | right.one) & mask,
				});
			if (term->operation == TermOperation::BitXor)
				return finish(KnownBits{
					left.known_zero_or_one || right.known_zero_or_one,
					width,
					((left.zero & right.zero) | (left.one & right.one)) & mask,
					((left.zero & right.one) | (left.one & right.zero)) & mask,
				});
			if (term->operation == TermOperation::ShiftLeft
			    || term->operation == TermOperation::ShiftRight)
			{
				const Interval amount = cache
				                          ? EvaluateTerm(term->right, facts, *cache)
				                          : EvaluateTerm(term->right, facts);
				if (!left.known_zero_or_one || !amount.known || amount.lower != amount.upper
				    || amount.lower < 0 || amount.upper >= static_cast<Int128>(width))
					return finish({});
				const std::uint32_t shift = static_cast<std::uint32_t>(amount.upper);
				if (term->operation == TermOperation::ShiftLeft)
				{
					const std::uint64_t introduced = shift == 0 ? 0 : (std::uint64_t{1} << shift) - 1;
					return finish(KnownBits{
						true,
						width,
						((left.zero << shift) | introduced) & mask,
						(left.one << shift) & mask,
					});
				}
				const std::uint64_t introduced = shift == 0
				                               ? 0
				                               : mask & ~(mask >> shift);
				return finish(KnownBits{
					true,
					width,
					(left.zero >> shift) | introduced,
					left.one >> shift,
				});
			}
			return finish(leaf_bits());
		}

		Interval IRProver::EvaluateTerm(TermId term_id, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return EvaluateTerm(term_id, facts, cache);
		}

		Interval IRProver::EvaluateTerm(
			TermId          term_id,
			const Facts&    facts,
			ProofQueryCache& cache
		) const
		{
			RequireQueryInvariant(m_frame->query_generation == cache.generation);
			if (term_id >= m_frame->intervals.size() && term_id < m_terms.Size())
				m_frame->intervals.resize(m_terms.Size());
			if (term_id < m_frame->intervals.size())
			{
				ProofIntervalCacheEntry& entry = m_frame->intervals[term_id];
				if (entry.generation == cache.generation && entry.state == 2)
					return entry.value;
				if (entry.generation == cache.generation && entry.state == 1)
				{
					++m_query_cycle_hits;
					return Interval::Unknown();
				}
				entry.generation = cache.generation;
				entry.state      = 1;
			}
			const Interval result = [&]() -> Interval
			{
			const TermId canonical = CanonicalAlias(term_id, facts);
			if (canonical != term_id)
				return EvaluateTerm(canonical, facts, cache);
			const Term* term = m_terms.Get(term_id);
			if (!term)
				return Interval::Unknown();
			auto fit_domain = [&](Interval value)
			{
				if (!value.known || term->operation == TermOperation::Constant)
					return value;
				const VerificationType* type = Type(term_id);
				if (!type)
					return value;
				const Interval domain = DeclaredInterval(*type);
				if (domain.known)
					return (value.lower < domain.lower || value.upper > domain.upper)
					         ? Interval::Unknown()
					         : value;
				if (type->kind == VerificationTypeKind::Integer
				    || type->kind == VerificationTypeKind::Enum)
				{
					if (!FitsType(value.lower, *type) || !FitsType(value.upper, *type))
						return Interval::Unknown();
				}
				return value;
			};
			if (term->operation == TermOperation::Length)
			{
				Interval value = EvaluateLength(term->left, facts);
				if (const Interval* known = facts.intervals.Get(term_id))
					value = IntersectIntervals(value, *known);
				return fit_domain(value);
			}
			if (const TermId* source = facts.value_sources.Get(term_id))
				if (*source != term_id)
				{
					Interval value = EvaluateTerm(*source, facts, cache);
					if (const Interval* known = facts.intervals.Get(term_id))
						value = IntersectIntervals(value, *known);
					return fit_domain(value);
				}
			if (const Interval* known = facts.intervals.Get(term_id))
				if (known->known)
					return fit_domain(*known);
			if (term->operation == TermOperation::Constant)
				return Interval::Exact(ConstantTermValue(*term));
			if (term->operation == TermOperation::Place || term->operation == TermOperation::Opaque)
			{
				const VerificationType* type = Type(term_id);
				return type ? DeclaredInterval(*type) : Interval::Unknown();
			}
			if (term->operation == TermOperation::Sequence)
				return Interval::Unknown();
			if (term->operation == TermOperation::Convert)
				return fit_domain(EvaluateTerm(term->left, facts, cache));
			if (term->operation == TermOperation::Negate)
			{
				const Interval operand = EvaluateTerm(term->left, facts, cache);
				if (!operand.known)
					return Interval::Unknown();
				const auto lo = Neg128(operand.upper);
				const auto hi = Neg128(operand.lower);
				if (!lo || !hi)
					return Interval::Unknown();
				return fit_domain(Interval{true, *lo, *hi});
			}
			if (term->operation == TermOperation::LogicalNot)
			{
				const Interval operand = EvaluateTerm(term->left, facts, cache);
				return operand.known && operand.lower == operand.upper
				         ? Interval::Exact(operand.lower == 0 ? 1 : 0)
				         : Interval{true, 0, 1};
			}
			if (term->operation == TermOperation::BitNot)
				return fit_domain(IntervalFromBits(EvaluateKnownBits(term_id, facts, &cache)));
			if (term->operation == TermOperation::LogicalAnd
			    || term->operation == TermOperation::LogicalOr)
			{
				const Interval left  = EvaluateTerm(term->left, facts, cache);
				const Interval right = EvaluateTerm(term->right, facts, cache);
				if (term->operation == TermOperation::LogicalAnd)
				{
					if ((left.known && left.upper == 0 && left.lower == 0)
					    || (right.known && right.upper == 0 && right.lower == 0))
						return Interval::Exact(0);
					if (left.known && left.lower == 1 && right.known && right.lower == 1)
						return Interval::Exact(1);
				}
				else
				{
					if ((left.known && left.lower == 1) || (right.known && right.lower == 1))
						return Interval::Exact(1);
					if (left.known && left.upper == 0 && left.lower == 0 && right.known
					    && right.upper == 0 && right.lower == 0)
						return Interval::Exact(0);
				}
				return Interval{true, 0, 1};
			}
			if (term->operation == TermOperation::Conditional)
			{
				const Term* choice = m_terms.Get(term->right);
				if (!choice || choice->operation != TermOperation::Choice)
					return Interval::Unknown();
				const Interval guard = EvaluateTerm(term->left, facts, cache);
				if (guard.known && guard.lower == guard.upper)
					return fit_domain(EvaluateTerm(
						guard.lower == 0 ? choice->right : choice->left,
						facts,
						cache
					));
				const Interval left_arm  = EvaluateTerm(choice->left, facts, cache);
				const Interval right_arm = EvaluateTerm(choice->right, facts, cache);
				return fit_domain(JoinIntervals(left_arm, right_arm));
			}
			if (term->operation == TermOperation::SpecCall)
			{
				SmallVector<TermId, 8> arg_terms;
				if (m_terms.UnpackSpecCall(term_id, arg_terms))
				{
					SmallVector<Int128, 8> concrete_args;
					bool                   all_concrete = true;
					for (TermId arg_id: arg_terms)
					{
						const Interval arg_iv = EvaluateTerm(arg_id, facts, cache);
						if (!arg_iv.known || arg_iv.lower != arg_iv.upper)
						{
							all_concrete = false;
							break;
						}
						concrete_args.push_back(arg_iv.lower);
					}
					if (all_concrete)
					{
						std::size_t budget = 65536;
						if (const auto evaluated =
						        EvaluateSpecCall(term->function, concrete_args, budget))
							return fit_domain(Interval::Exact(*evaluated));
					}
				}
				const VerificationType* ret_type = Type(term->type);
				Interval                result   = ret_type ? DeclaredInterval(*ret_type)
				                                            : Interval::Unknown();
				if (InRange(term->function, m_function_summaries.size())
				    && m_function_summary_states[term->function.value] == 2)
				{
					const VerificationFunction& callee = m_module.functions[term->function.value];
					const FunctionSummary&      summary = m_function_summaries[term->function.value];
					if (!summary.upper_bound_parameters.empty() && !arg_terms.empty())
					{
						std::uint32_t pi = 0;
						for (const VerificationSymbol& sym: callee.symbols)
						{
							if (sym.kind != VerificationSymbolKind::Parameter)
								continue;
							if (pi >= arg_terms.size())
								break;
							const TermId arg_t = arg_terms[pi++];
							if (std::find(
									summary.upper_bound_parameters.begin(),
									summary.upper_bound_parameters.end(),
									sym.place
								) != summary.upper_bound_parameters.end())
							{
								const Interval arg_iv = EvaluateTerm(arg_t, facts, cache);
								if (arg_iv.known)
								{
									if (!result.known)
										result = Interval{true, kInt128Min, arg_iv.upper};
									else if (arg_iv.upper < result.upper)
										result.upper = arg_iv.upper;
								}
							}
						}
					}
				}
				return result.known && result.lower <= result.upper ? result : Interval::Unknown();
			}
			if (term->operation == TermOperation::Forall)
				return Interval{true, 0, 1};
			if (term->operation == TermOperation::Element)
			{
				const VerificationType* elem_type = Type(term->type);
				return elem_type ? DeclaredInterval(*elem_type) : Interval::Unknown();
			}
			if (term->operation == TermOperation::FloatToInt)
			{
				const VerificationType* target = Type(term->type);
				if (target && target->kind == VerificationTypeKind::Integer
				    && target->bit_width >= 1 && target->bit_width <= 64)
				{
					const FloatRange fr = EvaluateFloatTerm(term->left, facts);
					if (fr.finite && fr.has_lower && fr.has_upper && !fr.empty
					    && fr.lower >= FloatToIntMinBound(*target)
					    && fr.upper <= FloatToIntMaxBound(*target))
					{
						const Int128 lo = DoubleToInt128Trunc(fr.lower);
						const Int128 hi = DoubleToInt128Trunc(fr.upper);
						if (lo <= hi && FitsType(lo, *target) && FitsType(hi, *target))
							return Interval{true, lo, hi};
					}
					return DeclaredInterval(*target);
				}
				return Interval::Unknown();
			}
			if (term->operation == TermOperation::FloatIsFinite
			    || term->operation == TermOperation::FloatEqual
			    || term->operation == TermOperation::FloatNotEqual
			    || term->operation == TermOperation::FloatLess
			    || term->operation == TermOperation::FloatLessEqual
			    || term->operation == TermOperation::FloatGreater
			    || term->operation == TermOperation::FloatGreaterEqual)
			{
				const auto pred = EvaluateFloatPredicate(*term, facts);
				if (pred.has_value())
					return Interval::Exact(*pred ? 1 : 0);
				return Interval{true, 0, 1};
			}
			if (term->operation == TermOperation::FloatConstant
			    || term->operation == TermOperation::FloatConvert
			    || term->operation == TermOperation::FloatTrunc
			    || term->operation == TermOperation::FloatFloor
			    || term->operation == TermOperation::FloatCeil
			    || term->operation == TermOperation::FloatRound
			    || term->operation == TermOperation::FloatNegate
			    || term->operation == TermOperation::FloatAdd
			    || term->operation == TermOperation::FloatSubtract
			    || term->operation == TermOperation::FloatMultiply
			    || term->operation == TermOperation::FloatDivide)
				return Interval::Unknown();
			if (term->operation == TermOperation::Choice)
				return Interval::Unknown();
			if (term->left == InvalidTerm || term->right == InvalidTerm)
				return Interval::Unknown();
			const Interval left  = EvaluateTerm(term->left, facts, cache);
			const Interval right = EvaluateTerm(term->right, facts, cache);
			const Interval bit_interval =
				term->operation == TermOperation::BitAnd
				        || term->operation == TermOperation::BitOr
				        || term->operation == TermOperation::BitXor
				        || term->operation == TermOperation::ShiftLeft
				        || term->operation == TermOperation::ShiftRight
				  ? IntervalFromBits(EvaluateKnownBits(term_id, facts, &cache))
				  : Interval::Unknown();
			if (term->operation == TermOperation::Less)
			{
				if (left.known && right.known)
				{
					if (left.lower >= right.upper)
						return Interval::Exact(0);
					if (left.upper < right.lower)
						return Interval::Exact(1);
				}
				if (ProvesTermLessEqual(term->right, term->left, facts, cache))
					return Interval::Exact(0);
				return left.known && right.known ? Interval{true, 0, 1} : fit_domain(bit_interval);
			}
			if (term->operation == TermOperation::LessEqual)
			{
				if (left.known && right.known)
				{
					if (left.upper <= right.lower)
						return Interval::Exact(1);
					if (left.lower > right.upper)
						return Interval::Exact(0);
				}
				if (ProvesTermLessEqual(term->left, term->right, facts, cache))
					return Interval::Exact(1);
				return left.known && right.known ? Interval{true, 0, 1} : fit_domain(bit_interval);
			}
			if (term->operation == TermOperation::Greater)
			{
				if (left.known && right.known)
				{
					if (left.upper <= right.lower)
						return Interval::Exact(0);
					if (left.lower > right.upper)
						return Interval::Exact(1);
				}
				if (ProvesTermLessEqual(term->left, term->right, facts, cache))
					return Interval::Exact(0);
				return left.known && right.known ? Interval{true, 0, 1} : fit_domain(bit_interval);
			}
			if (term->operation == TermOperation::GreaterEqual)
			{
				if (left.known && right.known)
				{
					if (left.lower >= right.upper)
						return Interval::Exact(1);
					if (left.upper < right.lower)
						return Interval::Exact(0);
				}
				if (ProvesTermLessEqual(term->right, term->left, facts, cache))
					return Interval::Exact(1);
				return left.known && right.known ? Interval{true, 0, 1} : fit_domain(bit_interval);
			}
			if (term->operation == TermOperation::Equal)
			{
				if (left.known && right.known)
				{
					if (left.lower == left.upper && right.lower == right.upper
					    && left.lower == right.lower)
						return Interval::Exact(1);
					if (left.upper < right.lower || right.upper < left.lower)
						return Interval::Exact(0);
				}
				if (ProvesTermLessEqual(term->left, term->right, facts, cache)
				    && ProvesTermLessEqual(term->right, term->left, facts, cache))
					return Interval::Exact(1);
				return left.known && right.known ? Interval{true, 0, 1} : fit_domain(bit_interval);
			}
			if (term->operation == TermOperation::NotEqual)
			{
				if (left.known && right.known)
				{
					if (left.upper < right.lower || right.upper < left.lower)
						return Interval::Exact(1);
					if (left.lower == left.upper && right.lower == right.upper
					    && left.lower == right.lower)
						return Interval::Exact(0);
				}
				if (ProvesTermLessEqual(term->left, term->right, facts, cache)
				    && ProvesTermLessEqual(term->right, term->left, facts, cache))
					return Interval::Exact(0);
				return left.known && right.known ? Interval{true, 0, 1} : fit_domain(bit_interval);
			}
			if (!left.known || !right.known)
				return fit_domain(bit_interval);
			switch (term->operation)
			{
				case TermOperation::Add:
					{
						const auto lo = Add128(left.lower, right.lower);
						const auto hi = Add128(left.upper, right.upper);
						if (!lo || !hi)
							return Interval::Unknown();
						return fit_domain(Interval{true, *lo, *hi});
					}
				case TermOperation::Subtract:
					{
						const auto lo = Sub128(left.lower, right.upper);
						const auto hi = Sub128(left.upper, right.lower);
						if (!lo || !hi)
							return Interval::Unknown();
						Int128 lower = *lo;
						Int128 upper = *hi;
						if (lower < 0 && ProvesTermLessEqual(term->right, term->left, facts, cache))
							lower = 0;
						if (upper > 0 && ProvesTermLessEqual(term->left, term->right, facts, cache))
							upper = 0;
						return lower <= upper ? fit_domain(Interval{true, lower, upper})
						                      : Interval::Unknown();
					}
				case TermOperation::Multiply:
					{
						const auto p1 = Mul128(left.lower, right.lower);
						const auto p2 = Mul128(left.lower, right.upper);
						const auto p3 = Mul128(left.upper, right.lower);
						const auto p4 = Mul128(left.upper, right.upper);
						if (!p1 || !p2 || !p3 || !p4)
							return Interval::Unknown();
						return fit_domain(
							Interval{
								true,
								std::min({*p1, *p2, *p3, *p4}),
								std::max({*p1, *p2, *p3, *p4}),
							}
						);
					}
				case TermOperation::Divide:
					{
						auto divide_nonempty = [&](Int128 d_lo, Int128 d_hi) -> Interval
						{
							if ((left.lower == kInt128Min && (d_lo == -1 || d_hi == -1))
							    || (left.upper == kInt128Min && (d_lo == -1 || d_hi == -1)))
								return Interval::Unknown();
							const Int128 q1 = left.lower / d_lo;
							const Int128 q2 = left.lower / d_hi;
							const Int128 q3 = left.upper / d_lo;
							const Int128 q4 = left.upper / d_hi;
							return Interval{
								true,
								std::min({q1, q2, q3, q4}),
								std::max({q1, q2, q3, q4}),
							};
						};
						if (right.lower > 0 || right.upper < 0)
							return fit_domain(divide_nonempty(right.lower, right.upper));
						if (IsKnownNonzero(term->right, facts, &cache))
						{
							Interval result_iv = Interval::Unknown();
							if (right.lower < 0)
								result_iv = divide_nonempty(right.lower, -1);
							if (right.upper > 0)
							{
								const Interval pos = divide_nonempty(1, right.upper);
								result_iv = result_iv.known ? JoinIntervals(result_iv, pos) : pos;
							}
							return fit_domain(result_iv);
						}
						return Interval::Unknown();
					}
				case TermOperation::Remainder:
					{
						if (right.lower == 0 && right.upper == 0)
							return Interval::Unknown();
						if (left.lower == left.upper && right.lower == right.upper
						    && right.lower != 0)
						{
							if (left.lower == kInt128Min && right.lower == -1)
								return Interval::Exact(0);
							return fit_domain(Interval::Exact(left.lower % right.lower));
						}
						if (left.lower >= 0 && right.lower > 0)
						{
							if (const Congruence congruence =
							        EvaluateCongruence(term_id, facts, &cache);
							    congruence.known && congruence.modulus == 0)
								return fit_domain(
									Interval::Exact(static_cast<Int128>(congruence.residue))
								);
							return fit_domain(
								Interval{true, 0, std::min(left.upper, right.upper - 1)}
							);
						}
						if (right.lower > 0 || right.upper < 0
						    || IsKnownNonzero(term->right, facts, &cache))
						{
							const auto neg_rlo = Neg128(right.lower);
							const auto neg_rhi = Neg128(right.upper);
							if (!neg_rlo || !neg_rhi)
								return Interval::Unknown();
							const Int128 max_abs_b = std::max(
								right.lower < 0 ? *neg_rlo : right.lower,
								right.upper < 0 ? *neg_rhi : right.upper
							);
							if (max_abs_b <= 0)
								return Interval::Unknown();
							const Int128 bound = max_abs_b - 1;
							const Int128 lo = left.lower >= 0 ? Int128{0}
							                                  : std::max(left.lower, -bound);
							const Int128 hi = left.upper <= 0 ? Int128{0}
							                                  : std::min(left.upper, bound);
							return fit_domain(Interval{true, lo, hi});
						}
						return Interval::Unknown();
					}
				case TermOperation::BitAnd:
					if (left.lower >= 0 && right.lower >= 0 && FitsNonnegativeU64(left.upper)
					    && FitsNonnegativeU64(right.upper))
					{
						const std::uint64_t l_lo = static_cast<std::uint64_t>(left.lower);
						const std::uint64_t l_hi = static_cast<std::uint64_t>(left.upper);
						const std::uint64_t r_lo = static_cast<std::uint64_t>(right.lower);
						const std::uint64_t r_hi = static_cast<std::uint64_t>(right.upper);
						if (l_lo == l_hi && r_lo == r_hi)
							return fit_domain(Interval::Exact(static_cast<Int128>(l_lo & r_lo)));
						return fit_domain(IntersectIntervals(
							Interval{true, 0, static_cast<Int128>(std::min(l_hi, r_hi))},
							bit_interval
						));
					}
					return fit_domain(bit_interval);
				case TermOperation::BitOr:
				case TermOperation::BitXor:
					if (left.lower >= 0 && right.lower >= 0 && FitsNonnegativeU64(left.upper)
					    && FitsNonnegativeU64(right.upper))
					{
						const std::uint64_t l_lo = static_cast<std::uint64_t>(left.lower);
						const std::uint64_t l_hi = static_cast<std::uint64_t>(left.upper);
						const std::uint64_t r_lo = static_cast<std::uint64_t>(right.lower);
						const std::uint64_t r_hi = static_cast<std::uint64_t>(right.upper);
						if (l_lo == l_hi && r_lo == r_hi)
							return fit_domain(Interval::Exact(static_cast<Int128>(
								term->operation == TermOperation::BitOr ? (l_lo | r_lo)
								                                        : (l_lo ^ r_lo)
							)));
						const std::uint32_t bits = std::max(BitLength(l_hi), BitLength(r_hi));
						const std::uint64_t maximum =
							bits >= 64 ? std::numeric_limits<std::uint64_t>::max()
							: bits == 0 ? 0
							            : (std::uint64_t{1} << bits) - 1;
						return fit_domain(IntersectIntervals(
							Interval{true, 0, static_cast<Int128>(maximum)},
							bit_interval
						));
					}
					return fit_domain(bit_interval);
				case TermOperation::ShiftRight:
					{
						if (right.lower < 0 || right.upper >= 64)
							return Interval::Unknown();
						const std::uint32_t s_lo = static_cast<std::uint32_t>(right.lower);
						const std::uint32_t s_hi = static_cast<std::uint32_t>(right.upper);
						const Int128        r1   = ArithmeticShiftRight128(left.lower, s_lo);
						const Int128        r2   = ArithmeticShiftRight128(left.lower, s_hi);
						const Int128        r3   = ArithmeticShiftRight128(left.upper, s_lo);
						const Int128        r4   = ArithmeticShiftRight128(left.upper, s_hi);
						const Interval      shifted{
                            true,
                            std::min({r1, r2, r3, r4}),
                            std::max({r1, r2, r3, r4}),
                        };
						return fit_domain(IntersectIntervals(shifted, bit_interval));
					}
				case TermOperation::ShiftLeft:
					{
						if (right.lower < 0 || right.upper >= 127)
							return Interval::Unknown();
						const Int128 scale_lo = static_cast<Int128>(
							UInt128{1} << static_cast<std::uint32_t>(right.lower)
						);
						const Int128 scale_hi = static_cast<Int128>(
							UInt128{1} << static_cast<std::uint32_t>(right.upper)
						);
						const auto   p1       = Mul128(left.lower, scale_lo);
						const auto   p2       = Mul128(left.lower, scale_hi);
						const auto   p3       = Mul128(left.upper, scale_lo);
						const auto   p4       = Mul128(left.upper, scale_hi);
						if (!p1 || !p2 || !p3 || !p4)
							return Interval::Unknown();
						const Interval unmasked{
							true,
							std::min({*p1, *p2, *p3, *p4}),
							std::max({*p1, *p2, *p3, *p4}),
						};
						if (term->is_wrapping)
						{
							const VerificationType* ty = Type(term_id);
							if (!ty || !HasCompactDomain(*ty))
								return Interval::Unknown();
							if (FitsType(unmasked.lower, *ty) && FitsType(unmasked.upper, *ty))
								return IntersectIntervals(unmasked, bit_interval);
							if (unmasked.lower == unmasked.upper && !ty->is_signed
							    && ty->bit_width <= 64 && unmasked.lower >= 0)
							{
								const std::uint64_t mask =
									ty->bit_width == 64
										? ~std::uint64_t{0}
										: ((std::uint64_t{1} << ty->bit_width) - 1u);
								return Interval::Exact(
									static_cast<Int128>(
										static_cast<std::uint64_t>(unmasked.lower) & mask
									)
								);
							}
							return IntersectIntervals(DeclaredInterval(*ty), bit_interval);
						}
						return fit_domain(IntersectIntervals(unmasked, bit_interval));
					}
				default: return Interval::Unknown();
			}
			}();
			RequireQueryInvariant(m_frame->query_generation == cache.generation);
			if (term_id < m_frame->intervals.size())
			{
				ProofIntervalCacheEntry& entry = m_frame->intervals[term_id];
				entry.value      = result;
				entry.generation = cache.generation;
				entry.state      = 2;
			}
			return result;
		}

		std::size_t IRProver::LookupOrInsertRelationCache(
			TermId left,
			TermId right,
			bool&  hit,
			bool&  cached_val
		) const
		{
			auto rel_hash = [](TermId l, TermId r) -> std::size_t
			{
				std::uint64_t x = (static_cast<std::uint64_t>(l) << 32) | r;
				x ^= x >> 30;
				x *= 0xbf58476d1ce4e5b9ULL;
				x ^= x >> 27;
				x *= 0x94d049bb133111ebULL;
				x ^= x >> 31;
				return static_cast<std::size_t>(x);
			};
			auto& relations   = m_frame->relations;
			auto& rel_buckets = m_frame->rel_buckets;
			if (rel_buckets.empty())
			{
				for (std::size_t i = 0; i < relations.size(); ++i)
				{
					ProofRelationCacheEntry& relation = relations[i];
					if (relation.left == left && relation.right == right)
					{
						if (relation.state == 0)
						{
							relation.state = 1;
							hit            = false;
							return i;
						}
						hit = true;
						if (relation.state == 1)
						{
							++m_query_cycle_hits;
							cached_val = false;
						}
						else
							cached_val = relation.result;
						return i;
					}
				}
				hit = false;
				const std::size_t idx = relations.size();
				relations.push_back(ProofRelationCacheEntry{left, right, 1, false});
				if (relations.size() >= 16)
				{
					rel_buckets.assign(64, 0u);
					const std::size_t mask = rel_buckets.size() - 1;
					for (std::size_t i = 0; i < relations.size(); ++i)
					{
						std::size_t b =
							rel_hash(relations[i].left, relations[i].right) & mask;
						while (rel_buckets[b] != 0)
							b = (b + 1) & mask;
						rel_buckets[b] = static_cast<std::uint32_t>(i + 1);
					}
				}
				return idx;
			}
			if ((relations.size() + 1) * 10 >= rel_buckets.size() * 7)
			{
				std::vector<std::uint32_t> grown(rel_buckets.size() * 2, 0u);
				const std::size_t          mask = grown.size() - 1;
				for (std::size_t i = 0; i < relations.size(); ++i)
				{
					std::size_t b =
						rel_hash(relations[i].left, relations[i].right) & mask;
					while (grown[b] != 0)
						b = (b + 1) & mask;
					grown[b] = static_cast<std::uint32_t>(i + 1);
				}
				rel_buckets.swap(grown);
			}
			const std::size_t mask = rel_buckets.size() - 1;
			std::size_t       b    = rel_hash(left, right) & mask;
			for (;;)
			{
				const std::uint32_t slot = rel_buckets[b];
				if (slot == 0)
					break;
				ProofRelationCacheEntry& relation = relations[slot - 1];
				if (relation.left == left && relation.right == right)
				{
					if (relation.state == 0)
					{
						relation.state = 1;
						hit            = false;
						return slot - 1;
					}
					hit = true;
					if (relation.state == 1)
					{
						++m_query_cycle_hits;
						cached_val = false;
					}
					else
						cached_val = relation.result;
					return slot - 1;
				}
				b = (b + 1) & mask;
			}
			hit = false;
			const std::size_t idx = relations.size();
			relations.push_back(ProofRelationCacheEntry{left, right, 1, false});
			rel_buckets[b] = static_cast<std::uint32_t>(idx + 1);
			return idx;
		}

		std::uint32_t IRProver::GetTermAffineSlot(
			TermId           raw_id,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			RequireQueryInvariant(m_frame->affine_generation == cache.affine_generation);
			constexpr std::uint32_t kInvalidSlot = std::numeric_limits<std::uint32_t>::max();
			if (raw_id == InvalidTerm)
				return kInvalidSlot;
			const TermId term_id = CanonicalAlias(raw_id, facts);
			if (term_id >= m_terms.Size())
				return kInvalidSlot;
			if (m_query_affine_gen.size() < m_terms.Size())
			{
				m_query_affine_gen.resize(m_terms.Size(), 0u);
				m_query_affine_slot.resize(m_terms.Size(), 0u);
			}
			if (m_query_affine_gen[term_id] == cache.affine_generation)
			{
				const std::uint32_t slot = m_query_affine_slot[term_id];
				if (slot < m_query_affine_pool.size())
				{
					if (m_query_affine_pool[slot].state == 2)
						return slot;
					++m_query_cycle_hits;
					return kInvalidSlot;
				}
			}
			const std::uint32_t slot = static_cast<std::uint32_t>(m_query_affine_pool.size());
			m_query_affine_pool.emplace_back();
			m_query_affine_pool[slot].state = 1;
			m_query_affine_gen[term_id]     = cache.affine_generation;
			m_query_affine_slot[term_id]    = slot;

			AffineExpression expr;
			const Term*      term = m_terms.Get(term_id);
			if (!term)
			{
				expr.valid = false;
			}
			else
			{
				const Term t = *term;
				bool       as_leaf = true;
				switch (t.operation)
				{
					case TermOperation::Constant:
						expr.constant = WideSigned{
							WideUnsigned::From(t.value),
							t.is_negative && t.value != 0,
						};
						as_leaf = false;
						break;
					case TermOperation::Convert:
						{
							if (t.is_wrapping)
								break;
							const VerificationType* dst_ty = Type(term_id);
							const VerificationType* src_ty = Type(t.left);
							if (!dst_ty || !src_ty)
								break;
							if (dst_ty->kind == VerificationTypeKind::Bool
							    && src_ty->kind != VerificationTypeKind::Bool)
								break;
							const bool dst_is_int =
								dst_ty->kind == VerificationTypeKind::Integer
								|| dst_ty->kind == VerificationTypeKind::Enum;
							const bool src_is_int =
								src_ty->kind == VerificationTypeKind::Integer
								|| src_ty->kind == VerificationTypeKind::Enum
								|| src_ty->kind == VerificationTypeKind::Bool;
							if (!dst_is_int || !src_is_int)
								break;
							const Interval src_dom = DeclaredInterval(*src_ty);
							const Interval dst_dom = DeclaredInterval(*dst_ty);
							const bool     widening_exact =
								src_dom.known && dst_dom.known && src_dom.lower >= dst_dom.lower
								&& src_dom.upper <= dst_dom.upper;
							if (!widening_exact)
							{
								if (!m_frame->affine_used_quick_iv)
								{
									m_frame->affine_used_quick_iv  = true;
									m_frame->cached_affine_iv      = facts.intervals.Version();
									m_frame->cached_affine_vs      = facts.value_sources.Version();
									m_frame->cached_affine_len_iv  = facts.length_intervals.Version();
									m_frame->cached_affine_len_src = facts.length_sources.Version();
									m_frame->cached_affine_min_len = facts.minimum_lengths.Version();
								}
								auto quick_interval =
									[&](auto&& self, TermId tid, int depth) -> Interval
								{
									if (depth > 6 || tid == InvalidTerm)
										return Interval::Unknown();
									const TermId canon = CanonicalAlias(tid, facts);
									Interval     iv    = Interval::Unknown();
									auto         tighten = [&](const Interval& other)
									{
										if (!other.known)
											return;
										iv = iv.known ? IntersectIntervals(iv, other) : other;
									};
									if (const VerificationType* ty = Type(canon))
										tighten(DeclaredInterval(*ty));
									if (const Interval* known = facts.intervals.Get(canon))
										tighten(*known);
									if (canon != tid)
									{
										if (const Interval* known = facts.intervals.Get(tid))
											tighten(*known);
									}
									if (const TermId* src = facts.value_sources.Get(canon);
									    src && *src != canon)
										tighten(self(self, *src, depth + 1));
									if (const Term* tn = m_terms.Get(canon))
									{
										if (tn->operation == TermOperation::Constant)
											tighten(Interval::Exact(ConstantTermValue(*tn)));
										else if (tn->operation == TermOperation::Length)
											tighten(EvaluateLength(tn->left, facts));
										else if (!tn->is_wrapping
										         && (tn->operation == TermOperation::Add
										             || tn->operation == TermOperation::Subtract))
										{
											const Interval a = self(self, tn->left, depth + 1);
											const Interval b = self(self, tn->right, depth + 1);
											if (a.known && b.known)
											{
												if (tn->operation == TermOperation::Add)
												{
													const auto lo = Add128(a.lower, b.lower);
													const auto hi = Add128(a.upper, b.upper);
													if (lo && hi)
														tighten(Interval{true, *lo, *hi});
												}
												else
												{
													const auto lo = Sub128(a.lower, b.upper);
													const auto hi = Sub128(a.upper, b.lower);
													if (lo && hi)
														tighten(Interval{true, *lo, *hi});
												}
											}
										}
									}
									if (depth <= 2)
									{
										SmallVector<std::pair<TermId, bool>, 24> work;
										SmallVector<TermId, 24>                  seen;
										work.push_back({canon, false});
										seen.push_back(canon);
										while (!work.empty() && seen.size() < 24)
										{
											const TermId cur           = work.back().first;
											const bool   strict_so_far = work.back().second;
											work.pop_back();
											auto apply_upper = [&](const Interval& uiv, bool strict)
											{
												if (!uiv.known)
													return;
												Int128 hi = uiv.upper;
												if (strict)
												{
													const auto dec = Sub128(hi, 1);
													if (!dec)
														return;
													hi = *dec;
												}
												const Int128 lo = iv.known ? iv.lower : kInt128Min;
												if (lo <= hi)
													tighten(Interval{true, lo, hi});
											};
											if (cur != canon)
											{
												if (const Interval* k = facts.intervals.Get(cur))
													apply_upper(*k, strict_so_far);
												if (const Term* ct = m_terms.Get(cur))
												{
													if (ct->operation == TermOperation::Constant)
														apply_upper(
															Interval::Exact(ConstantTermValue(*ct)),
															strict_so_far
														);
													else if (ct->operation == TermOperation::Length)
														apply_upper(
															EvaluateLength(ct->left, facts),
															strict_so_far
														);
												}
											}
											auto enqueue = [&](TermId raw_next, bool edge_strict)
											{
												const TermId next = CanonicalAlias(raw_next, facts);
												if (seen.size() < 24
												    && std::find(seen.begin(), seen.end(), next)
												           == seen.end())
												{
													seen.push_back(next);
													work.push_back(
														{next, strict_so_far || edge_strict}
													);
												}
											};
											if (const TermId* src = facts.value_sources.Get(cur);
											    src && *src != cur)
												enqueue(*src, false);
											for (auto it = std::lower_bound(
													 facts.less_equal.begin(),
													 facts.less_equal.end(),
													 std::pair<TermId, TermId>{cur, InvalidTerm}
												 );
											     it != facts.less_equal.end() && it->first == cur;
											     ++it)
												enqueue(it->second, false);
											for (auto it = std::lower_bound(
													 facts.less_than.begin(),
													 facts.less_than.end(),
													 std::pair<TermId, TermId>{cur, InvalidTerm}
												 );
											     it != facts.less_than.end() && it->first == cur;
											     ++it)
												enqueue(it->second, true);
										}
									}
									return iv;
								};
								const Interval src_iv = quick_interval(quick_interval, t.left, 0);
								if (!src_iv.known || !FitsType(src_iv.lower, *dst_ty)
								    || !FitsType(src_iv.upper, *dst_ty))
									break;
							}
							expr    = GetTermAffine(t.left, facts, cache).expr;
							as_leaf = false;
							break;
						}
					case TermOperation::Negate:
						if (!t.is_wrapping)
						{
							const auto& sub = GetTermAffine(t.left, facts, cache);
							if (!sub.expr.valid || !AddSignedScaledAffine(expr, sub.expr, -1))
								expr.valid = false;
							as_leaf = false;
						}
						break;
					case TermOperation::Add:
						if (!t.is_wrapping)
						{
							const auto& l = GetTermAffine(t.left, facts, cache);
							const auto& r = GetTermAffine(t.right, facts, cache);
							if (!l.expr.valid || !r.expr.valid)
								expr.valid = false;
							else
							{
								expr = l.expr;
								if (!AddSignedScaledAffine(expr, r.expr, 1))
									expr.valid = false;
							}
							as_leaf = false;
						}
						break;
					case TermOperation::Subtract:
						if (!t.is_wrapping)
						{
							const auto& l = GetTermAffine(t.left, facts, cache);
							const auto& r = GetTermAffine(t.right, facts, cache);
							if (!l.expr.valid || !r.expr.valid)
								expr.valid = false;
							else
							{
								expr = l.expr;
								if (!AddSignedScaledAffine(expr, r.expr, -1))
									expr.valid = false;
							}
							as_leaf = false;
						}
						break;
					case TermOperation::Multiply:
						if (!t.is_wrapping)
						{
							const Term* lt = m_terms.Get(t.left);
							const Term* rt = m_terms.Get(t.right);
							const Term* factor =
								lt && lt->operation == TermOperation::Constant
									? lt
									: (rt && rt->operation == TermOperation::Constant ? rt
									                                                  : nullptr);
							const TermId operand = factor == lt ? t.right : t.left;
							if (factor
							    && factor->value
							           <= static_cast<std::uint64_t>(
										   std::numeric_limits<std::int64_t>::max()
									   ))
							{
								const std::int64_t mag = static_cast<std::int64_t>(factor->value);
								const std::int64_t scaled = factor->is_negative ? -mag : mag;
								if (scaled != 0)
								{
									const auto& sub = GetTermAffine(operand, facts, cache);
									if (!sub.expr.valid)
									{
										expr.valid = false;
										as_leaf    = false;
									}
									else if (AddSignedScaledAffine(expr, sub.expr, scaled))
									{
										as_leaf = false;
									}
									else
									{
										expr    = AffineExpression{};
										as_leaf = true;
									}
								}
								else
								{
									as_leaf = false;
								}
							}
						}
						break;
					case TermOperation::ShiftLeft:
						if (!t.is_wrapping)
						{
							const Term* amount = m_terms.Get(t.right);
							if (amount && amount->operation == TermOperation::Constant
							    && !amount->is_negative && amount->value < 63)
							{
								const std::int64_t scaled =
									static_cast<std::int64_t>(std::uint64_t{1} << amount->value);
								const auto& sub = GetTermAffine(t.left, facts, cache);
								if (!sub.expr.valid)
								{
									expr.valid = false;
									as_leaf    = false;
								}
								else if (AddSignedScaledAffine(expr, sub.expr, scaled))
								{
									as_leaf = false;
								}
								else
								{
									expr    = AffineExpression{};
									as_leaf = true;
								}
							}
						}
						break;
					default: break;
				}
				if (as_leaf)
					expr.coefficients.push_back(AffineCoefficient{term_id, 1});
			}
			ProofAffineCacheEntry& out = m_query_affine_pool[slot];
			out.coeff_hash             = expr.valid ? HashAffineCoefficients(expr) : 0;
			out.expr                   = std::move(expr);
			out.state                  = 2;
			return slot;
		}

		const ProofAffineCacheEntry& IRProver::GetTermAffine(
			TermId           raw_id,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			static const ProofAffineCacheEntry kInvalidEntry{
				AffineExpression{{}, {}, false},
				0,
				2,
			};
			const std::uint32_t slot = GetTermAffineSlot(raw_id, facts, cache);
			return slot == std::numeric_limits<std::uint32_t>::max() ? kInvalidEntry
			                                                         : m_query_affine_pool[slot];
		}

		bool IRProver::AddAffineTermCached(
			AffineExpression& expression,
			TermId            term,
			std::int64_t      multiplier,
			const Facts&      facts,
			ProofQueryCache&  cache
		) const
		{
			if (!expression.valid || multiplier == 0)
				return expression.valid;
			if (multiplier == std::numeric_limits<std::int64_t>::min())
				return expression.valid = false;
			const TermId canon = CanonicalAlias(term, facts);
			if (m_terms.IsAtomicForAffine(canon))
			{
				expression.valid = MergeAffineCoefficient(expression, canon, multiplier);
				return expression.valid;
			}
			const auto& entry = GetTermAffine(canon, facts, cache);
			if (!entry.expr.valid)
				return expression.valid = false;
			return AddSignedScaledAffine(expression, entry.expr, multiplier);
		}

		AffineExpression IRProver::NormalizeAffineCached(
			TermId           left,
			TermId           right,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			const TermId cl = CanonicalAlias(left, facts);
			const TermId cr = CanonicalAlias(right, facts);
			if (cl == cr)
				return AffineExpression{};
			if (m_terms.IsAtomicForAffine(cl) && m_terms.IsAtomicForAffine(cr))
			{
				AffineExpression expression;
				if (cl < cr)
				{
					expression.coefficients.push_back(AffineCoefficient{cl, 1});
					expression.coefficients.push_back(AffineCoefficient{cr, -1});
				}
				else
				{
					expression.coefficients.push_back(AffineCoefficient{cr, -1});
					expression.coefficients.push_back(AffineCoefficient{cl, 1});
				}
				return expression;
			}
			const auto&      al = GetTermAffine(cl, facts, cache);
			const auto&      ar = GetTermAffine(cr, facts, cache);
			AffineExpression expression;
			if (!al.expr.valid || !ar.expr.valid)
			{
				expression.valid = false;
				return expression;
			}
			expression = al.expr;
			if (!AddSignedScaledAffine(expression, ar.expr, -1))
				expression.valid = false;
			return expression;
		}

		AffineExpression IRProver::NormalizeAffineWithEqualitiesCached(
			TermId           left,
			TermId           right,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			AffineExpression expression = NormalizeAffineCached(left, right, facts, cache);
			if (!expression.valid || expression.coefficients.empty())
				return expression;
			SmallVector<TermId, 16> eliminated;
			for (std::size_t substitution = 0;
			     substitution < 16 && !expression.coefficients.empty();
			     ++substitution)
			{
				bool changed = false;
				for (std::size_t coefficient_index = expression.coefficients.size();
				     coefficient_index > 0;
				     --coefficient_index)
				{
					const AffineCoefficient coefficient =
						expression.coefficients[coefficient_index - 1];
					if (std::find(eliminated.begin(), eliminated.end(), coefficient.term)
					    != eliminated.end())
						continue;
					const auto first_equality = std::lower_bound(
						facts.less_equal.begin(),
						facts.less_equal.end(),
						std::pair<TermId, TermId>{coefficient.term, InvalidTerm}
					);
					for (auto equality = first_equality;
					     equality != facts.less_equal.end() && equality->first == coefficient.term;
					     ++equality)
					{
						const std::pair<TermId, TermId> reverse{equality->second, equality->first};
						if (!std::binary_search(
							   facts.less_equal.begin(),
							   facts.less_equal.end(),
							   reverse
						   ))
							continue;
						AffineExpression equation =
							NormalizeAffineCached(equality->first, equality->second, facts, cache);
						if (!equation.valid)
							continue;
						const auto pivot = std::lower_bound(
							equation.coefficients.begin(),
							equation.coefficients.end(),
							coefficient.term,
							[](const AffineCoefficient& item, TermId term)
							{ return item.term < term; }
						);
						if (pivot == equation.coefficients.end() || pivot->term != coefficient.term
						    || AbsoluteCoefficient(pivot->coefficient) != 1)
							continue;
						bool reintroduces_eliminated = false;
						for (const AffineCoefficient& item: equation.coefficients)
							if (item.term != coefficient.term
							    && std::find(eliminated.begin(), eliminated.end(), item.term)
							           != eliminated.end())
							{
								reintroduces_eliminated = true;
								break;
							}
						if (reintroduces_eliminated
						    || coefficient.coefficient == std::numeric_limits<std::int64_t>::min())
							continue;
						const std::int64_t scale = pivot->coefficient == 1
						                                 ? -coefficient.coefficient
						                                 : coefficient.coefficient;
						if (!AddSignedScaledAffine(expression, equation, scale))
							return expression;
						eliminated.push_back(coefficient.term);
						changed = true;
						break;
					}
					if (changed)
						break;
				}
				if (!changed)
					break;
			}
			return expression;
		}

		void IRProver::EnsureQueryEdgeIndex(const Facts& facts, ProofQueryCache& cache) const
		{
			RequireQueryInvariant(m_frame->affine_generation == cache.affine_generation);
			if (m_frame->edge_index_gen == cache.affine_generation)
				return;
			m_frame->edge_index_gen      = cache.affine_generation;
			m_frame->has_const_divide_eq = false;
			m_frame->le_entries.clear();
			m_frame->lt_entries.clear();
			m_frame->spec_le_edges.clear();
			m_frame->wrap_le_edges.clear();
			m_frame->wrap_lt_edges.clear();
			m_frame->invalid_le_edges.clear();
			m_frame->invalid_lt_edges.clear();

			constexpr std::uint32_t kInvalidSlot = std::numeric_limits<std::uint32_t>::max();
			m_frame->le_entries.reserve(facts.less_equal.size());
			for (std::uint32_t i = 0; i < facts.less_equal.size(); ++i)
			{
				const auto&  rel = facts.less_equal[i];
				const TermId lhs = CanonicalAlias(rel.first, facts);
				if (!m_frame->has_const_divide_eq
				    && (m_terms.HasConstDivide(rel.first) || m_terms.HasConstDivide(rel.second)
				        || m_terms.HasConstDivide(lhs)
				        || m_terms.HasConstDivide(CanonicalAlias(rel.second, facts))))
					m_frame->has_const_divide_eq = true;
				const Term* ln = m_terms.Get(lhs);
				if (ln)
				{
					if (ln->operation == TermOperation::SpecCall)
						m_frame->spec_le_edges.push_back(i);
					else if (ln->is_wrapping
					         && (ln->operation == TermOperation::Add
					             || ln->operation == TermOperation::Subtract))
						m_frame->wrap_le_edges.push_back(i);
				}
				const std::uint32_t slot = GetTermAffineSlot(lhs, facts, cache);
				if (slot != kInvalidSlot && m_query_affine_pool[slot].expr.valid)
					m_frame->le_entries.push_back(
						QueryEdgeHashEntry{m_query_affine_pool[slot].coeff_hash, i, slot}
					);
				else
					m_frame->invalid_le_edges.push_back(i);
			}
			std::sort(m_frame->le_entries.begin(), m_frame->le_entries.end());

			m_frame->lt_entries.reserve(facts.less_than.size());
			for (std::uint32_t i = 0; i < facts.less_than.size(); ++i)
			{
				const TermId lhs = CanonicalAlias(facts.less_than[i].first, facts);
				const Term*  ln  = m_terms.Get(lhs);
				if (ln && ln->is_wrapping
				    && (ln->operation == TermOperation::Add
				        || ln->operation == TermOperation::Subtract))
					m_frame->wrap_lt_edges.push_back(i);
				const std::uint32_t slot = GetTermAffineSlot(lhs, facts, cache);
				if (slot != kInvalidSlot && m_query_affine_pool[slot].expr.valid)
					m_frame->lt_entries.push_back(
						QueryEdgeHashEntry{m_query_affine_pool[slot].coeff_hash, i, slot}
					);
				else
					m_frame->invalid_lt_edges.push_back(i);
			}
			std::sort(m_frame->lt_entries.begin(), m_frame->lt_entries.end());
		}

		std::uint64_t IRProver::CachedStrictGap(
			std::uint32_t    edge_index,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			RequireQueryInvariant(m_frame->query_generation == cache.generation);
			if (m_frame->lt_gaps_gen != cache.generation)
			{
				m_frame->lt_gaps.assign(facts.less_than.size(), 0u);
				m_frame->lt_gaps_gen = cache.generation;
			}
			if (edge_index < m_frame->lt_gaps.size() && m_frame->lt_gaps[edge_index] != 0)
				return m_frame->lt_gaps[edge_index];
			const auto&      relation = facts.less_than[edge_index];
			const Congruence first_c  = EvaluateCongruence(relation.first, facts, &cache);
			std::uint64_t    gap      = 1;
			if (first_c.known && (first_c.modulus == 0 || first_c.modulus > 1))
			{
				const Congruence second_c = EvaluateCongruence(relation.second, facts, &cache);
				gap                       = CommonCongruenceGap(first_c, second_c);
			}
			RequireQueryInvariant(m_frame->query_generation == cache.generation);
			if (edge_index < m_frame->lt_gaps.size())
				m_frame->lt_gaps[edge_index] = gap;
			return gap;
		}

		void IRProver::EnsureQueryRelDiffIndex(const Facts& facts, ProofQueryCache& cache) const
		{
			RequireQueryInvariant(m_frame->affine_generation == cache.affine_generation);
			if (m_frame->rel_diff_gen == cache.affine_generation)
				return;
			m_frame->rel_diff_gen = cache.affine_generation;
			m_frame->le_diffs.clear();
			m_frame->lt_diffs.clear();
			m_frame->le_diffs.reserve(facts.less_equal.size());
			for (std::uint32_t i = 0; i < facts.less_equal.size(); ++i)
			{
				const auto& rel = facts.less_equal[i];
				if (m_terms.IsAtomicForAffine(rel.first) && m_terms.IsAtomicForAffine(rel.second))
					continue;
				AffineExpression rel_diff =
					NormalizeAffineCached(rel.first, rel.second, facts, cache);
				if (rel_diff.valid && !rel_diff.coefficients.empty())
				{
					const std::uint64_t h = HashAffineCoefficients(rel_diff);
					m_frame->le_diffs.push_back(QueryRelDiffEntry{h, i, std::move(rel_diff)});
				}
			}
			std::sort(
				m_frame->le_diffs.begin(),
				m_frame->le_diffs.end(),
				[](const QueryRelDiffEntry& a, const QueryRelDiffEntry& b)
				{
					return a.coeff_hash < b.coeff_hash
					    || (a.coeff_hash == b.coeff_hash && a.edge_index < b.edge_index);
				}
			);
			m_frame->lt_diffs.reserve(facts.less_than.size());
			for (std::uint32_t i = 0; i < facts.less_than.size(); ++i)
			{
				const auto& rel = facts.less_than[i];
				if (m_terms.IsAtomicForAffine(rel.first) && m_terms.IsAtomicForAffine(rel.second))
					continue;
				AffineExpression rel_diff =
					NormalizeAffineCached(rel.first, rel.second, facts, cache);
				if (rel_diff.valid && !rel_diff.coefficients.empty())
				{
					const std::uint64_t h = HashAffineCoefficients(rel_diff);
					m_frame->lt_diffs.push_back(QueryRelDiffEntry{h, i, std::move(rel_diff)});
				}
			}
			std::sort(
				m_frame->lt_diffs.begin(),
				m_frame->lt_diffs.end(),
				[](const QueryRelDiffEntry& a, const QueryRelDiffEntry& b)
				{
					return a.coeff_hash < b.coeff_hash
					    || (a.coeff_hash == b.coeff_hash && a.edge_index < b.edge_index);
				}
			);
		}

		bool IRProver::ProvesTermLessEqual(TermId left, TermId right, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return ProvesTermLessEqual(left, right, facts, cache);
		}

		bool IRProver::ProvesTermLessEqual(
			TermId          left,
			TermId          right,
			const Facts&    facts,
			ProofQueryCache& cache
		) const
		{
			RequireQueryInvariant(m_frame->query_generation == cache.generation);
			if (left == InvalidTerm || right == InvalidTerm)
				return false;
			left  = UnwrapValuePreservingConvert(left, facts, cache);
			right = UnwrapValuePreservingConvert(right, facts, cache);
			if (left == right)
				return true;
			bool              rel_hit    = false;
			bool              rel_cached = false;
			const std::size_t cache_index =
				LookupOrInsertRelationCache(left, right, rel_hit, rel_cached);
			if (rel_hit)
				return rel_cached;
			const bool result = [&]()
			{
			if (std::binary_search(
					facts.less_equal.begin(),
					facts.less_equal.end(),
					std::pair<TermId, TermId>{left, right}
				)
			    || std::binary_search(
					   facts.less_than.begin(),
					   facts.less_than.end(),
					   std::pair<TermId, TermId>{left, right}
				   ))
				return true;
			const Term* left_node  = m_terms.Get(left);
			const Term* right_node = m_terms.Get(right);
			if (left_node && right_node
			    && ((left_node->operation == TermOperation::SpecCall
			         && right_node->operation == TermOperation::SpecCall)
			        || (left_node->operation == TermOperation::Element
			            && right_node->operation == TermOperation::Element))
			    && TermsCongruent(left, right, facts, cache, 0))
				return true;
			if (right_node && right_node->operation == TermOperation::Length)
				if (ProvesTermAtMostLength(left, right_node->left, facts, cache))
					return true;
			const Interval left_value  = EvaluateTerm(left, facts, cache);
			const Interval right_value = EvaluateTerm(right, facts, cache);
			if (left_value.known && right_value.known && left_value.upper <= right_value.lower)
				return true;

			auto same_affine_base_le = [](const ProofAffineCacheEntry& a,
			                              const ProofAffineCacheEntry& b,
			                              std::uint64_t                bonus) -> bool
			{
				if (!a.expr.valid || !b.expr.valid || a.coeff_hash != b.coeff_hash
				    || a.expr.coefficients.size() != b.expr.coefficients.size()
				    || !std::equal(
						   a.expr.coefficients.begin(),
						   a.expr.coefficients.end(),
						   b.expr.coefficients.begin()
					   ))
					return false;
				WideSigned rhs = b.expr.constant;
				if (bonus != 0 && !AddWideSigned(rhs, WideSigned{WideUnsigned::From(bonus), false}))
					return false;
				return WideSignedLessEqual(a.expr.constant, rhs);
			};

			struct AffineTerm
			{
				TermId        base   = InvalidTerm;
				int           sign   = 0;
				std::uint64_t offset = 0;
			};
			auto is_wrapping_add_sub = [&](TermId id) -> bool
			{
				const Term* t = m_terms.Get(id);
				return t && t->is_wrapping
				    && (t->operation == TermOperation::Add
				        || t->operation == TermOperation::Subtract);
			};
			auto wrapping_operation_is_exact = [&](const Term& term)
			{
				if (!term.is_wrapping)
					return true;
				const Interval lv = EvaluateTerm(term.left, facts, cache);
				const Interval rv = EvaluateTerm(term.right, facts, cache);
				if (!lv.known || !rv.known)
					return false;
				const VerificationType* type = Type(term.type);
				if (!type)
					return false;
				if (term.operation == TermOperation::Subtract)
				{
					const auto lo = Sub128(lv.lower, rv.upper);
					const auto hi = Sub128(lv.upper, rv.lower);
					return lo && hi && FitsType(*lo, *type) && FitsType(*hi, *type);
				}
				if (term.operation != TermOperation::Add)
					return false;
				const auto lo = Add128(lv.lower, rv.lower);
				const auto hi = Add128(lv.upper, rv.upper);
				return lo && hi && FitsType(*lo, *type) && FitsType(*hi, *type);
			};
			auto split_offset = [&](TermId id)
			{
				id = CanonicalAlias(id, facts);
				AffineTerm res{id, 0, 0};
				const Term* term = m_terms.Get(id);
				if (!term || !wrapping_operation_is_exact(*term)
				    || (term->operation != TermOperation::Add
				        && term->operation != TermOperation::Subtract))
					return res;
				const Term* offset = m_terms.Get(term->right);
				if (!offset || offset->operation != TermOperation::Constant)
					return res;
				res.base            = CanonicalAlias(term->left, facts);
				res.offset          = offset->value;
				const bool positive = (term->operation == TermOperation::Add) != offset->is_negative;
				res.sign            = res.offset == 0 ? 0 : (positive ? 1 : -1);
				return res;
			};
			auto split_same_base_le = [&](TermId        candidate_left,
			                              TermId        candidate_right,
			                              std::uint64_t bonus) -> bool
			{
				const AffineTerm lhs = split_offset(candidate_left);
				const AffineTerm rhs = split_offset(candidate_right);
				if (lhs.base != rhs.base)
					return false;
				if (lhs.sign < rhs.sign)
					return true;
				if (lhs.sign > rhs.sign)
					return false;
				if (bonus == 0)
					return lhs.sign < 0 ? lhs.offset >= rhs.offset : lhs.offset <= rhs.offset;
				if (lhs.sign < 0)
					return rhs.offset <= std::numeric_limits<std::uint64_t>::max() - bonus
					    && lhs.offset >= rhs.offset + bonus;
				return lhs.offset <= std::numeric_limits<std::uint64_t>::max() - bonus
				    && lhs.offset + bonus <= rhs.offset;
			};

			const auto& af_left  = GetTermAffine(left, facts, cache);
			const auto& af_right = GetTermAffine(right, facts, cache);
			if (same_affine_base_le(af_left, af_right, 0))
				return true;
			if ((is_wrapping_add_sub(left) || is_wrapping_add_sub(right))
			    && split_same_base_le(left, right, 0))
				return true;

			EnsureQueryEdgeIndex(facts, cache);

			// Check direct offset shift against matching `facts.less_than` edges in O(log E).
			if (af_left.expr.valid && af_right.expr.valid && !m_frame->lt_entries.empty())
			{
				auto it = std::lower_bound(
					m_frame->lt_entries.begin(),
					m_frame->lt_entries.end(),
					QueryEdgeHashEntry{af_left.coeff_hash, 0u, 0u}
				);
				for (; it != m_frame->lt_entries.end() && it->coeff_hash == af_left.coeff_hash; ++it)
				{
					const auto& relation = facts.less_than[it->edge_index];
					const auto& af_rf    = m_query_affine_pool[it->affine_slot];
					const auto& af_rs    = GetTermAffine(relation.second, facts, cache);
					if (!af_rf.expr.valid || !af_rs.expr.valid
					    || af_rs.coeff_hash != af_right.coeff_hash
					    || af_rf.expr.coefficients.size() != af_left.expr.coefficients.size()
					    || af_rs.expr.coefficients.size() != af_right.expr.coefficients.size()
					    || !std::equal(
							   af_rf.expr.coefficients.begin(),
							   af_rf.expr.coefficients.end(),
							   af_left.expr.coefficients.begin()
						   )
					    || !std::equal(
							   af_rs.expr.coefficients.begin(),
							   af_rs.expr.coefficients.end(),
							   af_right.expr.coefficients.begin()
						   ))
						continue;
					WideSigned left_off  = af_left.expr.constant;
					WideSigned neg_rf    = af_rf.expr.constant;
					neg_rf.negative      = !neg_rf.magnitude.IsZero() && !neg_rf.negative;
					WideSigned right_off = af_right.expr.constant;
					WideSigned neg_rs    = af_rs.expr.constant;
					neg_rs.negative      = !neg_rs.magnitude.IsZero() && !neg_rs.negative;
					if (!AddWideSigned(left_off, neg_rf) || !AddWideSigned(right_off, neg_rs))
						continue;
					if (WideSignedLessEqual(left_off, right_off))
						return true;
					const std::uint64_t gap = CachedStrictGap(it->edge_index, facts, cache);
					if (AddWideSigned(right_off, WideSigned{WideUnsigned::From(gap), false})
					    && WideSignedLessEqual(left_off, right_off))
						return true;
				}
			}

			SmallVector<TermId, 32> pending;
			SmallVector<TermId, 32> visited;
			pending.push_back(left);
			const Term* right_term_ptr = m_terms.Get(right);
			const bool  right_is_spec_or_elem =
				right_term_ptr
				&& (right_term_ptr->operation == TermOperation::SpecCall
				    || right_term_ptr->operation == TermOperation::Element);
			const bool right_is_wrap = is_wrapping_add_sub(right);
			while (!pending.empty() && visited.size() < 64)
			{
				const TermId current = CanonicalAlias(pending.back(), facts);
				pending.pop_back();
				if (std::find(visited.begin(), visited.end(), current) != visited.end())
					continue;
				if (current == right)
					return true;
				const auto& af_cur = GetTermAffine(current, facts, cache);
				if (same_affine_base_le(af_cur, af_right, 0))
					return true;
				const bool cur_is_wrap = is_wrapping_add_sub(current);
				if ((cur_is_wrap || right_is_wrap) && split_same_base_le(current, right, 0))
					return true;
				const Term* cur_node = m_terms.Get(current);
				if (right_is_spec_or_elem && cur_node
				    && cur_node->operation == right_term_ptr->operation
				    && TermsCongruent(current, right, facts, cache, 1))
					return true;
				visited.push_back(current);

				auto push_next = [&](TermId raw_next)
				{
					const TermId next = CanonicalAlias(raw_next, facts);
					if (std::find(visited.begin(), visited.end(), next) == visited.end())
						pending.push_back(next);
				};

				// 1. Indexed `facts.less_equal` edges matching `af_cur.coeff_hash` (ascending edge order).
				if (af_cur.expr.valid && !m_frame->le_entries.empty())
				{
					auto it = std::lower_bound(
						m_frame->le_entries.begin(),
						m_frame->le_entries.end(),
						QueryEdgeHashEntry{af_cur.coeff_hash, 0u, 0u}
					);
					for (; it != m_frame->le_entries.end() && it->coeff_hash == af_cur.coeff_hash;
					     ++it)
					{
						const auto& af_rel = m_query_affine_pool[it->affine_slot];
						if (same_affine_base_le(af_cur, af_rel, 0))
							push_next(facts.less_equal[it->edge_index].second);
					}
				}
				else if (!af_cur.expr.valid)
				{
					for (std::uint32_t idx: m_frame->invalid_le_edges)
						if (CanonicalAlias(facts.less_equal[idx].first, facts) == current)
							push_next(facts.less_equal[idx].second);
				}
				if (cur_node && cur_node->operation == TermOperation::SpecCall
				    && !m_frame->spec_le_edges.empty())
				{
					for (std::uint32_t idx: m_frame->spec_le_edges)
					{
						const auto& rel       = facts.less_equal[idx];
						const Term* rel_first = m_terms.Get(CanonicalAlias(rel.first, facts));
						if (rel_first && rel_first->function == cur_node->function
						    && TermsCongruent(current, rel.first, facts, cache, 1))
							push_next(rel.second);
					}
				}
				if (cur_is_wrap)
				{
					for (const auto& rel: facts.less_equal)
						if (split_same_base_le(current, rel.first, 0))
							push_next(rel.second);
				}
				else if (!m_frame->wrap_le_edges.empty())
				{
					for (std::uint32_t idx: m_frame->wrap_le_edges)
						if (split_same_base_le(current, facts.less_equal[idx].first, 0))
							push_next(facts.less_equal[idx].second);
				}

				// 2. Indexed `facts.less_than` edges matching `af_cur.coeff_hash` (lazy strict_gap!).
				if (af_cur.expr.valid && !m_frame->lt_entries.empty())
				{
					auto it = std::lower_bound(
						m_frame->lt_entries.begin(),
						m_frame->lt_entries.end(),
						QueryEdgeHashEntry{af_cur.coeff_hash, 0u, 0u}
					);
					for (; it != m_frame->lt_entries.end() && it->coeff_hash == af_cur.coeff_hash;
					     ++it)
					{
						const auto& af_rel = m_query_affine_pool[it->affine_slot];
						if (!af_rel.expr.valid
						    || af_cur.expr.coefficients.size() != af_rel.expr.coefficients.size()
						    || !std::equal(
								   af_cur.expr.coefficients.begin(),
								   af_cur.expr.coefficients.end(),
								   af_rel.expr.coefficients.begin()
							   ))
							continue;
						if (WideSignedLessEqual(af_cur.expr.constant, af_rel.expr.constant))
						{
							push_next(facts.less_than[it->edge_index].second);
							continue;
						}
						const std::uint64_t gap = CachedStrictGap(it->edge_index, facts, cache);
						WideSigned          rhs = af_rel.expr.constant;
						if (AddWideSigned(rhs, WideSigned{WideUnsigned::From(gap), false})
						    && WideSignedLessEqual(af_cur.expr.constant, rhs))
							push_next(facts.less_than[it->edge_index].second);
					}
				}
				else if (!af_cur.expr.valid)
				{
					for (std::uint32_t idx: m_frame->invalid_lt_edges)
						if (CanonicalAlias(facts.less_than[idx].first, facts) == current)
							push_next(facts.less_than[idx].second);
				}
				if (cur_is_wrap)
				{
					for (std::uint32_t idx = 0; idx < facts.less_than.size(); ++idx)
					{
						const auto& rel = facts.less_than[idx];
						if (split_same_base_le(current, rel.first, 0)
						    || split_same_base_le(
								   current, rel.first, CachedStrictGap(idx, facts, cache)
							   ))
							push_next(rel.second);
					}
				}
				else if (!m_frame->wrap_lt_edges.empty())
				{
					for (std::uint32_t idx: m_frame->wrap_lt_edges)
					{
						const auto& rel = facts.less_than[idx];
						if (split_same_base_le(current, rel.first, 0)
						    || split_same_base_le(
								   current, rel.first, CachedStrictGap(idx, facts, cache)
							   ))
							push_next(rel.second);
					}
				}
			}
			{
				const Term* l_node = m_terms.Get(left);
				const Term* r_node = m_terms.Get(right);
				if (l_node && r_node && !l_node->is_wrapping && !r_node->is_wrapping
				    && l_node->operation == TermOperation::Add
				    && r_node->operation == TermOperation::Add)
				{
					if ((ProvesTermLessEqual(l_node->left, r_node->left, facts, cache)
					     && ProvesTermLessEqual(l_node->right, r_node->right, facts, cache))
					    || (ProvesTermLessEqual(l_node->left, r_node->right, facts, cache)
					        && ProvesTermLessEqual(l_node->right, r_node->left, facts, cache)))
						return true;
				}
			}
			if (m_frame->has_const_divide_eq || !facts.aliases.Empty()
			    || m_terms.HasConstDivide(left) || m_terms.HasConstDivide(right))
			{
			SmallVector<TermId, 16> left_visited;
			SmallVector<TermId, 16> right_visited;
			const ScaledQuotient left_quotient =
				ParseScaledQuotient(left, facts, left_visited);
			const ScaledQuotient right_quotient =
				ParseScaledQuotient(right, facts, right_visited);
			if (left_quotient.valid && right_quotient.valid
			    && left_quotient.divisor == right_quotient.divisor
			    && left_quotient.scale == right_quotient.scale
			    && left_quotient.scale != 0)
			{
				const std::uint64_t excess = left_quotient.offset > right_quotient.offset
				                               ? left_quotient.offset - right_quotient.offset
				                               : 0;
				const std::uint64_t quotient_gap =
					excess / left_quotient.scale
					+ (excess % left_quotient.scale == 0 ? 0 : 1);
				if (quotient_gap
				    <= std::numeric_limits<std::uint64_t>::max() / left_quotient.divisor)
				{
					const std::uint64_t dividend_gap =
						quotient_gap * left_quotient.divisor;
					TermId required_dividend = left_quotient.dividend;
					if (dividend_gap != 0)
					{
						if (const Term* dividend = m_terms.Get(left_quotient.dividend))
						{
							const Term dividend_copy = *dividend;
							const TermId addition = m_terms.Intern(Term{
								TermOperation::Constant,
								InvalidTerm,
								InvalidTerm,
								dividend_copy.type,
								dividend_copy.function,
								PlaceId::Invalid(),
								dividend_gap,
								false,
							});
							required_dividend = m_terms.Intern(Term{
								TermOperation::Add,
								left_quotient.dividend,
								addition,
								dividend_copy.type,
								dividend_copy.function,
								PlaceId::Invalid(),
								0,
								false,
							});
						}
					}
					if (required_dividend != InvalidTerm
					    && ProvesTermLessEqual(
						   required_dividend,
						   right_quotient.dividend,
						   facts,
						   cache
					   ))
						return true;
				}
			}
			}
			const AffineExpression raw_diff = NormalizeAffineCached(left, right, facts, cache);
			auto match_rel_affine = [&](const AffineExpression& candidate) -> bool
			{
				if (!candidate.valid || candidate.coefficients.empty())
					return false;
				EnsureQueryRelDiffIndex(facts, cache);
				const std::uint64_t h = HashAffineCoefficients(candidate);
				if (!m_frame->le_diffs.empty())
				{
					auto it = std::lower_bound(
						m_frame->le_diffs.begin(),
						m_frame->le_diffs.end(),
						h,
						[](const QueryRelDiffEntry& e, std::uint64_t target)
						{ return e.coeff_hash < target; }
					);
					for (; it != m_frame->le_diffs.end() && it->coeff_hash == h; ++it)
					{
						const AffineExpression& rel_diff = it->diff;
						if (rel_diff.coefficients.size() == candidate.coefficients.size()
						    && std::equal(
								   rel_diff.coefficients.begin(),
								   rel_diff.coefficients.end(),
								   candidate.coefficients.begin()
							   )
						    && WideSignedLessEqual(candidate.constant, rel_diff.constant))
							return true;
					}
				}
				if (!m_frame->lt_diffs.empty())
				{
					auto it = std::lower_bound(
						m_frame->lt_diffs.begin(),
						m_frame->lt_diffs.end(),
						h,
						[](const QueryRelDiffEntry& e, std::uint64_t target)
						{ return e.coeff_hash < target; }
					);
					for (; it != m_frame->lt_diffs.end() && it->coeff_hash == h; ++it)
					{
						const AffineExpression& rel_diff = it->diff;
						if (rel_diff.coefficients.size() != candidate.coefficients.size()
						    || !std::equal(
								   rel_diff.coefficients.begin(),
								   rel_diff.coefficients.end(),
								   candidate.coefficients.begin()
							   ))
							continue;
						WideSigned tightened = rel_diff.constant;
						if (AddWideSigned(tightened, WideSigned{WideUnsigned::From(1), false})
						    && WideSignedLessEqual(candidate.constant, tightened))
							return true;
					}
				}
				return false;
			};
			if (match_rel_affine(raw_diff))
				return true;
			const AffineExpression diff =
				NormalizeAffineWithEqualitiesCached(left, right, facts, cache);
			if (diff.valid)
			{
				if (diff.coefficients.empty()
				    && (diff.constant.negative || diff.constant.magnitude.IsZero()))
					return true;
				if (!diff.coefficients.empty())
				{
					const auto constant_val = WideSignedToInt128(diff.constant);
					if (constant_val)
					{
						Int128 upper   = *constant_val;
						bool   bounded = true;
						for (const AffineCoefficient& coeff: diff.coefficients)
						{
							const Interval iv = EvaluateTerm(coeff.term, facts, cache);
							if (!iv.known)
							{
								bounded = false;
								break;
							}
							const Int128 extreme = coeff.coefficient > 0 ? iv.upper : iv.lower;
							const auto   prod =
								Mul128(static_cast<Int128>(coeff.coefficient), extreme);
							if (!prod)
							{
								bounded = false;
								break;
							}
							const auto sum = Add128(upper, *prod);
							if (!sum)
							{
								bounded = false;
								break;
							}
							upper = *sum;
						}
						if (bounded && upper <= 0)
							return true;
					}
					if (diff.coefficients.size() == 2)
					{
						TermId pos_term = InvalidTerm;
						TermId neg_term = InvalidTerm;
						if (diff.coefficients[0].coefficient == 1
						    && diff.coefficients[1].coefficient == -1)
						{
							pos_term = diff.coefficients[0].term;
							neg_term = diff.coefficients[1].term;
						}
						else if (diff.coefficients[0].coefficient == -1
						         && diff.coefficients[1].coefficient == 1)
						{
							pos_term = diff.coefficients[1].term;
							neg_term = diff.coefficients[0].term;
						}
						if (pos_term != InvalidTerm && neg_term != InvalidTerm
						    && !(pos_term == left && neg_term == right))
						{
							if ((diff.constant.negative || diff.constant.magnitude.IsZero())
							    && ProvesTermLessEqual(pos_term, neg_term, facts, cache))
								return true;
							if (!diff.constant.negative && diff.constant.magnitude.high == 0
							    && diff.constant.magnitude.low == 1
							    && std::binary_search(
									   facts.less_than.begin(),
									   facts.less_than.end(),
									   std::pair<TermId, TermId>{pos_term, neg_term}
								   ))
								return true;
						}
					}
					if (match_rel_affine(diff))
						return true;
				}
			}
			for (TermId node: visited)
			{
				if (node == left)
					continue;
				if (m_terms.IsAtomicForAffine(node) && m_terms.IsAtomicForAffine(right))
					continue;
				const AffineExpression node_diff =
					NormalizeAffineCached(node, right, facts, cache);
				if (!node_diff.valid || node_diff.coefficients.size() != 2
				    || (!node_diff.constant.negative && !node_diff.constant.magnitude.IsZero()))
					continue;
				TermId pos_term = InvalidTerm;
				TermId neg_term = InvalidTerm;
				if (node_diff.coefficients[0].coefficient == 1
				    && node_diff.coefficients[1].coefficient == -1)
				{
					pos_term = node_diff.coefficients[0].term;
					neg_term = node_diff.coefficients[1].term;
				}
				else if (node_diff.coefficients[0].coefficient == -1
				         && node_diff.coefficients[1].coefficient == 1)
				{
					pos_term = node_diff.coefficients[1].term;
					neg_term = node_diff.coefficients[0].term;
				}
				if (pos_term != InvalidTerm && neg_term != InvalidTerm
				    && !(pos_term == node && neg_term == right)
				    && ProvesTermLessEqual(pos_term, neg_term, facts, cache))
					return true;
			}
			return false;
			}();
			RequireQueryInvariant(m_frame->query_generation == cache.generation);
			if (cache_index < m_frame->relations.size())
			{
				m_frame->relations[cache_index].result = result;
				m_frame->relations[cache_index].state  = 2;
			}
			return result;
		}

		bool IRProver::ProvesTermAtMostLength(
			TermId       term,
			TermId       sequence,
			const Facts& facts
		) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return ProvesTermAtMostLength(term, sequence, facts, cache);
		}

		bool IRProver::ProvesTermAtMostLength(
			TermId           term,
			TermId           sequence,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			if (term == InvalidTerm || sequence == InvalidTerm)
				return false;
			term     = CanonicalAlias(term, facts);
			sequence = CanonicalAlias(sequence, facts);
			auto is_sequence_length = [&](TermId candidate)
			{
				const Term* node = m_terms.Get(CanonicalAlias(candidate, facts));
				return node && node->operation == TermOperation::Length
				    && CanonicalAlias(node->left, facts) == sequence;
			};
			if (is_sequence_length(term))
				return true;
			if (const TermId* direct = facts.at_most_length.Get(term))
				if (CanonicalAlias(*direct, facts) == sequence)
					return true;
			if (const TermId* direct = facts.less_than_length.Get(term))
				if (CanonicalAlias(*direct, facts) == sequence)
					return true;
			auto proves_bound = [&](TermId bounded)
			{
				return ProvesTermLessEqualWithoutEvaluation(term, bounded, facts, &cache);
			};
			if (facts.at_most_length.ForEachUntil(
					[&](TermId bounded, TermId length)
					{ return CanonicalAlias(length, facts) == sequence && proves_bound(bounded); }
				))
				return true;
			if (facts.less_than_length.ForEachUntil(
					[&](TermId bounded, TermId length)
					{ return CanonicalAlias(length, facts) == sequence && proves_bound(bounded); }
				))
				return true;
			for (const auto& bound: facts.less_equal)
				if (is_sequence_length(bound.second) && proves_bound(bound.first))
					return true;
			for (const auto& strict: facts.less_than)
				if (is_sequence_length(strict.second) && proves_bound(strict.first))
					return true;
			const Interval term_iv = EvaluateTerm(term, facts, cache);
			if (term_iv.known && term_iv.lower >= 0)
			{
				const Interval len_iv = EvaluateLength(sequence, facts);
				if (len_iv.known && term_iv.upper <= len_iv.lower)
					return true;
				if (const std::uint64_t* min_len = facts.minimum_lengths.Get(sequence))
					if (term_iv.upper <= static_cast<Int128>(*min_len))
						return true;
			}
			return false;
		}

		bool IRProver::ProvesTermLessEqualWithoutEvaluation(
			TermId           left,
			TermId           right,
			const Facts&     facts,
			ProofQueryCache* cache
		) const
		{
			left  = CanonicalAlias(left, facts);
			right = CanonicalAlias(right, facts);
			if (left == right)
				return true;
			if (std::binary_search(
					facts.less_equal.begin(),
					facts.less_equal.end(),
					std::pair<TermId, TermId>{left, right}
				)
			    || std::binary_search(
					   facts.less_than.begin(),
					   facts.less_than.end(),
					   std::pair<TermId, TermId>{left, right}
				   ))
				return true;
			SmallVector<TermId, 32> pending;
			SmallVector<TermId, 32> visited;
			pending.push_back(left);
			while (!pending.empty() && visited.size() < 64)
			{
				const TermId current = CanonicalAlias(pending.back(), facts);
				pending.pop_back();
				if (current == right)
					return true;
				if (std::find(visited.begin(), visited.end(), current) != visited.end())
					continue;
				visited.push_back(current);
				for (auto it = std::lower_bound(
						 facts.less_equal.begin(),
						 facts.less_equal.end(),
						 std::pair<TermId, TermId>{current, InvalidTerm}
					 );
				     it != facts.less_equal.end() && it->first == current;
				     ++it)
					pending.push_back(CanonicalAlias(it->second, facts));
				for (auto it = std::lower_bound(
						 facts.less_than.begin(),
						 facts.less_than.end(),
						 std::pair<TermId, TermId>{current, InvalidTerm}
					 );
				     it != facts.less_than.end() && it->first == current;
				     ++it)
					pending.push_back(CanonicalAlias(it->second, facts));
			}
			const AffineExpression difference =
				cache ? NormalizeAffineWithEqualitiesCached(left, right, facts, *cache)
				      : [&]()
			{
				ProofQueryCache local_cache = BeginProofQuery(facts);
				return NormalizeAffineWithEqualitiesCached(left, right, facts, local_cache);
			}();
			return difference.valid && difference.coefficients.empty()
			    && (difference.constant.negative || difference.constant.magnitude.IsZero());
		}

		bool IRProver::ProvesTermBelowLength(
			TermId       index,
			TermId       sequence,
			const Facts& facts
		) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return ProvesTermBelowLength(index, sequence, facts, cache);
		}

		bool IRProver::ProvesTermBelowLength(
			TermId           index,
			TermId           sequence,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			if (index == InvalidTerm || sequence == InvalidTerm)
				return false;
			index    = CanonicalAlias(index, facts);
			sequence = CanonicalAlias(sequence, facts);
			if (const TermId* direct = facts.less_than_length.Get(index))
				if (CanonicalAlias(*direct, facts) == sequence)
					return true;
			if (facts.less_than_length.ForEachUntil(
					[&](TermId bounded, TermId length)
					{
						return CanonicalAlias(length, facts) == sequence
						    && ProvesTermLessEqual(index, bounded, facts, cache);
					}
				))
				return true;
			if (!facts.at_most_length.Empty())
			{
				SmallVector<TermId, 8> matching_bounds;
				facts.at_most_length.ForEach(
					[&](TermId bounded, TermId length)
					{
						if (CanonicalAlias(length, facts) == sequence)
							matching_bounds.push_back(bounded);
					}
				);
				if (!matching_bounds.empty())
				{
					if (const Term* index_term = m_terms.Get(index))
					{
						const Term   index_copy = *index_term;
						const TermId one        = m_terms.Intern(Term{
                            TermOperation::Constant,
                            InvalidTerm,
                            InvalidTerm,
                            index_copy.type,
                            index_copy.function,
                            PlaceId::Invalid(),
                            1,
                            false,
                        });
						const TermId successor  = m_terms.Intern(Term{
                            TermOperation::Add,
                            index,
                            one,
                            index_copy.type,
                            index_copy.function,
                            PlaceId::Invalid(),
                            0,
                            false,
                        });
						for (TermId bounded: matching_bounds)
							if (ProvesTermLessEqual(successor, bounded, facts, cache))
								return true;
					}
				}
			}
			auto is_sequence_length = [&](TermId term_id)
			{
				const Term* term = m_terms.Get(CanonicalAlias(term_id, facts));
				while (term && term->operation == TermOperation::Convert && !term->is_wrapping)
				{
					const VerificationType* dst_ty = Type(term->type);
					const VerificationType* src_ty = Type(term->left);
					if (!dst_ty || !src_ty
					    || (dst_ty->kind != VerificationTypeKind::Integer
					        && dst_ty->kind != VerificationTypeKind::Enum)
					    || (src_ty->kind != VerificationTypeKind::Integer
					        && src_ty->kind != VerificationTypeKind::Enum))
						break;
					term = m_terms.Get(CanonicalAlias(term->left, facts));
				}
				return term && term->operation == TermOperation::Length
				    && CanonicalAlias(term->left, facts) == sequence;
			};
			for (const auto& strict: facts.less_than)
			{
				if (is_sequence_length(strict.second))
				{
					const AffineExpression offset =
						NormalizeAffineWithEqualitiesCached(index, strict.first, facts, cache);
					if (offset.valid && offset.coefficients.empty() && !offset.constant.negative
					    && offset.constant.magnitude.high == 0)
					{
						const Congruence lower = EvaluateCongruence(strict.first, facts, &cache);
						const Congruence upper = EvaluateCongruence(strict.second, facts, &cache);
						const std::uint64_t gap = CommonCongruenceGap(lower, upper);
						if (gap > 1 && offset.constant.magnitude.low < gap)
							return true;
					}
				}
				if (!ProvesTermLessEqualWithoutEvaluation(index, strict.first, facts, &cache))
					continue;
				if (ProvesTermAtMostLength(strict.second, sequence, facts, cache))
					return true;
				if (is_sequence_length(strict.second))
					return true;
				for (const auto& bound: facts.less_equal)
					if (is_sequence_length(bound.second)
					    && ProvesTermLessEqualWithoutEvaluation(
						   strict.second,
						   bound.first,
						   facts,
						   &cache
					   ))
						return true;
			}
			const Interval index_value = EvaluateTerm(index, facts, cache);
			const Interval length      = EvaluateLength(sequence, facts);
			if (index_value.known && index_value.lower >= 0 && length.known
			    && index_value.upper < length.lower)
				return true;
			if (const TermId* length_source = facts.length_sources.Get(sequence))
			{
				const VerificationType* idx_type = Type(index);
				const bool              nonneg =
					(index_value.known && index_value.lower >= 0)
					|| (idx_type && idx_type->kind == VerificationTypeKind::Integer
					    && !idx_type->is_signed);
				if (nonneg && ProveStrictLess(index, *length_source, facts, cache))
					return true;
			}
			const std::uint64_t* minimum = facts.minimum_lengths.Get(sequence);
			return index_value.known && index_value.lower >= 0 && minimum
			    && index_value.upper < static_cast<Int128>(*minimum);
		}

		bool IRProver::IsKnownNotEqualConst(
			TermId       term,
			Int128       value,
			const Facts& facts
		) const
		{
			term = CanonicalAlias(term, facts);
			const Interval interval = EvaluateTerm(term, facts);
			if (interval.known && (interval.upper < value || interval.lower > value))
				return true;
			return std::binary_search(
				facts.not_equal_const.begin(),
				facts.not_equal_const.end(),
				std::pair<TermId, Int128>{term, value}
			);
		}

		bool IRProver::IsKnownNonzero(
			TermId           term,
			const Facts&     facts,
			ProofQueryCache* cache
		) const
		{
			term = CanonicalAlias(term, facts);
			const Interval value = cache != nullptr ? EvaluateTerm(term, facts, *cache)
			                                        : EvaluateTerm(term, facts);
			if ((value.known && (value.lower > 0 || value.upper < 0))
			    || std::binary_search(facts.nonzero.begin(), facts.nonzero.end(), term)
			    || std::binary_search(
				   facts.not_equal_const.begin(),
				   facts.not_equal_const.end(),
				   std::pair<TermId, Int128>{term, Int128{0}}
			   ))
				return true;
			const Term* node = m_terms.Get(term);
			if (node && node->operation == TermOperation::Negate)
				return IsKnownNonzero(node->left, facts, cache);
			if (node && node->operation == TermOperation::Subtract)
			{
				auto proves_le = [&](TermId l, TermId r)
				{
					return cache != nullptr ? ProvesTermLessEqual(l, r, facts, *cache)
					                        : ProvesTermLessEqual(l, r, facts);
				};
				for (const auto& relation: facts.less_than)
					if ((proves_le(node->right, relation.first)
					     && proves_le(relation.second, node->left))
					    || (proves_le(node->left, relation.first)
					        && proves_le(relation.second, node->right)))
						return true;
			}
			return false;
		}

		bool IRProver::ContainsFloatPredicate(TermId term_id, int depth) const
		{
			if (term_id == InvalidTerm || depth > 8)
				return false;
			const Term* term = m_terms.Get(term_id);
			if (!term)
				return false;
			switch (term->operation)
			{
				case TermOperation::FloatIsFinite:
				case TermOperation::FloatEqual:
				case TermOperation::FloatNotEqual:
				case TermOperation::FloatLess:
				case TermOperation::FloatLessEqual:
				case TermOperation::FloatGreater:
				case TermOperation::FloatGreaterEqual: return true;
				case TermOperation::LogicalNot:
					return ContainsFloatPredicate(term->left, depth + 1);
				case TermOperation::LogicalAnd:
				case TermOperation::LogicalOr:
					return ContainsFloatPredicate(term->left, depth + 1)
					    || ContainsFloatPredicate(term->right, depth + 1);
				default: return false;
			}
		}

		FloatRange IRProver::EvaluateFloatTerm(
			TermId       term_id,
			const Facts& facts,
			int          depth
		) const
		{
			if (term_id == InvalidTerm || depth > 16)
				return FloatRange::Unknown();
			term_id = CanonicalAlias(term_id, facts);
			FloatRange result;
			if (const FloatRange* known = facts.float_ranges.Get(term_id))
				result = *known;
			if (result.empty)
				return result;
			if (const TermId* source = facts.value_sources.Get(term_id))
				if (*source != term_id)
					result = IntersectFloatRanges(
						result,
						EvaluateFloatTerm(*source, facts, depth + 1)
					);
			const Term* term = m_terms.Get(term_id);
			if (!term)
				return result;
			const VerificationType* type = Type(term->type);
			const std::uint32_t     bw   = (type && type->kind == VerificationTypeKind::Float)
			                                 ? type->bit_width
			                                 : 64;

			FloatRange computed;
			switch (term->operation)
			{
				case TermOperation::FloatConstant:
					if (!term->is_negative)
					{
						const double v = DecodeFloatBits(term->value);
						if (std::isfinite(v))
						{
							if (bw == 128 && term->is_wrapping)
							{
								// Non-exact binary128 literal (e.g. `1e-400`, `1.00000000000000000001`):
								// unconditionally enclose in `[nextafter(v, -inf), nextafter(v, +inf)]`
								// so double rounding never collapses a distinct quad value to an integer.
								const double lo =
									std::nextafter(v, -std::numeric_limits<double>::infinity());
								const double hi =
									std::nextafter(v, std::numeric_limits<double>::infinity());
								if (std::isfinite(lo) && std::isfinite(hi))
									computed = FloatRange{false, true, true, true, true, lo, hi};
							}
							else
								computed = QuantizeFloatInterval(v, v, bw);
						}
						else
							computed = FloatRange::Exact(v);
					}
					break;
				case TermOperation::FloatConvert:
					{
						const VerificationType* src_type = Type(term->left);
						if (!src_type)
							break;
						if (src_type->kind == VerificationTypeKind::Integer
						    || src_type->kind == VerificationTypeKind::Bool
						    || src_type->kind == VerificationTypeKind::Enum)
						{
							const Interval iv = EvaluateTerm(term->left, facts);
							if (!iv.known)
								break;
							constexpr Int128 kExactF64 = Int128{1} << 53;
							double           lo        = static_cast<double>(iv.lower);
							if (iv.lower < -kExactF64 || iv.lower > kExactF64)
								lo = std::nextafter(lo, -std::numeric_limits<double>::infinity());
							double hi = static_cast<double>(iv.upper);
							if (iv.upper < -kExactF64 || iv.upper > kExactF64)
								hi = std::nextafter(hi, std::numeric_limits<double>::infinity());
							computed = QuantizeFloatInterval(lo, hi, bw);
						}
						else if (src_type->kind == VerificationTypeKind::Float)
						{
							const FloatRange src = EvaluateFloatTerm(term->left, facts, depth + 1);
							if (src.empty)
								return FloatRange::Empty();
							if (bw >= src_type->bit_width)
								computed = src;
							else if (src.has_lower && src.has_upper)
								computed = QuantizeFloatInterval(src.lower, src.upper, bw);
							else if (src.not_nan)
								computed.not_nan = true;
						}
						break;
					}
				case TermOperation::FloatNegate:
					{
						const FloatRange a = EvaluateFloatTerm(term->left, facts, depth + 1);
						if (a.empty)
							return FloatRange::Empty();
						computed.not_nan = a.not_nan;
						computed.finite  = a.finite;
						if (a.has_upper)
						{
							computed.has_lower = true;
							computed.lower     = -a.upper;
						}
						if (a.has_lower)
						{
							computed.has_upper = true;
							computed.upper     = -a.lower;
						}
						break;
					}
				case TermOperation::FloatTrunc:
				case TermOperation::FloatFloor:
				case TermOperation::FloatCeil:
				case TermOperation::FloatRound:
					{
						const FloatRange a = EvaluateFloatTerm(term->left, facts, depth + 1);
						if (a.empty)
							return FloatRange::Empty();
						auto round_val = [&](double v)
						{
							switch (term->operation)
							{
								case TermOperation::FloatTrunc: return std::trunc(v);
								case TermOperation::FloatFloor: return std::floor(v);
								case TermOperation::FloatCeil: return std::ceil(v);
								case TermOperation::FloatRound: return std::round(v);
								default: return v;
							}
						};
						computed.not_nan = a.not_nan;
						computed.finite  = a.finite;
						if (a.has_lower)
						{
							computed.has_lower = true;
							computed.lower     = round_val(a.lower);
						}
						if (a.has_upper)
						{
							computed.has_upper = true;
							computed.upper     = round_val(a.upper);
						}
						break;
					}
				case TermOperation::FloatAdd:
				case TermOperation::FloatSubtract:
				case TermOperation::FloatMultiply:
				case TermOperation::FloatDivide:
					{
						const FloatRange a = EvaluateFloatTerm(term->left, facts, depth + 1);
						const FloatRange b = EvaluateFloatTerm(term->right, facts, depth + 1);
						if (a.empty || b.empty)
							return FloatRange::Empty();
						if (!a.has_lower || !a.has_upper || !b.has_lower || !b.has_upper)
							break;
						if (term->operation == TermOperation::FloatDivide
						    && !(b.lower > 0.0 || b.upper < 0.0))
							break;
						if (bw == 32)
						{
							const FloatRange qa = QuantizeFloatInterval(a.lower, a.upper, 32);
							const FloatRange qb = QuantizeFloatInterval(b.lower, b.upper, 32);
							if (!qa.has_lower || !qa.has_upper || !qb.has_lower || !qb.has_upper)
								break;
							const float al = static_cast<float>(qa.lower);
							const float au = static_cast<float>(qa.upper);
							const float bl = static_cast<float>(qb.lower);
							const float bu = static_cast<float>(qb.upper);
							if (term->operation == TermOperation::FloatDivide
							    && !(bl > 0.0f || bu < 0.0f))
								break;
							float lo = 0.0f;
							float hi = 0.0f;
							if (term->operation == TermOperation::FloatAdd)
							{
								lo = al + bl;
								hi = au + bu;
							}
							else if (term->operation == TermOperation::FloatSubtract)
							{
								lo = al - bu;
								hi = au - bl;
							}
							else if (term->operation == TermOperation::FloatMultiply)
							{
								const float c1 = al * bl;
								const float c2 = al * bu;
								const float c3 = au * bl;
								const float c4 = au * bu;
								lo             = std::min({c1, c2, c3, c4});
								hi             = std::max({c1, c2, c3, c4});
							}
							else
							{
								const float c1 = al / bl;
								const float c2 = al / bu;
								const float c3 = au / bl;
								const float c4 = au / bu;
								lo             = std::min({c1, c2, c3, c4});
								hi             = std::max({c1, c2, c3, c4});
							}
							if (std::isfinite(lo) && std::isfinite(hi))
								computed = FloatRange{
									false,
									true,
									true,
									true,
									true,
									static_cast<double>(lo),
									static_cast<double>(hi),
								};
						}
						else
						{
							double lo = 0.0;
							double hi = 0.0;
							if (term->operation == TermOperation::FloatAdd)
							{
								lo = a.lower + b.lower;
								hi = a.upper + b.upper;
							}
							else if (term->operation == TermOperation::FloatSubtract)
							{
								lo = a.lower - b.upper;
								hi = a.upper - b.lower;
							}
							else if (term->operation == TermOperation::FloatMultiply)
							{
								const double c1 = a.lower * b.lower;
								const double c2 = a.lower * b.upper;
								const double c3 = a.upper * b.lower;
								const double c4 = a.upper * b.upper;
								lo              = std::min({c1, c2, c3, c4});
								hi              = std::max({c1, c2, c3, c4});
							}
							else
							{
								const double c1 = a.lower / b.lower;
								const double c2 = a.lower / b.upper;
								const double c3 = a.upper / b.lower;
								const double c4 = a.upper / b.upper;
								lo              = std::min({c1, c2, c3, c4});
								hi              = std::max({c1, c2, c3, c4});
							}
							if (bw == 128)
							{
								auto f64_exact_int = [](double v)
								{
									return std::isfinite(v) && v == std::trunc(v)
									    && std::fabs(v) <= 9007199254740992.0;
								};
								const bool inputs_exact_int =
									a.lower == a.upper && b.lower == b.upper
									&& f64_exact_int(a.lower) && f64_exact_int(b.lower);
								bool result_exact_int = false;
								if (inputs_exact_int && f64_exact_int(lo) && lo == hi)
								{
									if (term->operation == TermOperation::FloatAdd)
										result_exact_int =
											std::fabs(a.lower) + std::fabs(b.lower)
												<= 9007199254740992.0
											&& (lo - a.lower == b.lower)
											&& (lo - b.lower == a.lower);
									else if (term->operation == TermOperation::FloatSubtract)
										result_exact_int =
											std::fabs(a.lower) + std::fabs(b.lower)
												<= 9007199254740992.0
											&& (lo + b.lower == a.lower)
											&& (a.lower - lo == b.lower);
									else if (term->operation == TermOperation::FloatMultiply)
										result_exact_int =
											std::fabs(a.lower) <= 67108864.0
											&& std::fabs(b.lower) <= 67108864.0;
									else if (term->operation == TermOperation::FloatDivide)
										result_exact_int = (b.lower != 0.0)
										                && (lo * b.lower == a.lower);
								}
								if (result_exact_int)
									computed = FloatRange{false, true, true, true, true, lo, hi};
								else if (std::isfinite(lo) && std::isfinite(hi))
								{
									const double wlo =
										std::nextafter(lo, -std::numeric_limits<double>::infinity());
									const double whi =
										std::nextafter(hi, std::numeric_limits<double>::infinity());
									if (std::isfinite(wlo) && std::isfinite(whi))
										computed = FloatRange{false, true, true, true, true, wlo, whi};
								}
							}
							else
								computed = QuantizeFloatInterval(lo, hi, bw);
						}
						break;
					}
				case TermOperation::Conditional:
					{
						const Term* choice = m_terms.Get(term->right);
						if (!choice || choice->operation != TermOperation::Choice)
							break;
						if (ProveCondition(term->left, facts))
							computed = EvaluateFloatTerm(choice->left, facts, depth + 1);
						else if (ProveConditionFalse(term->left, facts))
							computed = EvaluateFloatTerm(choice->right, facts, depth + 1);
						else if (depth < 4)
						{
							Facts then_facts = facts;
							RefineTrue(term->left, then_facts);
							Facts else_facts = facts;
							RefineFalse(term->left, else_facts);
							const FloatRange then_range =
								EvaluateFloatTerm(choice->left, then_facts, depth + 1);
							const FloatRange else_range =
								EvaluateFloatTerm(choice->right, else_facts, depth + 1);
							computed = JoinFloatRanges(then_range, else_range);
						}
						else
						{
							const FloatRange left_range =
								EvaluateFloatTerm(choice->left, facts, depth + 1);
							const FloatRange right_range =
								EvaluateFloatTerm(choice->right, facts, depth + 1);
							computed = JoinFloatRanges(left_range, right_range);
						}
						break;
					}
				default: break;
			}
			return IntersectFloatRanges(result, computed);
		}

		std::optional<bool> IRProver::EvaluateFloatPredicate(
			const Term&  term,
			const Facts& facts
		) const
		{
			if (term.operation == TermOperation::FloatIsFinite)
			{
				const FloatRange fr = EvaluateFloatTerm(term.left, facts);
				if (fr.finite)
					return true;
				return std::nullopt;
			}
			const TermId     lhs = CanonicalAlias(term.left, facts);
			const TermId     rhs = CanonicalAlias(term.right, facts);
			const FloatRange l   = EvaluateFloatTerm(lhs, facts);
			const FloatRange r   = EvaluateFloatTerm(rhs, facts);
			if (l.empty || r.empty)
				return true;
			switch (term.operation)
			{
				case TermOperation::FloatLess:
					if (l.has_upper && r.has_lower && l.upper < r.lower)
						return true;
					if (l.has_lower && r.has_upper && l.lower >= r.upper)
						return false;
					if (lhs == rhs)
						return false;
					return std::nullopt;
				case TermOperation::FloatLessEqual:
					if (l.has_upper && r.has_lower && l.upper <= r.lower)
						return true;
					if (lhs == rhs && l.not_nan)
						return true;
					if (l.has_lower && r.has_upper && l.lower > r.upper)
						return false;
					return std::nullopt;
				case TermOperation::FloatGreater:
					if (l.has_lower && r.has_upper && l.lower > r.upper)
						return true;
					if (l.has_upper && r.has_lower && l.upper <= r.lower)
						return false;
					if (lhs == rhs)
						return false;
					return std::nullopt;
				case TermOperation::FloatGreaterEqual:
					if (l.has_lower && r.has_upper && l.lower >= r.upper)
						return true;
					if (lhs == rhs && l.not_nan)
						return true;
					if (l.has_upper && r.has_lower && l.upper < r.lower)
						return false;
					return std::nullopt;
				case TermOperation::FloatEqual:
					if (l.IsExact() && r.IsExact() && l.lower == r.lower)
						return true;
					if (lhs == rhs && l.not_nan)
						return true;
					if ((l.has_upper && r.has_lower && l.upper < r.lower)
					    || (l.has_lower && r.has_upper && l.lower > r.upper))
						return false;
					return std::nullopt;
				case TermOperation::FloatNotEqual:
					if ((l.has_upper && r.has_lower && l.upper < r.lower)
					    || (l.has_lower && r.has_upper && l.lower > r.upper))
						return true;
					if (l.IsExact() && r.IsExact() && l.lower == r.lower)
						return false;
					if (lhs == rhs && l.not_nan)
						return false;
					return std::nullopt;
				default: return std::nullopt;
			}
		}

		void IRProver::RefineFloatPredicate(
			const Term& term,
			bool        truth,
			Facts&      facts
		) const
		{
			auto store_range = [&](TermId id, const FloatRange& delta)
			{
				if (!delta.Known())
					return;
				id = CanonicalAlias(id, facts);
				const Term* node = m_terms.Get(id);
				if (!node
				    || (node->operation != TermOperation::Place
				        && node->operation != TermOperation::Opaque))
					return;
				const FloatRange* existing = facts.float_ranges.Get(id);
				const FloatRange  merged =
					existing ? IntersectFloatRanges(*existing, delta) : delta;
				if (merged.Known())
					facts.float_ranges.Set(id, merged);
			};

			if (term.operation == TermOperation::FloatIsFinite)
			{
				if (truth)
				{
					FloatRange fin;
					fin.not_nan = true;
					fin.finite  = true;
					store_range(term.left, fin);
				}
				return;
			}

			const TermId     lhs = CanonicalAlias(term.left, facts);
			const TermId     rhs = CanonicalAlias(term.right, facts);
			const FloatRange l   = EvaluateFloatTerm(lhs, facts);
			const FloatRange r   = EvaluateFloatTerm(rhs, facts);

			const VerificationType* ltype = Type(lhs);
			const VerificationType* rtype = Type(rhs);
			const std::uint32_t     lbw   = (ltype && ltype->kind == VerificationTypeKind::Float)
			                                  ? ltype->bit_width
			                                  : 64;
			const std::uint32_t     rbw   = (rtype && rtype->kind == VerificationTypeKind::Float)
			                                  ? rtype->bit_width
			                                  : 64;

			TermOperation eff = term.operation;
			if (!truth)
			{
				// In IEEE-754, `!(x != y)` is identically `x == y` (both non-NaN and equal).
				// For `<, <=, >, >=`, negation only implies the inverted order when BOTH
				// operands are already known non-NaN; otherwise NaN makes the comparison false.
				if (term.operation == TermOperation::FloatNotEqual)
					eff = TermOperation::FloatEqual;
				else if (term.operation == TermOperation::FloatEqual)
					eff = TermOperation::FloatNotEqual;
				else
				{
					if (!l.not_nan || !r.not_nan)
						return;
					switch (term.operation)
					{
						case TermOperation::FloatLess: eff = TermOperation::FloatGreaterEqual; break;
						case TermOperation::FloatLessEqual: eff = TermOperation::FloatGreater; break;
						case TermOperation::FloatGreater: eff = TermOperation::FloatLessEqual; break;
						case TermOperation::FloatGreaterEqual: eff = TermOperation::FloatLess; break;
						default: return;
					}
				}
			}

			auto apply_le = [&](TermId a_id, const FloatRange& a, std::uint32_t abw,
			                    TermId b_id, const FloatRange& b, std::uint32_t bbw,
			                    bool strict)
			{
				FloatRange da;
				da.not_nan = true;
				if (b.has_upper)
				{
					const double bound = strict ? StepFloatDown(b.upper, abw) : b.upper;
					if (std::isfinite(bound))
					{
						da.has_upper = true;
						da.upper     = bound;
					}
				}
				store_range(a_id, da);

				FloatRange db;
				db.not_nan = true;
				if (a.has_lower)
				{
					const double bound = strict ? StepFloatUp(a.lower, bbw) : a.lower;
					if (std::isfinite(bound))
					{
						db.has_lower = true;
						db.lower     = bound;
					}
				}
				store_range(b_id, db);
			};

			switch (eff)
			{
				case TermOperation::FloatLess:
					apply_le(lhs, l, lbw, rhs, r, rbw, true);
					break;
				case TermOperation::FloatLessEqual:
					apply_le(lhs, l, lbw, rhs, r, rbw, false);
					break;
				case TermOperation::FloatGreater:
					apply_le(rhs, r, rbw, lhs, l, lbw, true);
					break;
				case TermOperation::FloatGreaterEqual:
					apply_le(rhs, r, rbw, lhs, l, lbw, false);
					break;
				case TermOperation::FloatEqual:
					{
						FloatRange merged = IntersectFloatRanges(l, r);
						merged.not_nan    = true;
						store_range(lhs, merged);
						store_range(rhs, merged);
						break;
					}
				case TermOperation::FloatNotEqual:
					{
						if (l.not_nan && r.IsExact())
						{
							FloatRange da;
							if (l.has_lower && l.lower == r.lower)
							{
								const double b = StepFloatUp(r.lower, lbw);
								if (std::isfinite(b))
								{
									da.not_nan   = true;
									da.has_lower = true;
									da.lower     = b;
								}
							}
							if (l.has_upper && l.upper == r.upper)
							{
								const double b = StepFloatDown(r.upper, lbw);
								if (std::isfinite(b))
								{
									da.not_nan   = true;
									da.has_upper = true;
									da.upper     = b;
								}
							}
							store_range(lhs, da);
						}
						if (r.not_nan && l.IsExact())
						{
							FloatRange db;
							if (r.has_lower && r.lower == l.lower)
							{
								const double b = StepFloatUp(l.lower, rbw);
								if (std::isfinite(b))
								{
									db.not_nan   = true;
									db.has_lower = true;
									db.lower     = b;
								}
							}
							if (r.has_upper && r.upper == l.upper)
							{
								const double b = StepFloatDown(l.upper, rbw);
								if (std::isfinite(b))
								{
									db.not_nan   = true;
									db.has_upper = true;
									db.upper     = b;
								}
							}
							store_range(rhs, db);
						}
						break;
					}
				default: break;
			}
		}

		bool IRProver::ProveCondition(TermId condition, const Facts& facts) const
		{
			const Term* term = m_terms.Get(condition);
			if (!term)
				return false;
			if (term->operation == TermOperation::FloatIsFinite
			    || term->operation == TermOperation::FloatEqual
			    || term->operation == TermOperation::FloatNotEqual
			    || term->operation == TermOperation::FloatLess
			    || term->operation == TermOperation::FloatLessEqual
			    || term->operation == TermOperation::FloatGreater
			    || term->operation == TermOperation::FloatGreaterEqual)
			{
				const auto pred = EvaluateFloatPredicate(*term, facts);
				if (pred.has_value() && *pred)
					return true;
				return IsContradictory(facts);
			}
			if (term->operation == TermOperation::Forall)
				return ProveForall(*term, facts);
			if (term->operation == TermOperation::SpecCall)
			{
				const Interval value = EvaluateTerm(condition, facts);
				if (value.known && value.lower == 1 && value.upper == 1)
					return true;
				if (m_unfold_depth == 0)
				{
					const TermId unfolded = UnfoldSpecTerm(condition, facts);
					if (unfolded != InvalidTerm && unfolded != condition)
						return ProveCondition(unfolded, facts);
				}
				return IsContradictory(facts);
			}
			if (term->operation == TermOperation::LogicalAnd)
			{
				if (!ProveCondition(term->left, facts))
					return false;
				if (ProveCondition(term->right, facts))
					return true;
				if (m_unfold_depth > 0)
					return false;
				Facts right_facts = facts;
				RefineTrue(term->left, right_facts);
				return ProveCondition(term->right, right_facts);
			}
			if (term->operation == TermOperation::LogicalOr)
			{
				if (ProveCondition(term->left, facts) || ProveCondition(term->right, facts))
					return true;
				if (m_unfold_depth > 0)
					return false;
				Facts right_facts = facts;
				RefineFalse(term->left, right_facts);
				return ProveCondition(term->right, right_facts);
			}
			if (term->operation == TermOperation::LogicalNot)
				return ProveConditionFalse(term->left, facts) || IsContradictory(facts);
			auto check_cmp = [&](TermOperation op, TermId lhs, TermId rhs) -> bool
			{
				if (op == TermOperation::NotEqual)
				{
					const Interval right_val = EvaluateTerm(rhs, facts);
					if (right_val.known && right_val.lower == right_val.upper)
					{
						if (right_val.lower == 0 && IsKnownNonzero(lhs, facts))
							return true;
						if (IsKnownNotEqualConst(lhs, right_val.lower, facts))
							return true;
					}
					const Interval left_val = EvaluateTerm(lhs, facts);
					if (left_val.known && left_val.lower == left_val.upper)
					{
						if (left_val.lower == 0 && IsKnownNonzero(rhs, facts))
							return true;
						if (IsKnownNotEqualConst(rhs, left_val.lower, facts))
							return true;
					}
					if (ProveStrictLess(lhs, rhs, facts) || ProveStrictLess(rhs, lhs, facts))
						return true;
					const TermId cl = CanonicalAlias(lhs, facts);
					const TermId cr = CanonicalAlias(rhs, facts);
					return std::binary_search(
						       facts.not_equal.begin(),
						       facts.not_equal.end(),
						       std::pair<TermId, TermId>{cl, cr}
					       )
					    || std::binary_search(
						       facts.not_equal.begin(),
						       facts.not_equal.end(),
						       std::pair<TermId, TermId>{cr, cl}
					       );
				}
				if (op == TermOperation::LessEqual)
					return ProvesTermLessEqual(lhs, rhs, facts);
				if (op == TermOperation::GreaterEqual)
					return ProvesTermLessEqual(rhs, lhs, facts);
				if (op == TermOperation::Less)
					return ProveStrictLess(lhs, rhs, facts);
				if (op == TermOperation::Greater)
					return ProveStrictLess(rhs, lhs, facts);
				if (op == TermOperation::Equal)
					return (ProvesTermLessEqual(lhs, rhs, facts)
					        && ProvesTermLessEqual(rhs, lhs, facts))
					    || TermsCongruent(lhs, rhs, facts);
				return false;
			};
			if (term->operation == TermOperation::NotEqual
			    || term->operation == TermOperation::LessEqual
			    || term->operation == TermOperation::GreaterEqual
			    || term->operation == TermOperation::Less
			    || term->operation == TermOperation::Greater
			    || term->operation == TermOperation::Equal)
			{
				const TermOperation op  = term->operation;
				const TermId        lhs = term->left;
				const TermId        rhs = term->right;
				if (check_cmp(op, lhs, rhs))
					return true;
				if (m_unfold_depth == 0)
				{
					const TermId sl = SimplifyTerm(lhs, facts);
					const TermId sr = SimplifyTerm(rhs, facts);
					if ((sl != InvalidTerm && sl != lhs) || (sr != InvalidTerm && sr != rhs))
					{
						const TermId nl = sl != InvalidTerm ? sl : lhs;
						const TermId nr = sr != InvalidTerm ? sr : rhs;
						if (check_cmp(op, nl, nr))
							return true;
						if (nl != lhs && check_cmp(op, nl, rhs))
							return true;
						if (nr != rhs && check_cmp(op, lhs, nr))
							return true;
					}
				}
			}
			const Interval value = EvaluateTerm(condition, facts);
			if (value.known && value.lower == 1 && value.upper == 1)
				return true;
			return IsContradictory(facts);
		}

		TermId IRProver::UnwrapValuePreservingConvert(TermId term, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return UnwrapValuePreservingConvert(term, facts, cache);
		}

		TermId IRProver::UnwrapValuePreservingConvert(
			TermId           term,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			for (int depth = 0; depth < 4; ++depth)
			{
				term             = CanonicalAlias(term, facts);
				const Term* node = m_terms.Get(term);
				if (!node || node->operation != TermOperation::Convert)
					break;
				const VerificationType* target_type = Type(node->type);
				if (!target_type || target_type->kind != VerificationTypeKind::Integer)
					break;
				const Interval inner_iv = EvaluateTerm(node->left, facts, cache);
				if (!inner_iv.known || !FitsType(inner_iv.lower, *target_type)
				    || !FitsType(inner_iv.upper, *target_type))
					break;
				term = node->left;
			}
			return CanonicalAlias(term, facts);
		}

		bool IRProver::ProveStrictLess(TermId left, TermId right, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return ProveStrictLess(left, right, facts, cache);
		}

		bool IRProver::ProveStrictLess(
			TermId           left,
			TermId           right,
			const Facts&     facts,
			ProofQueryCache& cache
		) const
		{
			left  = UnwrapValuePreservingConvert(left, facts, cache);
			right = UnwrapValuePreservingConvert(right, facts, cache);
			if (left == InvalidTerm || right == InvalidTerm || left == right)
				return false;
			const Interval left_iv  = EvaluateTerm(left, facts, cache);
			const Interval right_iv = EvaluateTerm(right, facts, cache);
			if (left_iv.known && right_iv.known && left_iv.upper < right_iv.lower)
				return true;
			if (std::binary_search(
					facts.less_than.begin(),
					facts.less_than.end(),
					std::pair<TermId, TermId>{left, right}
				))
				return true;
			const Term* right_node = m_terms.Get(right);
			if (right_node && right_node->operation == TermOperation::Length)
				if (ProvesTermBelowLength(left, right_node->left, facts, cache))
					return true;
			auto match_strict_affine = [&](const AffineExpression& candidate) -> bool
			{
				if (!candidate.valid || candidate.coefficients.empty())
					return false;
				EnsureQueryRelDiffIndex(facts, cache);
				const std::uint64_t h = HashAffineCoefficients(candidate);
				if (!m_frame->lt_diffs.empty())
				{
					auto it = std::lower_bound(
						m_frame->lt_diffs.begin(),
						m_frame->lt_diffs.end(),
						h,
						[](const QueryRelDiffEntry& e, std::uint64_t target)
						{ return e.coeff_hash < target; }
					);
					for (; it != m_frame->lt_diffs.end() && it->coeff_hash == h; ++it)
					{
						const AffineExpression& rel_diff = it->diff;
						if (rel_diff.coefficients.size() == candidate.coefficients.size()
						    && std::equal(
								   rel_diff.coefficients.begin(),
								   rel_diff.coefficients.end(),
								   candidate.coefficients.begin()
							   )
						    && WideSignedLessEqual(candidate.constant, rel_diff.constant))
							return true;
					}
				}
				if (!m_frame->le_diffs.empty())
				{
					auto it = std::lower_bound(
						m_frame->le_diffs.begin(),
						m_frame->le_diffs.end(),
						h,
						[](const QueryRelDiffEntry& e, std::uint64_t target)
						{ return e.coeff_hash < target; }
					);
					for (; it != m_frame->le_diffs.end() && it->coeff_hash == h; ++it)
					{
						const AffineExpression& rel_diff = it->diff;
						if (rel_diff.coefficients.size() != candidate.coefficients.size()
						    || !std::equal(
								   rel_diff.coefficients.begin(),
								   rel_diff.coefficients.end(),
								   candidate.coefficients.begin()
							   ))
							continue;
						WideSigned tightened = rel_diff.constant;
						if (AddWideSigned(tightened, WideSigned{WideUnsigned::From(1), true})
						    && WideSignedLessEqual(candidate.constant, tightened))
							return true;
					}
				}
				return false;
			};
			const AffineExpression raw_diff = NormalizeAffineCached(left, right, facts, cache);
			if (match_strict_affine(raw_diff))
				return true;
			const AffineExpression diff =
				NormalizeAffineWithEqualitiesCached(left, right, facts, cache);
			if (diff.valid)
			{
				const Interval diff_iv = EvaluateAffineExpression(diff, facts, cache);
				if (diff_iv.known && diff_iv.upper < 0)
					return true;
				if ((diff.constant.magnitude.IsZero() || diff.constant.negative)
				    && diff.coefficients.size() == 2)
				{
					TermId pos_term = InvalidTerm;
					TermId neg_term = InvalidTerm;
					if (diff.coefficients[0].coefficient == 1
					    && diff.coefficients[1].coefficient == -1)
					{
						pos_term = diff.coefficients[0].term;
						neg_term = diff.coefficients[1].term;
					}
					else if (diff.coefficients[0].coefficient == -1
					         && diff.coefficients[1].coefficient == 1)
					{
						pos_term = diff.coefficients[1].term;
						neg_term = diff.coefficients[0].term;
					}
					if (pos_term != InvalidTerm && neg_term != InvalidTerm)
					{
						if (diff.constant.negative && !diff.constant.magnitude.IsZero()
						    && ProvesTermLessEqual(pos_term, neg_term, facts, cache))
							return true;
						if (std::binary_search(
								facts.less_than.begin(),
								facts.less_than.end(),
								std::pair<TermId, TermId>{pos_term, neg_term}
							))
							return true;
						for (const auto& relation: facts.less_than)
							if (ProvesTermLessEqual(pos_term, relation.first, facts, cache)
							    && ProvesTermLessEqual(relation.second, neg_term, facts, cache))
								return true;
					}
				}
				if (match_strict_affine(diff))
					return true;
			}
			for (const auto& relation: facts.less_than)
			{
				if (ProvesTermLessEqual(left, relation.first, facts, cache)
				    && ProvesTermLessEqual(relation.second, right, facts, cache))
					return true;
			}
			if (const VerificationType* left_type = Type(left);
			    left_type && left_type->kind == VerificationTypeKind::Integer)
			{
				if (const Term* left_node = m_terms.Get(left))
				{
					const VerificationTypeId left_type_id = left_node->type;
					const TermId one = m_terms.Intern(Term{
						TermOperation::Constant,
						InvalidTerm,
						InvalidTerm,
						left_type_id,
						FunctionId::Invalid(),
						PlaceId::Invalid(),
						1,
						false,
					});
					const TermId next = SimplifyAdditiveTerm(m_terms.Intern(Term{
						TermOperation::Add,
						left,
						one,
						left_type_id,
						FunctionId::Invalid(),
						PlaceId::Invalid(),
						0,
						false,
					}));
					if (ProvesTermLessEqual(next, right, facts, cache))
						return true;
				}
			}
			return false;
		}

		std::string IRProver::ImpossibleConditionDetail(
			TermId       condition,
			const Facts& facts
		) const
		{
			const Term* term = m_terms.Get(condition);
			if (!term || term->left == InvalidTerm || term->right == InvalidTerm)
				return "this term cannot be true for any value allowed by the types and reaching "
				       "control-flow facts";
			const Interval left  = EvaluateTerm(term->left, facts);
			const Interval right = EvaluateTerm(term->right, facts);
			const bool left_le_right = ProvesTermLessEqual(term->left, term->right, facts);
			const bool right_le_left = ProvesTermLessEqual(term->right, term->left, facts);
			auto describe = [](const Interval& interval)
			{
				if (!interval.known)
					return std::string("unknown");
				if (interval.lower == interval.upper)
					return std::string("exactly ") + FormatInt128(interval.lower);
				return FormatInt128(interval.lower) + ".." + FormatInt128(interval.upper);
			};
			const std::string ranges = "left operand range is " + describe(left)
			                         + "; right operand range is " + describe(right);
			if (term->operation == TermOperation::Greater && left_le_right)
				return ranges
				     + "; reaching facts prove the left operand is less than or equal to the right "
				       "operand; therefore `>` cannot be true";
			if (term->operation == TermOperation::Less && right_le_left)
				return ranges
				     + "; reaching facts prove the right operand is less than or equal to the left "
				       "operand; therefore `<` cannot be true";
			if (term->operation == TermOperation::NotEqual && left_le_right && right_le_left)
				return ranges
				     + "; reaching facts prove both operands are equal; therefore `!=` cannot be true";
			if (left.known && right.known)
				return ranges + "; therefore the comparison cannot be true";
			return "this term cannot be true for any value allowed by the types and reaching "
			       "control-flow facts";
		}

		void IRProver::RefineTrue(TermId condition, Facts& facts) const
		{
			const Term* term = m_terms.Get(condition);
			if (!term)
				return;
			if (const VerificationType* type = Type(condition);
			    type && type->kind == VerificationTypeKind::Bool)
			{
				facts.intervals.Set(condition, Interval::Exact(1));
				facts.congruences.Set(condition, Congruence::Exact(1));
			}
			if (term->operation == TermOperation::LogicalNot)
			{
				RefineFalse(term->left, facts);
				return;
			}
			if (term->operation == TermOperation::LogicalAnd)
			{
				RefineTrue(term->left, facts);
				RefineTrue(term->right, facts);
				if (ContainsFloatPredicate(term->left) || ContainsFloatPredicate(term->right))
					RefineTrue(term->left, facts);
				return;
			}
			if (term->operation == TermOperation::FloatIsFinite
			    || term->operation == TermOperation::FloatEqual
			    || term->operation == TermOperation::FloatNotEqual
			    || term->operation == TermOperation::FloatLess
			    || term->operation == TermOperation::FloatLessEqual
			    || term->operation == TermOperation::FloatGreater
			    || term->operation == TermOperation::FloatGreaterEqual)
			{
				RefineFloatPredicate(*term, true, facts);
				return;
			}
			if (term->operation == TermOperation::Forall)
			{
				const Term* bounds = m_terms.Get(term->right);
				if (bounds && bounds->operation == TermOperation::Choice
				    && term->left != InvalidTerm && bounds->left != InvalidTerm
				    && bounds->right != InvalidTerm)
				{
					const Facts::ForallFact ff{
						CanonicalAlias(bounds->left, facts),
						CanonicalAlias(bounds->right, facts),
						term->left,
						term->function,
						term->place,
						term->value != 0,
					};
					if (facts.forall_facts.size() < 8
					    && std::find(facts.forall_facts.begin(), facts.forall_facts.end(), ff)
					           == facts.forall_facts.end())
						facts.forall_facts.push_back(ff);
				}
				return;
			}
			if (term->operation == TermOperation::LogicalOr)
			{
				const Interval left_iv = EvaluateTerm(term->left, facts);
				if (left_iv.known && left_iv.lower == 0 && left_iv.upper == 0)
					RefineTrue(term->right, facts);
				else
				{
					const Interval right_iv = EvaluateTerm(term->right, facts);
					if (right_iv.known && right_iv.lower == 0 && right_iv.upper == 0)
						RefineTrue(term->left, facts);
					else if (facts.disjunctions.size() < 8)
						InsertSortedUnique(
							facts.disjunctions,
							std::pair<TermId, TermId>{term->left, term->right}
						);
				}
				return;
			}
			if (term->operation == TermOperation::Equal || term->operation == TermOperation::NotEqual
			    || term->operation == TermOperation::Less
			    || term->operation == TermOperation::LessEqual
			    || term->operation == TermOperation::Greater
			    || term->operation == TermOperation::GreaterEqual)
			{
				RefineComparison(term->left, term->right, term->operation, facts);
				if (m_unfold_depth == 0)
				{
					UnfoldTrackedSpecCalls(facts);
					if (!facts.disjunctions.empty())
					{
						ReduceFacts(facts);
						DischargeDisjunctions(facts);
					}
				}
			}
			else if (m_unfold_depth == 0 && !facts.disjunctions.empty())
			{
				if (const VerificationType* type = Type(condition);
				    type && type->kind == VerificationTypeKind::Bool)
				{
					ReduceFacts(facts);
					DischargeDisjunctions(facts);
				}
			}
		}

		bool IRProver::ProveConditionFalse(TermId condition, const Facts& facts) const
		{
			const Interval iv = EvaluateTerm(condition, facts);
			if (iv.known && iv.lower == 0 && iv.upper == 0)
				return true;
			const Term* term = m_terms.Get(condition);
			if (!term)
				return false;
			switch (term->operation)
			{
				case TermOperation::LogicalNot: return ProveCondition(term->left, facts);
				case TermOperation::LogicalOr:
					return ProveConditionFalse(term->left, facts)
					    && ProveConditionFalse(term->right, facts);
				case TermOperation::LogicalAnd:
					return ProveConditionFalse(term->left, facts)
					    || ProveConditionFalse(term->right, facts);
				case TermOperation::Less: return ProvesTermLessEqual(term->right, term->left, facts);
				case TermOperation::LessEqual: return ProveStrictLess(term->right, term->left, facts);
				case TermOperation::Greater:
					return ProvesTermLessEqual(term->left, term->right, facts);
				case TermOperation::GreaterEqual:
					return ProveStrictLess(term->left, term->right, facts);
				case TermOperation::Equal:
					{
						if (ProveStrictLess(term->left, term->right, facts)
						    || ProveStrictLess(term->right, term->left, facts))
							return true;
						const Interval rv = EvaluateTerm(term->right, facts);
						if (rv.known && rv.lower == rv.upper)
						{
							if (rv.lower == 0 && IsKnownNonzero(term->left, facts))
								return true;
							if (IsKnownNotEqualConst(term->left, rv.lower, facts))
								return true;
						}
						const Interval lv = EvaluateTerm(term->left, facts);
						if (lv.known && lv.lower == lv.upper)
						{
							if (lv.lower == 0 && IsKnownNonzero(term->right, facts))
								return true;
							if (IsKnownNotEqualConst(term->right, lv.lower, facts))
								return true;
						}
						const TermId cl = CanonicalAlias(term->left, facts);
						const TermId cr = CanonicalAlias(term->right, facts);
						return std::binary_search(
							       facts.not_equal.begin(),
							       facts.not_equal.end(),
							       std::pair<TermId, TermId>{cl, cr}
						       )
						    || std::binary_search(
							       facts.not_equal.begin(),
							       facts.not_equal.end(),
							       std::pair<TermId, TermId>{cr, cl}
						       );
					}
				case TermOperation::NotEqual:
					return ProvesTermLessEqual(term->left, term->right, facts)
					    && ProvesTermLessEqual(term->right, term->left, facts);
				case TermOperation::FloatIsFinite:
				case TermOperation::FloatEqual:
				case TermOperation::FloatNotEqual:
				case TermOperation::FloatLess:
				case TermOperation::FloatLessEqual:
				case TermOperation::FloatGreater:
				case TermOperation::FloatGreaterEqual:
					{
						const auto pred = EvaluateFloatPredicate(*term, facts);
						return pred.has_value() && !*pred;
					}
				default: return false;
			}
		}

		void IRProver::DischargeDisjunctions(Facts& facts) const
		{
			if (facts.disjunctions.empty() || m_discharging_disjunctions)
				return;
			m_discharging_disjunctions = true;
			std::uint32_t fired        = 0;
			for (std::size_t pass = 0; pass < 4; ++pass)
			{
				bool progress = false;
				for (std::size_t idx = 0; idx < facts.disjunctions.size() && idx < 32; ++idx)
				{
					if ((fired & (std::uint32_t{1} << idx)) != 0)
						continue;
					const auto [lhs, rhs] = facts.disjunctions[idx];
					if (ProveConditionFalse(lhs, facts))
					{
						fired |= (std::uint32_t{1} << idx);
						RefineTrue(rhs, facts);
						progress = true;
					}
					else if (ProveConditionFalse(rhs, facts))
					{
						fired |= (std::uint32_t{1} << idx);
						RefineTrue(lhs, facts);
						progress = true;
					}
				}
				if (!progress)
					break;
			}
			m_discharging_disjunctions = false;
		}

		void IRProver::RefineFalse(TermId condition, Facts& facts) const
		{
			const Term* term = m_terms.Get(condition);
			if (!term)
				return;
			if (const VerificationType* type = Type(condition);
			    type && type->kind == VerificationTypeKind::Bool)
			{
				facts.intervals.Set(condition, Interval::Exact(0));
				facts.congruences.Set(condition, Congruence::Exact(0));
			}
			if (term->operation == TermOperation::LogicalNot)
			{
				RefineTrue(term->left, facts);
				return;
			}
			if (term->operation == TermOperation::LogicalOr)
			{
				RefineFalse(term->left, facts);
				RefineFalse(term->right, facts);
				if (ContainsFloatPredicate(term->left) || ContainsFloatPredicate(term->right))
					RefineFalse(term->left, facts);
				return;
			}
			if (term->operation == TermOperation::FloatIsFinite
			    || term->operation == TermOperation::FloatEqual
			    || term->operation == TermOperation::FloatNotEqual
			    || term->operation == TermOperation::FloatLess
			    || term->operation == TermOperation::FloatLessEqual
			    || term->operation == TermOperation::FloatGreater
			    || term->operation == TermOperation::FloatGreaterEqual)
			{
				RefineFloatPredicate(*term, false, facts);
				return;
			}
			TermOperation inverse = TermOperation::Invalid;
			switch (term->operation)
			{
				case TermOperation::Less: inverse = TermOperation::GreaterEqual; break;
				case TermOperation::LessEqual: inverse = TermOperation::Greater; break;
				case TermOperation::Greater: inverse = TermOperation::LessEqual; break;
				case TermOperation::GreaterEqual: inverse = TermOperation::Less; break;
				case TermOperation::Equal: inverse = TermOperation::NotEqual; break;
				case TermOperation::NotEqual: inverse = TermOperation::Equal; break;
				default: break;
			}
			if (inverse != TermOperation::Invalid)
			{
				RefineComparison(term->left, term->right, inverse, facts);
				if (m_unfold_depth == 0)
				{
					UnfoldTrackedSpecCalls(facts);
					if (!facts.disjunctions.empty())
					{
						ReduceFacts(facts);
						DischargeDisjunctions(facts);
					}
				}
			}
			else if (m_unfold_depth == 0 && !facts.disjunctions.empty())
			{
				if (const VerificationType* type = Type(condition);
				    type && type->kind == VerificationTypeKind::Bool)
				{
					ReduceFacts(facts);
					DischargeDisjunctions(facts);
				}
			}
		}

		void IRProver::RefineComparison(
			TermId left,
			TermId right,
			TermOperation operation,
			Facts& facts
		) const
		{
			left  = CanonicalAlias(left, facts);
			right = CanonicalAlias(right, facts);
			const Interval left_initial  = EvaluateTerm(left, facts);
			const Interval right_value   = EvaluateTerm(right, facts);
			auto equivalent_base = [&](TermId term)
			{
				term = CanonicalAlias(term, facts);
				for (;;)
				{
					const Term* node = m_terms.Get(term);
					if (!node || node->operation != TermOperation::Convert)
						return term;
					const TermId inner = CanonicalAlias(node->left, facts);
					const std::pair<TermId, TermId> forward{term, inner};
					const std::pair<TermId, TermId> reverse{inner, term};
					if (!std::binary_search(facts.less_equal.begin(), facts.less_equal.end(), forward)
					    || !std::binary_search(facts.less_equal.begin(), facts.less_equal.end(), reverse))
						return term;
					term = inner;
				}
			};
			const TermId relation_left  = UnwrapValuePreservingConvert(equivalent_base(left), facts);
			const TermId relation_right = UnwrapValuePreservingConvert(equivalent_base(right), facts);
			auto record_less_equal = [&](TermId lhs, TermId rhs)
			{
				if (lhs == InvalidTerm || rhs == InvalidTerm || lhs == rhs)
					return;
				InsertSortedUnique(facts.less_equal, std::pair<TermId, TermId>{lhs, rhs});
			};
			if (operation == TermOperation::Less || operation == TermOperation::LessEqual)
				record_less_equal(relation_left, relation_right);
			else if (operation == TermOperation::Greater || operation == TermOperation::GreaterEqual)
				record_less_equal(relation_right, relation_left);
			else if (operation == TermOperation::Equal)
			{
				record_less_equal(relation_left, relation_right);
				record_less_equal(relation_right, relation_left);
				if (left != relation_left || right != relation_right)
				{
					record_less_equal(left, right);
					record_less_equal(right, left);
				}
				auto record_element_eq = [&](TermId elem_term, TermId val_term)
				{
					const TermId unwrapped = UnwrapValuePreservingConvert(elem_term, facts);
					const Term*  node      = m_terms.Get(unwrapped);
					if (!node || node->operation != TermOperation::Element
					    || facts.element_facts.size() >= 16)
						return;
					const TermId seq = CanonicalAlias(node->left, facts);
					const TermId idx = CanonicalAlias(node->right, facts);
					const TermId val = CanonicalAlias(val_term, facts);
					RegionId     region;
					if (const Term* seq_node = m_terms.Get(seq);
					    seq_node && seq_node->operation == TermOperation::Place
					    && InRange(seq_node->function, m_module.functions.size()))
					{
						const VerificationFunction& fn =
							m_module.functions[seq_node->function.value];
						if (InRange(seq_node->place, fn.places.size()))
							region = fn.places[seq_node->place.value].region;
					}
					const Facts::ElementFact ef{seq, idx, val, region};
					if (std::find(facts.element_facts.begin(), facts.element_facts.end(), ef)
					    == facts.element_facts.end())
						facts.element_facts.push_back(ef);
				};
				record_element_eq(left, right);
				record_element_eq(right, left);
			}
			auto record_less_than = [&](TermId lhs, TermId rhs)
			{
				if (lhs == InvalidTerm || rhs == InvalidTerm || lhs == rhs)
					return;
				InsertSortedUnique(facts.less_than, std::pair<TermId, TermId>{lhs, rhs});
			};
			if (operation == TermOperation::Less)
				record_less_than(relation_left, relation_right);
			else if (operation == TermOperation::Greater)
				record_less_than(relation_right, relation_left);
			else if (operation == TermOperation::NotEqual)
			{
				if (relation_left != InvalidTerm && relation_right != InvalidTerm
				    && relation_left != relation_right && facts.not_equal.size() < 8)
				{
					const TermId lo_t = std::min(relation_left, relation_right);
					const TermId hi_t = std::max(relation_left, relation_right);
					InsertSortedUnique(facts.not_equal, std::pair<TermId, TermId>{lo_t, hi_t});
				}
				if (ProvesTermLessEqual(relation_left, relation_right, facts))
					record_less_than(relation_left, relation_right);
				else if (ProvesTermLessEqual(relation_right, relation_left, facts))
					record_less_than(relation_right, relation_left);
			}

			auto flip_operation = [](TermOperation op)
			{
				switch (op)
				{
					case TermOperation::Less: return TermOperation::Greater;
					case TermOperation::LessEqual: return TermOperation::GreaterEqual;
					case TermOperation::Greater: return TermOperation::Less;
					case TermOperation::GreaterEqual: return TermOperation::LessEqual;
					default: return op;
				}
			};
			auto update_nonzero_and_diseq = [&](TermId target, const Interval& bound, TermOperation op)
			{
				if (!bound.known || bound.lower != bound.upper)
					return;
				if (bound.lower == 0)
				{
					if (op == TermOperation::NotEqual || op == TermOperation::Less
					    || op == TermOperation::Greater)
						InsertSortedUnique(facts.nonzero, target);
					else if (op == TermOperation::Equal)
						facts.nonzero.EraseSorted(target);
				}
				const std::pair<TermId, Int128> diseq{target, bound.lower};
				if (op == TermOperation::NotEqual)
					InsertSortedUnique(facts.not_equal_const, diseq);
				else if (op == TermOperation::Equal)
					facts.not_equal_const.EraseSorted(diseq);
			};
			update_nonzero_and_diseq(left, right_value, operation);
			update_nonzero_and_diseq(right, left_initial, flip_operation(operation));

			auto refine_remainder = [&](TermId remainder_term, const Interval& residue)
			{
				if (operation != TermOperation::Equal || !residue.known
				    || residue.lower != residue.upper || !FitsNonnegativeU64(residue.lower))
					return;
				const Term* remainder = m_terms.Get(remainder_term);
				const Term* divisor = remainder ? m_terms.Get(remainder->right) : nullptr;
				if (!remainder || remainder->operation != TermOperation::Remainder || !divisor
				    || divisor->operation != TermOperation::Constant || divisor->is_negative
				    || divisor->value <= 1
				    || static_cast<std::uint64_t>(residue.lower) >= divisor->value)
					return;
				facts.congruences.Set(
					CanonicalAlias(remainder->left, facts),
					Congruence{true, divisor->value, static_cast<std::uint64_t>(residue.lower)}
				);
			};
			refine_remainder(left, right_value);
			refine_remainder(right, left_initial);

			auto refine_side = [&](TermId target, const Interval& bound, TermOperation op)
			{
				if (!bound.known)
					return;
				const Term* target_node = m_terms.Get(target);
				if (target_node && target_node->operation == TermOperation::Constant)
					return;
				const Interval initial = EvaluateTerm(target, facts);
				Interval       value   = initial;
				const VerificationType* target_type = Type(target);
				if (!value.known && target_type
				    && (target_type->kind == VerificationTypeKind::Integer
				        || target_type->kind == VerificationTypeKind::Enum
				        || target_type->kind == VerificationTypeKind::Bool))
				{
					value = DeclaredInterval(*target_type);
					// Wider-than-64-bit declared domains have no finite endpoint in the
					// compact interval representation, but a comparison with a literal or
					// otherwise bounded term still gives them an exact cap.
					if (!value.known && !target_type->is_signed)
					{
						if (op == TermOperation::Less && bound.upper > 0)
							value = Interval{true, 0, bound.upper - 1};
						else if (op == TermOperation::LessEqual && bound.upper >= 0)
							value = Interval{true, 0, bound.upper};
						else if (op == TermOperation::Equal && bound.lower >= 0)
							value = bound;
					}
					else if (!value.known && target_type->is_signed && op == TermOperation::Equal)
						value = bound;
				}
				if (value.known && op == TermOperation::Less)
				{
					if (const auto hi = Sub128(bound.upper, 1))
						value.upper = std::min(value.upper, *hi);
				}
				else if (value.known && op == TermOperation::LessEqual)
					value.upper = std::min(value.upper, bound.upper);
				else if (value.known && op == TermOperation::Greater)
				{
					if (const auto lo = Add128(bound.lower, 1))
						value.lower = std::max(value.lower, *lo);
				}
				else if (value.known && op == TermOperation::GreaterEqual)
					value.lower = std::max(value.lower, bound.lower);
				else if (value.known && op == TermOperation::Equal)
				{
					value.lower = std::max(value.lower, bound.lower);
					value.upper = std::min(value.upper, bound.upper);
				}
				else if (value.known && op == TermOperation::NotEqual
				         && bound.lower == bound.upper)
				{
					if (value.lower == bound.lower)
						if (const auto next = Add128(value.lower, 1))
							value.lower = *next;
					if (value.upper == bound.upper)
						if (const auto prev = Sub128(value.upper, 1))
							value.upper = *prev;
				}
				const bool tightened = !initial.known || value.lower > initial.lower
				                    || value.upper < initial.upper;
				if (value.known && value.lower <= value.upper && tightened)
					facts.intervals.Set(target, value);
			};
			refine_side(left, right_value, operation);
			refine_side(right, left_initial, flip_operation(operation));

			auto record_length_bound = [&](TermId bounded, TermId upper, bool strict)
			{
				const Term* upper_term = m_terms.Get(upper);
				if (!upper_term || upper_term->operation != TermOperation::Length)
					return;
				const TermId seq = CanonicalAlias(upper_term->left, facts);
				auto set_bound = [&](TermId t)
				{
					facts.at_most_length.Set(t, seq);
					if (strict)
						facts.less_than_length.Set(t, seq);
				};
				set_bound(bounded);
				// Unwrap widening integer conversions (e.g. `usize(hcnt) < hints.len`)
				// so the underlying place `hcnt` inherits the length bound and preserves
				// it across stores, aliases, and branch merges (`emit_hcnt = hcnt`).
				TermId cur = bounded;
				for (int depth = 0; depth < 4; ++depth)
				{
					const Term* node = m_terms.Get(cur);
					if (!node || node->operation != TermOperation::Convert)
						break;
					const VerificationType* dst_ty = Type(cur);
					const VerificationType* src_ty = Type(node->left);
					if (!dst_ty || !src_ty
					    || dst_ty->kind != VerificationTypeKind::Integer
					    || src_ty->kind != VerificationTypeKind::Integer)
						break;
					const bool widening =
						(dst_ty->is_signed == src_ty->is_signed
						 && src_ty->bit_width <= dst_ty->bit_width)
						|| (!src_ty->is_signed && dst_ty->is_signed
						    && src_ty->bit_width < dst_ty->bit_width);
					if (!widening)
						break;
					cur = CanonicalAlias(node->left, facts);
					set_bound(cur);
				}
			};
			if (operation == TermOperation::Less || operation == TermOperation::LessEqual)
				record_length_bound(
					relation_left,
					relation_right,
					operation == TermOperation::Less
				);
			else if (operation == TermOperation::Greater
			         || operation == TermOperation::GreaterEqual)
				record_length_bound(
					relation_right,
					relation_left,
					operation == TermOperation::Greater
				);
			else if (operation == TermOperation::Equal)
			{
				record_length_bound(relation_left, relation_right, false);
				record_length_bound(relation_right, relation_left, false);
			}
			const Term* right_term = m_terms.Get(relation_right);
			const TermId right_length = right_term && right_term->operation == TermOperation::Length
			                          ? CanonicalAlias(right_term->left, facts)
			                          : InvalidTerm;
			const Interval left_value = EvaluateTerm(left, facts);
			if (right_length != InvalidTerm && left_value.known && FitsNonnegativeU64(left_value.lower)
			    && (operation == TermOperation::Less || operation == TermOperation::LessEqual))
			{
				const std::uint64_t addition = operation == TermOperation::Less ? 1 : 0;
				const std::uint64_t left_lo  = static_cast<std::uint64_t>(left_value.lower);
				if (left_lo <= std::numeric_limits<std::uint64_t>::max() - addition)
				{
					const std::uint64_t minimum = left_lo + addition;
					const std::uint64_t old = facts.minimum_lengths.Get(right_length)
					                        ? *facts.minimum_lengths.Get(right_length)
					                        : 0;
					facts.minimum_lengths.Set(right_length, std::max(old, minimum));
					Interval length = facts.length_intervals.Get(right_length)
					                    ? *facts.length_intervals.Get(right_length)
					                    : Interval{
						  true,
						  0,
						  static_cast<Int128>(std::numeric_limits<std::uint64_t>::max()),
					  };
					length.lower = std::max(length.lower, static_cast<Int128>(minimum));
					facts.length_intervals.Set(right_length, length);
				}
			}
			const Term* left_term = m_terms.Get(relation_left);
			const TermId left_length = left_term && left_term->operation == TermOperation::Length
			                         ? CanonicalAlias(left_term->left, facts)
			                         : InvalidTerm;
			if (left_length != InvalidTerm && right_value.known)
			{
				Interval length = facts.length_intervals.Get(left_length)
				                    ? *facts.length_intervals.Get(left_length)
				                    : Interval{
					  true,
					  0,
					  static_cast<Int128>(std::numeric_limits<std::uint64_t>::max()),
				  };
				if (operation == TermOperation::Greater)
				{
					if (const auto lo = Add128(right_value.lower, 1))
						length.lower = std::max(length.lower, *lo);
				}
				else if (operation == TermOperation::GreaterEqual)
					length.lower = std::max(length.lower, right_value.lower);
				else if (operation == TermOperation::Less && right_value.upper > 0)
					length.upper = std::min(length.upper, right_value.upper - 1);
				else if (operation == TermOperation::LessEqual && right_value.upper >= 0)
					length.upper = std::min(length.upper, right_value.upper);
				else if (operation == TermOperation::Equal)
				{
					length.lower = std::max(length.lower, right_value.lower);
					length.upper = std::min(length.upper, right_value.upper);
				}
				if (length.lower <= length.upper)
				{
					facts.length_intervals.Set(left_length, length);
					if (FitsNonnegativeU64(length.lower))
					{
						const std::uint64_t old = facts.minimum_lengths.Get(left_length)
						                        ? *facts.minimum_lengths.Get(left_length)
						                        : 0;
						facts.minimum_lengths.Set(
							left_length,
							std::max(old, static_cast<std::uint64_t>(length.lower))
						);
					}
				}
			}
			ReduceFacts(facts);
		}

		ScaledQuotient IRProver::ParseScaledQuotient(
			TermId                   term_id,
			const Facts&             facts,
			SmallVector<TermId, 16>& visited
		) const
		{
			term_id = CanonicalAlias(term_id, facts);
			if (term_id == InvalidTerm
			    || std::find(visited.begin(), visited.end(), term_id) != visited.end()
			    || visited.size() >= 16)
				return {};
			visited.push_back(term_id);
			const Term* term = m_terms.Get(term_id);
			if (!term)
				return {};
			if (term->operation == TermOperation::Convert)
			{
				const VerificationType* dst_ty = Type(term_id);
				const VerificationType* src_ty = Type(term->left);
				const bool dst_int = dst_ty
				                  && (dst_ty->kind == VerificationTypeKind::Integer
				                      || dst_ty->kind == VerificationTypeKind::Enum);
				const bool src_int = src_ty
				                  && (src_ty->kind == VerificationTypeKind::Integer
				                      || src_ty->kind == VerificationTypeKind::Enum);
				if (!term->is_wrapping && dst_int && src_int)
					return ParseScaledQuotient(term->left, facts, visited);
				return {};
			}
			if (term->operation == TermOperation::Add && !term->is_wrapping)
			{
				const Term* left  = m_terms.Get(term->left);
				const Term* right = m_terms.Get(term->right);
				const Term* constant = left && left->operation == TermOperation::Constant
				                               && !left->is_negative
				                         ? left
				                         : right && right->operation == TermOperation::Constant
				                                   && !right->is_negative
				                             ? right
				                             : nullptr;
				const TermId operand = constant == left ? term->right : term->left;
				if (constant)
				{
					ScaledQuotient result = ParseScaledQuotient(operand, facts, visited);
					if (result.valid
					    && result.offset
					           <= std::numeric_limits<std::uint64_t>::max() - constant->value)
					{
						result.offset += constant->value;
						return result;
					}
				}
			}
			if (term->operation == TermOperation::Multiply && !term->is_wrapping)
			{
				const Term* left  = m_terms.Get(term->left);
				const Term* right = m_terms.Get(term->right);
				const Term* factor = left && left->operation == TermOperation::Constant
				                             && !left->is_negative
				                       ? left
				                       : right && right->operation == TermOperation::Constant
				                                 && !right->is_negative
				                           ? right
				                           : nullptr;
				const TermId operand = factor == left ? term->right : term->left;
				if (factor)
				{
					ScaledQuotient result = ParseScaledQuotient(operand, facts, visited);
					if (result.valid && factor->value != 0
					    && result.scale
					           <= std::numeric_limits<std::uint64_t>::max() / factor->value
					    && result.offset
					           <= std::numeric_limits<std::uint64_t>::max() / factor->value)
					{
						result.scale *= factor->value;
						result.offset *= factor->value;
						return result;
					}
				}
			}
			if (term->operation == TermOperation::Divide)
			{
				const Term* divisor = m_terms.Get(term->right);
				if (divisor && divisor->operation == TermOperation::Constant
				    && !divisor->is_negative && divisor->value != 0)
					return ScaledQuotient{term->left, divisor->value, 1, 0, true};
			}

			const auto first_equality = std::lower_bound(
				facts.less_equal.begin(),
				facts.less_equal.end(),
				std::pair<TermId, TermId>{term_id, InvalidTerm}
			);
			for (auto equality = first_equality;
			     equality != facts.less_equal.end() && equality->first == term_id;
			     ++equality)
			{
				const std::pair<TermId, TermId> reverse{equality->second, equality->first};
				if (!std::binary_search(
					   facts.less_equal.begin(),
					   facts.less_equal.end(),
					   reverse
				   ))
					continue;
				ScaledQuotient result = ParseScaledQuotient(equality->second, facts, visited);
				if (result.valid)
					return result;
			}
			return {};
		}

		Interval IRProver::EvaluateAffineExpression(
			const AffineExpression& expression,
			const Facts&            facts,
			ProofQueryCache&         cache
		) const
		{
			if (!expression.valid)
				return Interval::Unknown();
			WideSigned lower = expression.constant;
			WideSigned upper = expression.constant;
			for (const AffineCoefficient& coefficient: expression.coefficients)
			{
				const TermId canonical = CanonicalAlias(coefficient.term, facts);
				Interval     interval  = facts.intervals.Get(canonical)
				                           ? *facts.intervals.Get(canonical)
				                           : Interval::Unknown();
				if (!interval.known)
				{
					const Term* term = m_terms.Get(canonical);
					if (term && term->operation != TermOperation::Place
					    && term->operation != TermOperation::Opaque)
						interval = EvaluateTerm(canonical, facts, cache);
				}
				if (!interval.known)
					if (const VerificationType* type = Type(canonical))
						interval = DeclaredInterval(*type);
				if (!interval.known)
					return Interval::Unknown();
				const Int128 lower_endpoint =
					coefficient.coefficient < 0 ? interval.upper : interval.lower;
				const Int128 upper_endpoint =
					coefficient.coefficient < 0 ? interval.lower : interval.upper;
				const WideSigned    lower_ws  = WideSignedFromInt128(lower_endpoint);
				const WideSigned    upper_ws  = WideSignedFromInt128(upper_endpoint);
				const std::uint64_t magnitude = AbsoluteCoefficient(coefficient.coefficient);
				WideUnsigned        lower_product;
				WideUnsigned        upper_product;
				if (!MultiplyWide(lower_ws.magnitude, magnitude, lower_product)
				    || !MultiplyWide(upper_ws.magnitude, magnitude, upper_product)
				    || !AddWideSigned(
					   lower,
					   WideSigned{lower_product, lower_ws.negative != (coefficient.coefficient < 0)}
				   )
				    || !AddWideSigned(
					   upper,
					   WideSigned{upper_product, upper_ws.negative != (coefficient.coefficient < 0)}
				   ))
					return Interval::Unknown();
			}
			const std::optional<Int128> lower_value = WideSignedToInt128(lower);
			const std::optional<Int128> upper_value = WideSignedToInt128(upper);
			return lower_value && upper_value && *lower_value <= *upper_value
			         ? Interval{true, *lower_value, *upper_value}
			         : Interval::Unknown();
		}

		bool IRProver::AddScaledAffine(
			AffineExpression&       target,
			const AffineExpression& source,
			std::uint64_t           scale
		) const
		{
			if (!target.valid || !source.valid)
				return target.valid = false;
			if (scale == 0)
				return true;
			WideUnsigned scaled_constant;
			if (!MultiplyWide(source.constant.magnitude, scale, scaled_constant)
			    || !AddWideSigned(
				   target.constant,
				   WideSigned{scaled_constant, source.constant.negative}
			   ))
				return target.valid = false;
			for (const AffineCoefficient& coefficient: source.coefficients)
			{
				const std::uint64_t magnitude = AbsoluteCoefficient(coefficient.coefficient);
				if (scale > static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())
				    || magnitude
				           > static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())
				                 / scale)
					return target.valid = false;
				const std::int64_t product = static_cast<std::int64_t>(magnitude * scale);
				const std::int64_t addition = coefficient.coefficient < 0 ? -product : product;
				if (!MergeAffineCoefficient(target, coefficient.term, addition))
					return target.valid = false;
			}
			return true;
		}

		bool IRProver::AddSignedScaledAffine(
			AffineExpression&       target,
			const AffineExpression& source,
			std::int64_t            scale
		) const
		{
			if (!target.valid || !source.valid || scale == std::numeric_limits<std::int64_t>::min())
				return target.valid = false;
			const std::uint64_t magnitude = AbsoluteCoefficient(scale);
			WideUnsigned scaled_constant;
			if (!MultiplyWide(source.constant.magnitude, magnitude, scaled_constant)
			    || !AddWideSigned(
				   target.constant,
				   WideSigned{scaled_constant, source.constant.negative != (scale < 0)}
			   ))
				return target.valid = false;
			for (const AffineCoefficient& coefficient: source.coefficients)
			{
				const std::uint64_t coefficient_magnitude =
					AbsoluteCoefficient(coefficient.coefficient);
				if (magnitude != 0
				    && coefficient_magnitude
				           > static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())
				                 / magnitude)
					return target.valid = false;
				const std::uint64_t product = coefficient_magnitude * magnitude;
				const bool negative = (coefficient.coefficient < 0) != (scale < 0);
				const std::int64_t addition = negative ? -static_cast<std::int64_t>(product)
				                                      : static_cast<std::int64_t>(product);
				if (!MergeAffineCoefficient(target, coefficient.term, addition))
					return target.valid = false;
			}
			return true;
		}

		void IRProver::TightenAffineFacts(Facts& facts) const
		{
			constexpr std::size_t MaximumConstraints = 128;
			constexpr std::size_t MaximumTermsPerConstraint = 12;
			constexpr std::size_t BucketCount = 256;
			SmallVector<AffineExpression, 128>     constraints;
			std::array<std::uint64_t, BucketCount> bucket_hashes{};
			std::array<std::uint16_t, BucketCount> bucket_indices{};  // 0 = empty, idx + 1 otherwise
			auto hash_affine = [](const AffineExpression& expr) -> std::uint64_t
			{
				std::uint64_t h = 14695981039346656037ULL;
				auto mix = [&](std::uint64_t v)
				{
					h ^= v;
					h *= 1099511628211ULL;
				};
				mix(expr.constant.negative ? 1u : 0u);
				mix(expr.constant.magnitude.low);
				mix(expr.constant.magnitude.high);
				mix(expr.coefficients.size());
				for (const AffineCoefficient& c: expr.coefficients)
				{
					mix(c.term);
					mix(static_cast<std::uint64_t>(c.coefficient));
				}
				return h;
			};
			auto canonicalize = [](AffineExpression& expression)
			{
				if (!expression.valid || !expression.constant.magnitude.IsZero()
				    || expression.coefficients.empty())
					return;
				std::uint64_t divisor = 0;
				for (const AffineCoefficient& coefficient: expression.coefficients)
					divisor = std::gcd(divisor, AbsoluteCoefficient(coefficient.coefficient));
				if (divisor <= 1)
					return;
				for (AffineCoefficient& coefficient: expression.coefficients)
					coefficient.coefficient /= static_cast<std::int64_t>(divisor);
			};
			auto add_constraint = [&](AffineExpression expression)
			{
				canonicalize(expression);
				if (!expression.valid || expression.coefficients.empty()
				    || expression.coefficients.size() > MaximumTermsPerConstraint
				    || constraints.size() >= MaximumConstraints)
					return false;
				const std::uint64_t h    = hash_affine(expression);
				std::size_t         slot = static_cast<std::size_t>(h) & (BucketCount - 1);
				for (;;)
				{
					const std::uint16_t entry = bucket_indices[slot];
					if (entry == 0)
						break;
					if (bucket_hashes[slot] == h && constraints[entry - 1] == expression)
						return false;
					slot = (slot + 1) & (BucketCount - 1);
				}
				const std::size_t idx = constraints.size();
				bucket_hashes[slot]   = h;
				bucket_indices[slot]  = static_cast<std::uint16_t>(idx + 1);
				constraints.push_back(std::move(expression));
				return true;
			};

			// Build initial constraints with a single read-only ProofQueryCache (facts is
			// unmodified during constraint extraction!).
			{
				ProofQueryCache build_cache = BeginProofQuery(facts);
				for (const auto& relation: facts.less_equal)
				{
					if (std::binary_search(facts.less_than.begin(), facts.less_than.end(), relation))
						continue;
					add_constraint(
						NormalizeAffineCached(relation.first, relation.second, facts, build_cache)
					);
				}
				for (const auto& relation: facts.less_than)
				{
					AffineExpression constraint =
						NormalizeAffineCached(relation.first, relation.second, facts, build_cache);
					if (constraint.valid
					    && !AddWideSigned(
						   constraint.constant,
						   WideSigned{WideUnsigned::From(1), false}
					   ))
						constraint.valid = false;
					add_constraint(std::move(constraint));
				}
			}

			// Bounded Fourier-Motzkin steps provide both difference-constraint
			// closure and general affine cancellation.  Only pairs that eliminate an
			// atom are materialized, and fixed caps keep editor latency deterministic.
			for (std::size_t pass = 0; pass < 1 && constraints.size() < MaximumConstraints; ++pass)
			{
				const std::size_t input_count = constraints.size();
				bool added = false;
				for (std::size_t left_index = 0;
				     left_index < input_count && constraints.size() < MaximumConstraints;
				     ++left_index)
				{
					if (constraints[left_index].coefficients.size() < 2)
						continue;
					for (std::size_t right_index = left_index + 1;
					     right_index < input_count && constraints.size() < MaximumConstraints;
					     ++right_index)
					{
						if (constraints[right_index].coefficients.size() < 2)
							continue;
						// Adding a derived constraint may grow the small vector.  Work from
						// compact value copies so no reference can be invalidated by that push.
						const AffineExpression left  = constraints[left_index];
						const AffineExpression right = constraints[right_index];
						for (const AffineCoefficient& left_coefficient: left.coefficients)
						{
							const auto right_coefficient = std::lower_bound(
								right.coefficients.begin(),
								right.coefficients.end(),
								left_coefficient.term,
								[](const AffineCoefficient& item, TermId term)
								{ return item.term < term; }
							);
							if (right_coefficient == right.coefficients.end()
							    || right_coefficient->term != left_coefficient.term
							    || (left_coefficient.coefficient < 0)
							           == (right_coefficient->coefficient < 0))
								continue;
							const std::uint64_t left_magnitude =
								AbsoluteCoefficient(left_coefficient.coefficient);
							const std::uint64_t right_magnitude =
								AbsoluteCoefficient(right_coefficient->coefficient);
							const std::uint64_t common = std::gcd(left_magnitude, right_magnitude);
							AffineExpression derived;
							if (AddScaledAffine(derived, left, right_magnitude / common)
							    && AddScaledAffine(derived, right, left_magnitude / common))
								added = add_constraint(std::move(derived)) || added;
							break;
						}
					}
				}
				if (!added)
					break;
			}

			if (constraints.empty())
				return;

			// Cache initial intervals for the unique canonical variables appearing in
			// `constraints` so `lower_without` does O(1) array lookups instead of
			// calling `EvaluateTerm` / `CanonicalAlias` on every inner-loop visit.
			// Only update the cache (and recompute compound terms if any exist) when
			// a variable interval actually tightens.
			SmallVector<TermId, 64>       var_terms;
			SmallVector<Interval, 64>     var_intervals;
			SmallVector<std::uint8_t, 64> var_is_compound;
			bool                      has_compound_var = false;
			auto compute_interval_for = [&](TermId canon) -> Interval
			{
				if (const Interval* interval = facts.intervals.Get(canon))
					if (interval->known)
						return *interval;
				const Term* expression = m_terms.Get(canon);
				if (expression && expression->operation != TermOperation::Place
				    && expression->operation != TermOperation::Opaque)
				{
					const Interval evaluated = EvaluateTerm(canon, facts);
					if (evaluated.known)
						return evaluated;
				}
				const VerificationType* type = Type(canon);
				return type ? DeclaredInterval(*type) : Interval::Unknown();
			};
			auto find_or_add_var = [&](TermId raw) -> std::uint32_t
			{
				const TermId canon = CanonicalAlias(raw, facts);
				for (std::uint32_t i = 0; i < var_terms.size(); ++i)
					if (var_terms[i] == canon)
						return i;
				const std::uint32_t idx = static_cast<std::uint32_t>(var_terms.size());
				var_terms.push_back(canon);
				const Term* expression = m_terms.Get(canon);
				const bool  compound   = expression
				                      && expression->operation != TermOperation::Place
				                      && expression->operation != TermOperation::Opaque;
				var_is_compound.push_back(compound);
				if (compound)
					has_compound_var = true;
				var_intervals.push_back(compute_interval_for(canon));
				return idx;
			};

			// Map each constraint's coefficients to dense var indices once.
			struct DenseConstraint
			{
				SmallVector<std::pair<std::uint32_t, std::int64_t>, 8> terms;
				WideSigned                                             constant;
			};
			SmallVector<DenseConstraint, 128> dense_constraints;
			dense_constraints.reserve(constraints.size());
			for (const AffineExpression& c: constraints)
			{
				DenseConstraint dc;
				dc.constant = c.constant;
				for (const AffineCoefficient& coeff: c.coefficients)
					dc.terms.emplace_back(find_or_add_var(coeff.term), coeff.coefficient);
				dense_constraints.push_back(std::move(dc));
			}

			for (std::size_t iteration = 0; iteration < 4; ++iteration)
			{
				bool changed = false;
				for (const DenseConstraint& constraint: dense_constraints)
					for (std::size_t ti = 0; ti < constraint.terms.size(); ++ti)
					{
						const std::uint32_t var_idx = constraint.terms[ti].first;
						const std::int64_t  coeff   = constraint.terms[ti].second;
						Interval            current = var_intervals[var_idx];
						if (!current.known)
							continue;
						WideSigned lower = constraint.constant;
						bool       ok    = true;
						for (std::size_t oi = 0; oi < constraint.terms.size(); ++oi)
						{
							if (oi == ti)
								continue;
							const std::uint32_t other_var   = constraint.terms[oi].first;
							const std::int64_t  other_coeff = constraint.terms[oi].second;
							const Interval&     interval    = var_intervals[other_var];
							if (!interval.known)
							{
								ok = false;
								break;
							}
							const Int128     endpoint    = other_coeff < 0 ? interval.upper
							                                               : interval.lower;
							const WideSigned endpoint_ws = WideSignedFromInt128(endpoint);
							WideUnsigned     product;
							if (!MultiplyWide(
								   endpoint_ws.magnitude,
								   AbsoluteCoefficient(other_coeff),
								   product
							   )
							    || !AddWideSigned(
								   lower,
								   WideSigned{
									   product,
									   endpoint_ws.negative != (other_coeff < 0),
								   }
							   ))
							{
								ok = false;
								break;
							}
						}
						if (!ok)
							continue;
						const std::optional<Int128> rest_value = WideSignedToInt128(lower);
						if (!rest_value)
							continue;
						const Int128 divisor = static_cast<Int128>(AbsoluteCoefficient(coeff));
						bool         updated = false;
						if (coeff > 0)
						{
							const std::optional<Int128> neg_rest = Neg128(*rest_value);
							if (!neg_rest)
								continue;
							const Int128 bound = FloorDiv128(*neg_rest, divisor);
							if (bound < current.upper && current.lower <= bound)
							{
								current.upper = bound;
								updated       = true;
							}
						}
						else if (coeff < 0)
						{
							const Int128 bound = CeilDiv128(*rest_value, divisor);
							if (bound > current.lower && bound <= current.upper)
							{
								current.lower = bound;
								updated       = true;
							}
						}
						if (updated)
						{
							facts.intervals.Set(var_terms[var_idx], current);
							var_intervals[var_idx] = current;
							changed                = true;
							if (has_compound_var)
							{
								for (std::uint32_t ci = 0; ci < var_terms.size(); ++ci)
									if (var_is_compound[ci])
										var_intervals[ci] = compute_interval_for(var_terms[ci]);
							}
						}
					}
				if (!changed)
					break;
			}
		}

		void IRProver::ReduceFacts(Facts& facts) const
		{
			if (facts.has_reduced_stamp && facts.last_reduced_stamp == facts.ReduceStamp())
				return;
			// Facts are sets.  Loop fixed points revisit the same stores and guards;
			// retaining duplicate relations makes every later graph query scan an
			// ever-growing vector even though the abstract state has not changed.
			// Keep the compact representation canonical at every reduction boundary.
			facts.less_equal.SortUnique();
			facts.less_than.SortUnique();
			facts.nonzero.SortUnique();
			facts.not_equal_const.SortUnique();

			if (!facts.less_equal.empty())
			{
				bool changed = false;
				do
				{
					changed = false;
					for (const auto& relation: facts.less_equal)
					{
						const TermId    lhs         = CanonicalAlias(relation.first, facts);
						const TermId    rhs         = CanonicalAlias(relation.second, facts);
						const Interval* left_known  = facts.intervals.Get(lhs);
						const Interval* right_known = facts.intervals.Get(rhs);
						const bool      has_left    = left_known && left_known->known;
						const bool      has_right   = right_known && right_known->known;
						if (!has_left && !has_right)
							continue;
						auto declared_place_interval = [&](TermId term) -> Interval
						{
							const Term* node = m_terms.Get(term);
							if (!node
							    || (node->operation != TermOperation::Place
							        && node->operation != TermOperation::Opaque))
								return Interval::Unknown();
							const VerificationType* type = Type(term);
							return type ? DeclaredInterval(*type) : Interval::Unknown();
						};
						Interval left  = has_left ? *left_known : declared_place_interval(lhs);
						Interval right = has_right ? *right_known : declared_place_interval(rhs);
						if (!left.known || !right.known)
							continue;
						const Int128 left_upper = std::min(left.upper, right.upper);
						if (left.lower <= left_upper && left_upper < left.upper)
						{
							left.upper = left_upper;
							facts.intervals.Set(lhs, left);
							changed = true;
						}
						const Int128 right_lower = std::max(right.lower, left.lower);
						if (right_lower <= right.upper && right_lower > right.lower)
						{
							right.lower = right_lower;
							facts.intervals.Set(rhs, right);
							changed = true;
						}
					}
				}
				while (changed);
			}
			if (facts.intervals.Version() != facts.last_iv_to_cong_ver)
			{
				facts.intervals.ForEach(
					[&](TermId term, const Interval& interval)
					{
						if (interval.known && interval.lower == interval.upper
						    && FitsNonnegativeU64(interval.lower))
							facts.congruences.Set(
								term,
								Congruence::Exact(static_cast<std::uint64_t>(interval.lower))
							);
						if (interval.known && (interval.lower > 0 || interval.upper < 0))
							InsertSortedUnique(facts.nonzero, term);
					}
				);
				facts.last_iv_to_cong_ver = facts.intervals.Version();
			}
			const std::uint64_t iv_after_step2 = facts.intervals.Version();
			if (facts.congruences.Version() != facts.last_cong_to_iv_ver
			    || facts.intervals.Version() != facts.last_cong_iv_ver)
			{
				facts.congruences.ForEach(
					[&](TermId term, const Congruence& congruence)
					{
						if (!congruence.known)
							return;
						Interval interval = facts.intervals.Get(term) ? *facts.intervals.Get(term)
						                                              : Interval::Unknown();
						if (!interval.known)
							if (const VerificationType* type = Type(term))
								interval = DeclaredInterval(*type);
						if (!interval.known)
							return;
						if (congruence.modulus == 0)
						{
							const Int128 residue = static_cast<Int128>(congruence.residue);
							if (residue >= interval.lower && residue <= interval.upper)
								facts.intervals.Set(term, Interval::Exact(residue));
							return;
						}
						if (!FitsNonnegativeU64(interval.lower) || !FitsNonnegativeU64(interval.upper))
							return;
						const std::uint64_t iv_lower        = static_cast<std::uint64_t>(interval.lower);
						const std::uint64_t iv_upper        = static_cast<std::uint64_t>(interval.upper);
						const std::uint64_t modulus         = congruence.modulus;
						const std::uint64_t residue         = congruence.residue % modulus;
						const std::uint64_t lower_remainder = iv_lower % modulus;
						const std::uint64_t raise           = lower_remainder <= residue
						                                        ? residue - lower_remainder
						                                        : modulus - (lower_remainder - residue);
						const std::uint64_t upper_remainder = iv_upper % modulus;
						if (iv_lower > std::numeric_limits<std::uint64_t>::max() - raise)
							return;
						const std::uint64_t lower    = iv_lower + raise;
						const std::uint64_t lower_by = upper_remainder >= residue
						                                 ? upper_remainder - residue
						                                 : modulus - (residue - upper_remainder);
						if (iv_upper < lower_by)
							return;
						const std::uint64_t upper = iv_upper - lower_by;
						if (lower <= upper)
						{
							facts.intervals.Set(
								term,
								Interval{true, static_cast<Int128>(lower), static_cast<Int128>(upper)}
							);
							if (lower > 0)
								InsertSortedUnique(facts.nonzero, term);
						}
					}
				);
				facts.last_cong_to_iv_ver = facts.congruences.Version();
				facts.last_cong_iv_ver    = facts.intervals.Version();
			}
			// Eager closure is deliberately a small-domain fast path.  Once a block
			// carries more relations than the affine solver's own 32-constraint
			// budget, repeatedly rebuilding a truncated closure after every store is
			// both expensive and dependent on insertion order.  Local proof queries
			// still use the complete relation graph; later phases may invoke a
			// demand-driven solver for a specific obligation.
			const std::uint64_t iv_before_tighten = facts.intervals.Version();
			const std::size_t   affine_relation_count =
				facts.less_equal.size() + facts.less_than.size();
			if (affine_relation_count >= 2 && affine_relation_count <= 64)
			{
				TightenAffineFacts(facts);
				if (facts.intervals.Version() != iv_before_tighten)
				{
					facts.intervals.ForEach(
						[&](TermId term, const Interval& interval)
						{
							if (interval.known && (interval.lower > 0 || interval.upper < 0))
								InsertSortedUnique(facts.nonzero, term);
						}
					);
				}
			}
			// Only mark reduced if neither the congruence->interval pass nor
			// TightenAffineFacts produced new intervals that a follow-up reduction
			// pass could propagate further through `less_equal` or congruences.
			if (facts.intervals.Version() == iv_after_step2)
			{
				facts.last_reduced_stamp = facts.ReduceStamp();
				facts.has_reduced_stamp  = true;
			}
			else
			{
				facts.has_reduced_stamp = false;
			}
		}

		Facts IRProver::JoinFacts(Facts left, const Facts& right) const
		{
			SmallVector<Facts::RecurrenceUpdate, 16> joined_updates;
			std::size_t left_update = 0;
			std::size_t right_update = 0;
			while (left_update < left.recurrence_updates.size()
			       || right_update < right.recurrence_updates.size())
			{
				const TermId left_term = left_update < left.recurrence_updates.size()
				                           ? left.recurrence_updates[left_update].term
				                           : std::numeric_limits<TermId>::max();
				const TermId right_term = right_update < right.recurrence_updates.size()
				                            ? right.recurrence_updates[right_update].term
				                            : std::numeric_limits<TermId>::max();
				const TermId term = std::min(left_term, right_term);
				const Facts::RecurrenceUpdate first = left_term == term
				                                        ? left.recurrence_updates[left_update++]
				                                        : Facts::RecurrenceUpdate{term, 0, true};
				const Facts::RecurrenceUpdate second = right_term == term
				                                         ? right.recurrence_updates[right_update++]
				                                         : Facts::RecurrenceUpdate{term, 0, true};
				if (first.valid && second.valid && first.delta == second.delta)
				{
					if (first.delta != 0)
						joined_updates.push_back(first);
				}
				else
					joined_updates.push_back(Facts::RecurrenceUpdate{term, 0, false});
			}
			left.recurrence_updates = std::move(joined_updates);
			const bool same_arena   = (left.intervals.ArenaPtr() == right.intervals.ArenaPtr());
			if (same_arena && left.QueryStamp() == right.QueryStamp()
			    && left.live_places.Version() == right.live_places.Version())
			{
				ReduceFacts(left);
				return left;
			}
			SmallVector<std::pair<TermId, TermId>, 32> common_length_bounds;
			if (!same_arena || left.less_than_length.Version() != right.less_than_length.Version())
			{
				left.less_than_length.ForEach(
					[&](TermId index, TermId sequence)
					{
						if (const TermId* direct = right.less_than_length.Get(index);
						    direct && *direct == sequence)
							return;
						if (ProvesTermBelowLength(index, sequence, right))
							InsertSortedUnique(
								common_length_bounds,
								std::pair<TermId, TermId>{index, sequence}
							);
					}
				);
				right.less_than_length.ForEach(
					[&](TermId index, TermId sequence)
					{
						if (const TermId* direct = left.less_than_length.Get(index);
						    direct && *direct == sequence)
							return;
						const std::pair<TermId, TermId> relation{index, sequence};
						if (ProvesTermBelowLength(index, sequence, left))
							InsertSortedUnique(common_length_bounds, relation);
					}
				);
			}
			// Materialize aliases on `left` that disagree with `right` so their
			// inherited bounds join cleanly with `right` without losing precision.
			if (!left.aliases.Empty()
			    && (!same_arena || left.aliases.Version() != right.aliases.Version()))
			{
				for (TermId alias: left.aliases.Keys())
				{
					const TermId* first  = left.aliases.Get(alias);
					const TermId* second = right.aliases.Get(alias);
					if (!first || !second || *first != *second)
						MaterializeAlias(left, alias);
				}
			}
			// Preserve `term <= seq.len` across merges BEFORE `left.intervals` is mutated
			// in-place (otherwise evaluating `term` in `left` sees the already-joined interval
			// instead of `left`'s branch-local `[0, 0]` bound!).
			std::vector<std::pair<TermId, TermId>> joined_at_most_len;
			{
				auto holds_at_most_len_in = [&](TermId term, TermId seq, const Facts& side) -> bool
				{
					const TermId ct = CanonicalAlias(term, side);
					const TermId cs = CanonicalAlias(seq, side);
					if (const TermId* lt = side.less_than_length.Get(ct);
					    lt && CanonicalAlias(*lt, side) == cs)
						return true;
					if (const TermId* le = side.at_most_length.Get(ct);
					    le && CanonicalAlias(*le, side) == cs)
						return true;
					const Interval tiv = EvaluateTerm(ct, side);
					if (tiv.known && tiv.upper <= 0)
						return true;
					const Interval liv = EvaluateLength(cs, side);
					if (tiv.known && liv.known && tiv.upper <= liv.lower)
						return true;
					return false;
				};
				left.less_than_length.ForEach(
					[&](TermId term, TermId first)
					{
						if (holds_at_most_len_in(term, first, right))
							joined_at_most_len.emplace_back(term, CanonicalAlias(first, left));
					}
				);
				left.at_most_length.ForEach(
					[&](TermId term, TermId first)
					{
						if (holds_at_most_len_in(term, first, right))
							joined_at_most_len.emplace_back(term, CanonicalAlias(first, left));
					}
				);
				right.less_than_length.ForEach(
					[&](TermId term, TermId second)
					{
						if (holds_at_most_len_in(term, second, left))
							joined_at_most_len.emplace_back(term, CanonicalAlias(second, right));
					}
				);
				right.at_most_length.ForEach(
					[&](TermId term, TermId second)
					{
						if (holds_at_most_len_in(term, second, left))
							joined_at_most_len.emplace_back(term, CanonicalAlias(second, right));
					}
				);
				if (!right.aliases.Empty())
				{
					right.aliases.ForEach(
						[&](TermId alias, TermId root)
						{
							if (const TermId* lt = right.less_than_length.Get(root);
							    lt && holds_at_most_len_in(alias, *lt, left))
								joined_at_most_len.emplace_back(alias, CanonicalAlias(*lt, right));
							else if (const TermId* le = right.at_most_length.Get(root);
							         le && holds_at_most_len_in(alias, *le, left))
								joined_at_most_len.emplace_back(alias, CanonicalAlias(*le, right));
						}
					);
				}
			}
			// Preserve `a <= b` across merges when one branch holds it relationally and the
			// other branch proves it via a constant endpoint (e.g. `if (x >= pos) x = 0;` =>
			// `x <= pos`), and joining intervals alone would lose the ordering.
			std::vector<std::pair<TermId, TermId>> joined_less_equal;
			if (!same_arena || left.less_equal.Version() != right.less_equal.Version())
			{
				auto is_atomic_term = [&](TermId tid) -> bool
				{
					const Term* t = m_terms.Get(tid);
					return t && (t->operation == TermOperation::Place
					             || t->operation == TermOperation::Length);
				};
				auto holds_le_by_const_iv = [&](TermId a, TermId b, const Facts& side,
				                                const Facts& rel_side) -> bool
				{
					if (a == b || !is_atomic_term(a) || !is_atomic_term(b))
						return false;
					const TermId ca = CanonicalAlias(a, side);
					const TermId cb = CanonicalAlias(b, side);
					if (ca == cb)
						return true;
					const Interval aiv = EvaluateTerm(ca, side);
					const Interval biv = EvaluateTerm(cb, side);
					if (!aiv.known || !biv.known || aiv.upper > biv.lower)
						return false;
					if (aiv.lower != aiv.upper && biv.lower != biv.upper)
						return false;
					const Interval raiv = EvaluateTerm(CanonicalAlias(a, rel_side), rel_side);
					const Interval rbiv = EvaluateTerm(CanonicalAlias(b, rel_side), rel_side);
					if (!raiv.known || !rbiv.known)
						return true;
					const Interval ja = JoinIntervals(aiv, raiv);
					const Interval jb = JoinIntervals(biv, rbiv);
					return !ja.known || !jb.known || ja.upper > jb.lower;
				};
				auto holds_le_rel = [&](TermId a, TermId b, const Facts& side) -> bool
				{
					const TermId ca = CanonicalAlias(a, side);
					const TermId cb = CanonicalAlias(b, side);
					if (ca == cb)
						return true;
					return std::binary_search(
						       side.less_equal.begin(),
						       side.less_equal.end(),
						       std::pair<TermId, TermId>{ca, cb})
					    || std::binary_search(
						       side.less_than.begin(),
						       side.less_than.end(),
						       std::pair<TermId, TermId>{ca, cb});
				};
				std::size_t added_const_iv = 0;
				for (const auto& [a, b]: left.less_equal)
				{
					if (holds_le_rel(a, b, right))
						joined_less_equal.emplace_back(a, b);
					else if (added_const_iv < 8 && holds_le_by_const_iv(a, b, right, left))
					{
						joined_less_equal.emplace_back(a, b);
						++added_const_iv;
					}
				}
				for (const auto& [a, b]: right.less_equal)
				{
					if (!is_atomic_term(a) || !is_atomic_term(b))
						continue;
					if (holds_le_rel(a, b, left))
						joined_less_equal.emplace_back(a, b);
					else if (added_const_iv < 8 && holds_le_by_const_iv(a, b, left, right))
					{
						joined_less_equal.emplace_back(a, b);
						++added_const_iv;
					}
				}
			}
			const bool right_no_aliases = right.aliases.Empty();
			{
				const std::size_t rn = right.live_places.ChunkCount();
				for (std::size_t c = 0; c < rn; ++c)
				{
					const auto ri = right.live_places.ChunkIndex(c);
					if (ri == CowTable<std::uint8_t>::Arena::InvalidIndex)
						continue;
					if (same_arena && left.live_places.ChunkIndex(c) == ri)
						continue;
					std::uint64_t missing = right.live_places.ChunkMask(c) & ~left.live_places.ChunkMask(c);
					const TermId  base    = static_cast<TermId>(c * 64u);
					while (missing != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(missing));
						left.live_places.Set(base + slot, 1);
						missing &= (missing - 1);
					}
				}
			}

			auto join_cow_skip_same = [&](auto& ltab, const auto& rtab, auto&& on_term)
			{
				const std::size_t ln = ltab.ChunkCount();
				for (std::size_t c = 0; c < ln; ++c)
				{
					const auto li = ltab.ChunkIndex(c);
					if (li == std::decay_t<decltype(ltab)>::Arena::InvalidIndex)
						continue;
					if (right_no_aliases && same_arena && li == rtab.ChunkIndex(c))
						continue;
					std::uint64_t mask = ltab.ChunkMask(c);
					const TermId  base = static_cast<TermId>(c * 64u);
					while (mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(mask));
						on_term(base + slot);
						mask &= (mask - 1);
					}
				}
			};
			join_cow_skip_same(
				left.intervals,
				right.intervals,
				[&](TermId term)
				{
					const Interval* first  = left.intervals.Get(term);
					const TermId    r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const Interval* second = right.intervals.Get(r_term);
					if (!first || !first->known || !second || !second->known)
						left.intervals.Erase(term);
					else
						left.intervals.Set(term, JoinIntervals(*first, *second));
				}
			);
			join_cow_skip_same(
				left.float_ranges,
				right.float_ranges,
				[&](TermId term)
				{
					const FloatRange* first  = left.float_ranges.Get(term);
					const TermId      r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const FloatRange* second = right.float_ranges.Get(r_term);
					if (!first || !first->Known() || !second || !second->Known())
						left.float_ranges.Erase(term);
					else
					{
						const FloatRange joined = JoinFloatRanges(*first, *second);
						if (joined.Known())
							left.float_ranges.Set(term, joined);
						else
							left.float_ranges.Erase(term);
					}
				}
			);
			join_cow_skip_same(
				left.congruences,
				right.congruences,
				[&](TermId term)
				{
					const Congruence* first  = left.congruences.Get(term);
					const TermId      r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const Congruence* second = right.congruences.Get(r_term);
					if (!first || !second)
					{
						left.congruences.Erase(term);
						return;
					}
					const Congruence joined = JoinCongruences(*first, *second);
					if (joined.known)
						left.congruences.Set(term, joined);
					else
						left.congruences.Erase(term);
				}
			);
			{
				const std::size_t ln = left.region_intervals.ChunkCount();
				for (std::size_t c = 0; c < ln; ++c)
				{
					const auto li = left.region_intervals.ChunkIndex(c);
					if (li == CowTable<Interval>::Arena::InvalidIndex)
						continue;
					if (same_arena && li == right.region_intervals.ChunkIndex(c))
						continue;
					std::uint64_t mask = left.region_intervals.ChunkMask(c);
					const TermId  base = static_cast<TermId>(c * 64u);
					while (mask != 0)
					{
						const unsigned  slot   = static_cast<unsigned>(__builtin_ctzll(mask));
						const TermId    region = base + slot;
						const Interval* first  = left.region_intervals.Get(region);
						const Interval* second = right.region_intervals.Get(region);
						if (!first || !first->known || !second || !second->known)
							left.region_intervals.Erase(region);
						else
							left.region_intervals.Set(region, JoinIntervals(*first, *second));
						mask &= (mask - 1);
					}
				}
			}
			join_cow_skip_same(
				left.value_sources,
				right.value_sources,
				[&](TermId term)
				{
					const TermId* first  = left.value_sources.Get(term);
					const TermId  r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const TermId* second = right.value_sources.Get(r_term);
					if (!first || !second || *first != *second)
						left.value_sources.Erase(term);
				}
			);
			const bool left_no_aliases = left.aliases.Empty();
			join_cow_skip_same(
				left.less_than_length,
				right.less_than_length,
				[&](TermId term)
				{
					const TermId* first  = left.less_than_length.Get(term);
					const TermId  r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const TermId* second = right.less_than_length.Get(r_term);
					if (!first || !second
					    || (left_no_aliases ? *first : CanonicalAlias(*first, left))
					           != (right_no_aliases ? *second : CanonicalAlias(*second, right)))
						left.less_than_length.Erase(term);
				}
			);
			join_cow_skip_same(
				left.at_most_length,
				right.at_most_length,
				[&](TermId term)
				{
					const TermId* first  = left.at_most_length.Get(term);
					const TermId  r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const TermId* second = right.at_most_length.Get(r_term);
					if (!first || !second
					    || (left_no_aliases ? *first : CanonicalAlias(*first, left))
					           != (right_no_aliases ? *second : CanonicalAlias(*second, right)))
						left.at_most_length.Erase(term);
				}
			);
			for (const auto& [term, seq]: joined_at_most_len)
				left.at_most_length.Set(term, seq);
			if (right_no_aliases)
			{
				IntersectSorted(left.less_equal, right.less_equal);
				IntersectSorted(left.less_than, right.less_than);
				IntersectSorted(left.nonzero, right.nonzero);
				IntersectSorted(left.not_equal_const, right.not_equal_const);
				IntersectSorted(left.not_equal, right.not_equal);
			}
			else
			{
				left.less_equal.EraseIf(
					[&](const auto& rel)
					{
						const TermId r_first  = CanonicalAlias(rel.first, right);
						const TermId r_second = CanonicalAlias(rel.second, right);
						return r_first != r_second
						    && !std::binary_search(
								   right.less_equal.begin(),
								   right.less_equal.end(),
								   std::pair<TermId, TermId>{r_first, r_second}
							   );
					}
				);
				left.less_than.EraseIf(
					[&](const auto& rel)
					{
						const TermId r_first  = CanonicalAlias(rel.first, right);
						const TermId r_second = CanonicalAlias(rel.second, right);
						return !std::binary_search(
							right.less_than.begin(),
							right.less_than.end(),
							std::pair<TermId, TermId>{r_first, r_second}
						);
					}
				);
				left.nonzero.EraseIf(
					[&](TermId term)
					{
						const TermId r_term = CanonicalAlias(term, right);
						return !std::binary_search(
							right.nonzero.begin(),
							right.nonzero.end(),
							r_term
						);
					}
				);
				left.not_equal_const.EraseIf(
					[&](const auto& entry)
					{
						const TermId r_term = CanonicalAlias(entry.first, right);
						return !std::binary_search(
							right.not_equal_const.begin(),
							right.not_equal_const.end(),
							std::pair<TermId, Int128>{r_term, entry.second}
						);
					}
				);
				left.not_equal.EraseIf(
					[&](const auto& entry)
					{
						const TermId a = CanonicalAlias(entry.first, right);
						const TermId b = CanonicalAlias(entry.second, right);
						const auto   p = std::pair<TermId, TermId>{std::min(a, b), std::max(a, b)};
						return !std::binary_search(
							right.not_equal.begin(),
							right.not_equal.end(),
							p
						);
					}
				);
			}
			for (const auto& [a, b]: joined_less_equal)
				InsertSortedUnique(left.less_equal, std::pair<TermId, TermId>{a, b});
			join_cow_skip_same(
				left.minimum_lengths,
				right.minimum_lengths,
				[&](TermId term)
				{
					const std::uint64_t* first  = left.minimum_lengths.Get(term);
					const TermId         r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const std::uint64_t* second = right.minimum_lengths.Get(r_term);
					if (!first || !second)
						left.minimum_lengths.Erase(term);
					else
						left.minimum_lengths.Set(term, std::min(*first, *second));
				}
			);
			join_cow_skip_same(
				left.length_intervals,
				right.length_intervals,
				[&](TermId term)
				{
					const Interval* first  = left.length_intervals.Get(term);
					const TermId    r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const Interval* second = right.length_intervals.Get(r_term);
					if (!first || !first->known || !second || !second->known)
						left.length_intervals.Erase(term);
					else
						left.length_intervals.Set(term, JoinIntervals(*first, *second));
				}
			);
			join_cow_skip_same(
				left.length_sources,
				right.length_sources,
				[&](TermId term)
				{
					const TermId* first  = left.length_sources.Get(term);
					const TermId  r_term = right_no_aliases ? term : CanonicalAlias(term, right);
					const TermId* second = right.length_sources.Get(r_term);
					if (!first || !second || *first != *second)
						left.length_sources.Erase(term);
				}
			);
			for (const auto& relation: common_length_bounds)
				left.less_than_length.Set(relation.first, relation.second);
			left.element_facts.EraseIf(
				[&](const Facts::ElementFact& ef)
				{
					const TermId r_seq = right_no_aliases ? ef.sequence : CanonicalAlias(ef.sequence, right);
					const TermId r_idx = right_no_aliases ? ef.index : CanonicalAlias(ef.index, right);
					const TermId r_val = right_no_aliases ? ef.value : CanonicalAlias(ef.value, right);
					return !std::any_of(
						right.element_facts.begin(),
						right.element_facts.end(),
						[&](const Facts::ElementFact& other)
						{
							return (right_no_aliases ? other.sequence
							                         : CanonicalAlias(other.sequence, right))
							           == r_seq
							    && (right_no_aliases ? other.index
							                         : CanonicalAlias(other.index, right))
							           == r_idx
							    && (right_no_aliases ? other.value
							                         : CanonicalAlias(other.value, right))
							           == r_val
							    && other.region == ef.region;
						}
					);
				}
			);
			left.forall_facts.EraseIf(
				[&](const Facts::ForallFact& ff)
				{
					const TermId r_lo = right_no_aliases ? ff.lo : CanonicalAlias(ff.lo, right);
					const TermId r_hi = right_no_aliases ? ff.hi : CanonicalAlias(ff.hi, right);
					return !std::any_of(
						right.forall_facts.begin(),
						right.forall_facts.end(),
						[&](const Facts::ForallFact& other)
						{
							return (right_no_aliases ? other.lo : CanonicalAlias(other.lo, right))
							           == r_lo
							    && (right_no_aliases ? other.hi : CanonicalAlias(other.hi, right))
							           == r_hi
							    && other.body == ff.body && other.owner == ff.owner
							    && other.var_place == ff.var_place
							    && other.inclusive == ff.inclusive;
						}
					);
				}
			);
			left.disjunctions.EraseIf(
				[&](const auto& dj)
				{
					return !std::binary_search(
						right.disjunctions.begin(),
						right.disjunctions.end(),
						dj
					);
				}
			);
			ReduceFacts(left);
			return left;
		}

		template<typename T, typename Equal>
		bool TablesEqual(const CowTable<T>& left, const CowTable<T>& right, Equal equal)
		{
			const bool same_arena = (left.ArenaPtr() == right.ArenaPtr());
			if (same_arena && left.Version() == right.Version())
				return true;
			const std::size_t n = std::max(left.ChunkCount(), right.ChunkCount());
			for (std::size_t c = 0; c < n; ++c)
			{
				const auto li = left.ChunkIndex(c);
				const auto ri = right.ChunkIndex(c);
				if (same_arena && li == ri)
					continue;
				const std::uint64_t lm = left.ChunkMask(c);
				const std::uint64_t rm = right.ChunkMask(c);
				if (lm != rm)
					return false;
				if (lm == 0)
					continue;
				const auto& lv = left.ChunkValues(li);
				const auto& rv = right.ChunkValues(ri);
				for (std::uint64_t m = lm; m != 0; m &= (m - 1))
				{
					const unsigned slot = static_cast<unsigned>(__builtin_ctzll(m));
					if (!equal(lv[slot], rv[slot]))
						return false;
				}
			}
			return true;
		}

		bool IRProver::FactsEqual(const Facts& left, const Facts& right) const
		{
			auto interval_equal = [](const Interval& first, const Interval& second)
			{
				return first.known == second.known && first.lower == second.lower
				    && first.upper == second.upper;
			};
			auto set_equal = [](const auto& first, const auto& second)
			{
				return first.size() == second.size()
				    && std::equal(first.begin(), first.end(), second.begin());
			};
			return TablesEqual(left.intervals, right.intervals, interval_equal)
			    && TablesEqual(left.float_ranges, right.float_ranges, FloatRangeEqual)
			    && TablesEqual(
				   left.congruences,
				   right.congruences,
				   [](const Congruence& first, const Congruence& second)
				   {
					   return first.known == second.known && first.modulus == second.modulus
					       && first.residue == second.residue;
				   }
				   )
			    && TablesEqual(left.region_intervals, right.region_intervals, interval_equal)
			    && TablesEqual(
				   left.value_sources,
				   right.value_sources,
				   std::equal_to<TermId>{}
				   )
			    && TablesEqual(
				   left.aliases,
				   right.aliases,
				   std::equal_to<TermId>{}
				   )
			    && TablesEqual(
					   left.at_most_length,
					   right.at_most_length,
					   std::equal_to<TermId>{}
				   )
			    && TablesEqual(
					   left.less_than_length,
					   right.less_than_length,
					   std::equal_to<TermId>{}
				   )
			    && set_equal(left.less_equal, right.less_equal)
			    && set_equal(left.less_than, right.less_than)
			    && TablesEqual(
					   left.minimum_lengths,
					   right.minimum_lengths,
					   std::equal_to<std::uint64_t>{}
				   )
			    && TablesEqual(left.length_intervals, right.length_intervals, interval_equal)
			    && TablesEqual(
					   left.length_sources,
					   right.length_sources,
					   std::equal_to<TermId>{}
				   )
			    && set_equal(left.nonzero, right.nonzero)
			    && set_equal(left.not_equal_const, right.not_equal_const)
			    && set_equal(left.not_equal, right.not_equal)
			    && set_equal(left.element_facts, right.element_facts)
			    && set_equal(left.forall_facts, right.forall_facts)
			    && set_equal(left.disjunctions, right.disjunctions)
			    && set_equal(left.recurrence_updates, right.recurrence_updates);
		}

		Facts IRProver::WidenFacts(const Facts& previous, Facts next) const
		{
			next = JoinFacts(previous, std::move(next));
			auto widen_interval_table = [](const auto& prev_table, auto& next_table)
			{
				const std::size_t shared_chunks =
					std::min(prev_table.ChunkCount(), next_table.ChunkCount());
				for (std::size_t chunk = 0; chunk < shared_chunks; ++chunk)
				{
					const auto prev_idx = prev_table.ChunkIndex(chunk);
					const auto next_idx = next_table.ChunkIndex(chunk);
					if (prev_idx == next_idx || prev_idx == ChunkArena<Interval>::InvalidIndex
					    || next_idx == ChunkArena<Interval>::InvalidIndex)
						continue;
					std::uint64_t mask = prev_table.ChunkMask(chunk) & next_table.ChunkMask(chunk);
					if (mask == 0)
						continue;
					const auto&  prev_vals = prev_table.ChunkValues(prev_idx);
					const auto&  next_vals = next_table.ChunkValues(next_idx);
					const TermId base      = static_cast<TermId>(chunk * 64);
					while (mask != 0)
					{
						const unsigned  slot = static_cast<unsigned>(__builtin_ctzll(mask));
						const Interval& old_iv = prev_vals[slot];
						const Interval& cur_iv = next_vals[slot];
						if (cur_iv.lower < old_iv.lower || cur_iv.upper > old_iv.upper)
							next_table.Erase(base + slot);
						mask &= (mask - 1);
					}
				}
			};
			widen_interval_table(previous.intervals, next.intervals);
			{
				const std::size_t shared_chunks =
					std::min(previous.float_ranges.ChunkCount(), next.float_ranges.ChunkCount());
				for (std::size_t chunk = 0; chunk < shared_chunks; ++chunk)
				{
					const auto prev_idx = previous.float_ranges.ChunkIndex(chunk);
					const auto next_idx = next.float_ranges.ChunkIndex(chunk);
					if (prev_idx == next_idx || prev_idx == ChunkArena<FloatRange>::InvalidIndex
					    || next_idx == ChunkArena<FloatRange>::InvalidIndex)
						continue;
					std::uint64_t mask =
						previous.float_ranges.ChunkMask(chunk) & next.float_ranges.ChunkMask(chunk);
					if (mask == 0)
						continue;
					const auto&  prev_vals = previous.float_ranges.ChunkValues(prev_idx);
					const auto&  next_vals = next.float_ranges.ChunkValues(next_idx);
					const TermId base      = static_cast<TermId>(chunk * 64);
					while (mask != 0)
					{
						const unsigned    slot    = static_cast<unsigned>(__builtin_ctzll(mask));
						const FloatRange& old_fr  = prev_vals[slot];
						FloatRange        widened = next_vals[slot];
						bool              changed = false;
						if (old_fr.has_lower && widened.has_lower && widened.lower < old_fr.lower)
						{
							widened.has_lower = false;
							widened.lower     = 0.0;
							widened.finite    = false;
							changed           = true;
						}
						if (old_fr.has_upper && widened.has_upper && widened.upper > old_fr.upper)
						{
							widened.has_upper = false;
							widened.upper     = 0.0;
							widened.finite    = false;
							changed           = true;
						}
						if (changed)
						{
							if (widened.Known())
								next.float_ranges.Set(base + slot, widened);
							else
								next.float_ranges.Erase(base + slot);
						}
						mask &= (mask - 1);
					}
				}
			}
			widen_interval_table(previous.region_intervals, next.region_intervals);
			widen_interval_table(previous.length_intervals, next.length_intervals);
			{
				const std::size_t shared_chunks =
					std::min(previous.minimum_lengths.ChunkCount(), next.minimum_lengths.ChunkCount());
				for (std::size_t chunk = 0; chunk < shared_chunks; ++chunk)
				{
					const auto prev_idx = previous.minimum_lengths.ChunkIndex(chunk);
					const auto next_idx = next.minimum_lengths.ChunkIndex(chunk);
					if (prev_idx == next_idx || prev_idx == ChunkArena<std::uint64_t>::InvalidIndex
					    || next_idx == ChunkArena<std::uint64_t>::InvalidIndex)
						continue;
					std::uint64_t mask = previous.minimum_lengths.ChunkMask(chunk)
					                   & next.minimum_lengths.ChunkMask(chunk);
					if (mask == 0)
						continue;
					const auto&  prev_vals = previous.minimum_lengths.ChunkValues(prev_idx);
					const auto&  next_vals = next.minimum_lengths.ChunkValues(next_idx);
					const TermId base      = static_cast<TermId>(chunk * 64);
					while (mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(mask));
						if (next_vals[slot] < prev_vals[slot])
							next.minimum_lengths.Erase(base + slot);
						mask &= (mask - 1);
					}
				}
			}
			ReduceFacts(next);
			return next;
		}

		Facts IRProver::NarrowFacts(const Facts& previous, Facts next) const
		{
			Facts result = previous;
			auto narrow_interval_table =
				[](const auto& prev_table, const auto& next_table, auto& dst_table)
			{
				const std::size_t chunks = next_table.ChunkCount();
				for (std::size_t chunk = 0; chunk < chunks; ++chunk)
				{
					const auto next_idx = next_table.ChunkIndex(chunk);
					if (next_idx == ChunkArena<Interval>::InvalidIndex)
						continue;
					const auto prev_idx = prev_table.ChunkIndex(chunk);
					if (prev_idx == next_idx)
						continue;
					std::uint64_t mask = next_table.ChunkMask(chunk);
					if (mask == 0)
						continue;
					const auto&         next_vals = next_table.ChunkValues(next_idx);
					const std::uint64_t prev_mask =
						prev_idx != ChunkArena<Interval>::InvalidIndex
							? prev_table.ChunkMask(chunk)
							: 0;
					const auto* prev_vals = prev_idx != ChunkArena<Interval>::InvalidIndex
					                          ? &prev_table.ChunkValues(prev_idx)
					                          : nullptr;
					const TermId base = static_cast<TermId>(chunk * 64);
					while (mask != 0)
					{
						const unsigned  slot      = static_cast<unsigned>(__builtin_ctzll(mask));
						const Interval& candidate = next_vals[slot];
						if (candidate.known)
						{
							const bool has_old =
								prev_vals != nullptr && (prev_mask & (std::uint64_t{1} << slot)) != 0
								&& (*prev_vals)[slot].known;
							dst_table.Set(
								base + slot,
								has_old ? IntersectIntervals((*prev_vals)[slot], candidate)
								        : candidate
							);
						}
						mask &= (mask - 1);
					}
				}
			};
			narrow_interval_table(previous.intervals, next.intervals, result.intervals);
			{
				const std::size_t chunks = next.float_ranges.ChunkCount();
				for (std::size_t chunk = 0; chunk < chunks; ++chunk)
				{
					const auto next_idx = next.float_ranges.ChunkIndex(chunk);
					if (next_idx == ChunkArena<FloatRange>::InvalidIndex)
						continue;
					const auto prev_idx = previous.float_ranges.ChunkIndex(chunk);
					if (prev_idx == next_idx)
						continue;
					std::uint64_t mask = next.float_ranges.ChunkMask(chunk);
					if (mask == 0)
						continue;
					const auto&         next_vals = next.float_ranges.ChunkValues(next_idx);
					const std::uint64_t prev_mask =
						prev_idx != ChunkArena<FloatRange>::InvalidIndex
							? previous.float_ranges.ChunkMask(chunk)
							: 0;
					const auto* prev_vals = prev_idx != ChunkArena<FloatRange>::InvalidIndex
					                          ? &previous.float_ranges.ChunkValues(prev_idx)
					                          : nullptr;
					const TermId base = static_cast<TermId>(chunk * 64);
					while (mask != 0)
					{
						const unsigned    slot      = static_cast<unsigned>(__builtin_ctzll(mask));
						const FloatRange& candidate = next_vals[slot];
						if (candidate.Known())
						{
							const bool has_old =
								prev_vals != nullptr && (prev_mask & (std::uint64_t{1} << slot)) != 0
								&& (*prev_vals)[slot].Known();
							result.float_ranges.Set(
								base + slot,
								has_old ? IntersectFloatRanges((*prev_vals)[slot], candidate)
								        : candidate
							);
						}
						mask &= (mask - 1);
					}
				}
			}
			{
				const std::size_t chunks = next.congruences.ChunkCount();
				for (std::size_t chunk = 0; chunk < chunks; ++chunk)
				{
					const auto next_idx = next.congruences.ChunkIndex(chunk);
					if (next_idx == ChunkArena<Congruence>::InvalidIndex)
						continue;
					const auto prev_idx = previous.congruences.ChunkIndex(chunk);
					if (prev_idx == next_idx)
						continue;
					std::uint64_t mask = next.congruences.ChunkMask(chunk);
					if (mask == 0)
						continue;
					const auto&         next_vals = next.congruences.ChunkValues(next_idx);
					const std::uint64_t prev_mask =
						prev_idx != ChunkArena<Congruence>::InvalidIndex
							? previous.congruences.ChunkMask(chunk)
							: 0;
					const auto* prev_vals = prev_idx != ChunkArena<Congruence>::InvalidIndex
					                          ? &previous.congruences.ChunkValues(prev_idx)
					                          : nullptr;
					const TermId base = static_cast<TermId>(chunk * 64);
					while (mask != 0)
					{
						const unsigned    slot      = static_cast<unsigned>(__builtin_ctzll(mask));
						const Congruence& candidate = next_vals[slot];
						const Congruence* old =
							(prev_vals != nullptr && (prev_mask & (std::uint64_t{1} << slot)) != 0)
								? &(*prev_vals)[slot]
								: nullptr;
						if (candidate.known && !(old && old->known && old->modulus == 0))
						{
							if (!old || !old->known || candidate.modulus == 0)
								result.congruences.Set(base + slot, candidate);
							else if (candidate.modulus > 1 && old->modulus > 1
							         && candidate.modulus % old->modulus == 0
							         && candidate.residue % old->modulus
							                == old->residue % old->modulus)
								result.congruences.Set(base + slot, candidate);
						}
						mask &= (mask - 1);
					}
				}
			}
			narrow_interval_table(
				previous.region_intervals,
				next.region_intervals,
				result.region_intervals
			);
			{
				const std::size_t chunks = next.live_places.ChunkCount();
				for (std::size_t chunk = 0; chunk < chunks; ++chunk)
				{
					const auto next_idx = next.live_places.ChunkIndex(chunk);
					if (next_idx == ChunkArena<std::uint8_t>::InvalidIndex
					    || next_idx == result.live_places.ChunkIndex(chunk))
						continue;
					std::uint64_t add_mask =
						next.live_places.ChunkMask(chunk) & ~result.live_places.ChunkMask(chunk);
					const TermId base = static_cast<TermId>(chunk * 64);
					while (add_mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(add_mask));
						result.live_places.Set(base + slot, 1);
						add_mask &= (add_mask - 1);
					}
				}
			}
			auto fill_missing_term_table = [](const auto& src_table, auto& dst_table)
			{
				const std::size_t chunks = src_table.ChunkCount();
				for (std::size_t chunk = 0; chunk < chunks; ++chunk)
				{
					const auto src_idx = src_table.ChunkIndex(chunk);
					if (src_idx == ChunkArena<TermId>::InvalidIndex
					    || src_idx == dst_table.ChunkIndex(chunk))
						continue;
					std::uint64_t add_mask =
						src_table.ChunkMask(chunk) & ~dst_table.ChunkMask(chunk);
					if (add_mask == 0)
						continue;
					const auto&  src_vals = src_table.ChunkValues(src_idx);
					const TermId base     = static_cast<TermId>(chunk * 64);
					while (add_mask != 0)
					{
						const unsigned slot = static_cast<unsigned>(__builtin_ctzll(add_mask));
						dst_table.Set(base + slot, src_vals[slot]);
						add_mask &= (add_mask - 1);
					}
				}
			};
			fill_missing_term_table(next.value_sources, result.value_sources);
			if (!next.aliases.Empty())
			{
				next.aliases.ForEach(
					[&](TermId term, TermId root)
					{
						if (!result.aliases.Get(term) && root != term && !result.aliases.Get(root))
						{
							const bool has_children = result.aliases.ForEachUntil(
								[&](TermId, TermId other_root) { return other_root == term; }
							);
							if (!has_children)
								result.aliases.Set(term, root);
						}
					}
				);
			}
			for (const auto& relation: next.less_equal)
				InsertSortedUnique(result.less_equal, relation);
			for (const auto& relation: next.less_than)
				InsertSortedUnique(result.less_than, relation);
			fill_missing_term_table(next.less_than_length, result.less_than_length);
			fill_missing_term_table(next.at_most_length, result.at_most_length);
			{
				const std::size_t chunks = next.minimum_lengths.ChunkCount();
				for (std::size_t chunk = 0; chunk < chunks; ++chunk)
				{
					const auto next_idx = next.minimum_lengths.ChunkIndex(chunk);
					if (next_idx == ChunkArena<std::uint64_t>::InvalidIndex
					    || next_idx == previous.minimum_lengths.ChunkIndex(chunk))
						continue;
					std::uint64_t mask = next.minimum_lengths.ChunkMask(chunk);
					if (mask == 0)
						continue;
					const auto&         next_vals = next.minimum_lengths.ChunkValues(next_idx);
					const auto          prev_idx  = previous.minimum_lengths.ChunkIndex(chunk);
					const std::uint64_t prev_mask =
						prev_idx != ChunkArena<std::uint64_t>::InvalidIndex
							? previous.minimum_lengths.ChunkMask(chunk)
							: 0;
					const auto* prev_vals = prev_idx != ChunkArena<std::uint64_t>::InvalidIndex
					                          ? &previous.minimum_lengths.ChunkValues(prev_idx)
					                          : nullptr;
					const TermId base = static_cast<TermId>(chunk * 64);
					while (mask != 0)
					{
						const unsigned      slot      = static_cast<unsigned>(__builtin_ctzll(mask));
						const std::uint64_t candidate = next_vals[slot];
						const bool          has_old =
							prev_vals != nullptr && (prev_mask & (std::uint64_t{1} << slot)) != 0;
						result.minimum_lengths.Set(
							base + slot,
							has_old ? std::max((*prev_vals)[slot], candidate) : candidate
						);
						mask &= (mask - 1);
					}
				}
			}
			narrow_interval_table(
				previous.length_intervals,
				next.length_intervals,
				result.length_intervals
			);
			fill_missing_term_table(next.length_sources, result.length_sources);
			for (TermId term: next.nonzero)
				InsertSortedUnique(result.nonzero, term);
			for (const auto& entry: next.not_equal_const)
				InsertSortedUnique(result.not_equal_const, entry);
			ReduceFacts(result);
			return result;
		}

		void IRProver::ForgetPlace(
			Facts&                           facts,
			const TermArena::DependencyQuery& dependency
		) const
		{
			auto depends = [&](TermId term) { return m_terms.DependsOn(term, dependency); };
			facts.intervals.EraseIf([&](TermId term, const Interval&) { return depends(term); });
			facts.float_ranges.EraseIf(
				[&](TermId term, const FloatRange&) { return depends(term); }
			);
			facts.congruences.EraseIf(
				[&](TermId term, const Congruence&) { return depends(term); }
			);
			facts.value_sources.EraseIf(
				[&](TermId term, TermId source) { return depends(term) || depends(source); }
			);
			facts.aliases.EraseIf(
				[&](TermId term, TermId root) { return depends(term) || depends(root); }
			);
			facts.less_than_length.EraseIf(
				[&](TermId term, TermId sequence) { return depends(term) || depends(sequence); }
			);
			facts.at_most_length.EraseIf(
				[&](TermId term, TermId sequence) { return depends(term) || depends(sequence); }
			);
			facts.less_equal.EraseIf(
				[&](const auto& rel) { return depends(rel.first) || depends(rel.second); }
			);
			facts.less_than.EraseIf(
				[&](const auto& rel) { return depends(rel.first) || depends(rel.second); }
			);
			facts.minimum_lengths.EraseIf(
				[&](TermId term, std::uint64_t) { return depends(term); }
			);
			facts.length_intervals.EraseIf(
				[&](TermId term, const Interval&) { return depends(term); }
			);
			facts.length_sources.EraseIf(
				[&](TermId term, TermId source) { return depends(term) || depends(source); }
			);
			facts.nonzero.EraseIf(depends);
			facts.not_equal_const.EraseIf([&](const auto& entry) { return depends(entry.first); });
			facts.not_equal.EraseIf(
				[&](const auto& entry) { return depends(entry.first) || depends(entry.second); }
			);
			facts.element_facts.EraseIf(
				[&](const Facts::ElementFact& ef)
				{ return depends(ef.sequence) || depends(ef.index) || depends(ef.value); }
			);
			facts.forall_facts.EraseIf(
				[&](const Facts::ForallFact& ff)
				{
					const bool bound_shadowed =
						ff.owner == dependency.function && ff.var_place == dependency.place;
					return depends(ff.lo) || depends(ff.hi)
					    || (!bound_shadowed && depends(ff.body));
				}
			);
			facts.disjunctions.EraseIf(
				[&](const auto& dj) { return depends(dj.first) || depends(dj.second); }
			);
		}

		Interval ConstElementRangeInterval(const VerificationRegion& region)
		{
			if (!region.has_const_element_range)
				return Interval::Unknown();
			const Int128 lo = region.const_element_min_neg
			                    ? -static_cast<Int128>(region.const_element_min_mag)
			                    : static_cast<Int128>(region.const_element_min_mag);
			const Int128 hi = region.const_element_max_neg
			                    ? -static_cast<Int128>(region.const_element_max_mag)
			                    : static_cast<Int128>(region.const_element_max_mag);
			if (lo > hi)
				return Interval::Unknown();
			return Interval{true, lo, hi};
		}

		Facts IRProver::InitialFacts(const VerificationFunction& function)
		{
			Facts facts(m_fact_storage);
			for (const VerificationSymbol& symbol: function.symbols)
			{
				if (symbol.kind != VerificationSymbolKind::Parameter
				    && symbol.kind != VerificationSymbolKind::Global
				    && symbol.kind != VerificationSymbolKind::EntrySnapshot)
					continue;
				const TermId term = m_terms.Place(function.id, symbol.place);
				facts.live_places.Set(term, 1);
				const VerificationType* type = Type(symbol.type);
				if (!type)
					continue;
				const Interval domain = DeclaredInterval(*type);
				if (domain.known)
					facts.intervals.Set(term, domain);
				if (type->kind == VerificationTypeKind::Slice)
					facts.length_intervals.Set(
						term,
						Interval{
							true,
							0,
							static_cast<Int128>(std::numeric_limits<std::uint64_t>::max()),
						}
					);
				else if (type->kind == VerificationTypeKind::Array)
					facts.length_intervals.Set(
						term,
						Interval::Exact(static_cast<Int128>(type->array_length))
					);
			}
			for (std::size_t place_index = 0; place_index < function.places.size(); ++place_index)
			{
				const VerificationPlace& place = function.places[place_index];
				if (place.parent && InRange(place.symbol, function.symbols.size()))
				{
					const VerificationSymbolKind sym_kind =
						function.symbols[place.symbol.value].kind;
					if (sym_kind == VerificationSymbolKind::Parameter
					    || sym_kind == VerificationSymbolKind::Global
					    || sym_kind == VerificationSymbolKind::EntrySnapshot)
					{
						const TermId field_term = m_terms.Place(
							function.id,
							PlaceId::FromIndex(static_cast<std::uint32_t>(place_index))
						);
						facts.live_places.Set(field_term, 1);
						if (const VerificationType* field_type = Type(place.type))
						{
							const Interval domain = DeclaredInterval(*field_type);
							if (domain.known)
								facts.intervals.Set(field_term, domain);
							if (field_type->kind == VerificationTypeKind::Array)
								facts.length_intervals.Set(
									field_term,
									Interval::Exact(static_cast<Int128>(field_type->array_length))
								);
						}
					}
				}
				if (place.kind != VerificationPlaceKind::Aggregate
				    || !InRange(place.region, function.regions.size())
				    || function.regions[place.region.value].kind
				           != VerificationRegionKind::Automatic)
					continue;
				facts.live_places.Set(
					m_terms.Place(
						function.id,
						PlaceId::FromIndex(static_cast<std::uint32_t>(place_index))
					),
					1
				);
				if (function.regions[place.region.value].has_const_element_range)
					continue;
				// Fixed automatic arrays have the same zero-initialization guarantee as
				// runtime-sized automatic arrays. Nested arrays share their root region;
				// the interval describes scalar leaves only.
				facts.region_intervals.Set(place.region.value, Interval::Exact(0));
				if (const VerificationType* arr_type = Type(place.type);
				    arr_type && arr_type->kind == VerificationTypeKind::Array)
				{
					const VerificationType* elem_type = Type(arr_type->element);
					if (elem_type
					    && (elem_type->kind == VerificationTypeKind::Integer
					        || elem_type->kind == VerificationTypeKind::Bool))
					{
						VerificationTypeId usize_type = VerificationTypeId::Invalid();
						for (std::size_t ti = 0; ti < m_module.types.size(); ++ti)
							if (m_module.types[ti].kind == VerificationTypeKind::Integer
							    && !m_module.types[ti].is_signed
							    && m_module.types[ti].bit_width == 64)
							{
								usize_type = VerificationTypeId::FromIndex(
									static_cast<std::uint32_t>(ti)
								);
								break;
							}
						if (usize_type)
						{
							const TermId extent = m_terms.Intern(Term{
								TermOperation::Constant,
								InvalidTerm,
								InvalidTerm,
								usize_type,
								function.id,
								PlaceId::Invalid(),
								arr_type->array_length,
								false,
							});
							AddZeroInitForall(
								function,
								PlaceId::FromIndex(static_cast<std::uint32_t>(place_index)),
								extent,
								arr_type->element,
								facts
							);
						}
					}
				}
			}
			for (std::size_t region_index = 0; region_index < function.regions.size();
			     ++region_index)
			{
				const Interval const_iv = ConstElementRangeInterval(function.regions[region_index]);
				if (const_iv.known)
					facts.region_intervals.Set(static_cast<std::uint32_t>(region_index), const_iv);
			}
			ReduceFacts(facts);
			return facts;
		}

		std::string SuggestionForObligation(VerificationObligationKind kind)
		{
			switch (kind)
			{
				case VerificationObligationKind::ArithmeticFits:
					return "add a `requires` bound or terminating `if` guard, or use `wrapping { ... }`";
				case VerificationObligationKind::DivisorNonzero:
					return "add `requires divisor != 0` or guard with `if (divisor == 0)`";
				case VerificationObligationKind::SignedDivisionFits:
					return "exclude the `T.min / -1` case with `requires` or an `if` guard, or use `wrapping { ... }`";
				case VerificationObligationKind::ShiftCountInRange:
					return "prove the shift count is non-negative and strictly below the left operand bit width";
				case VerificationObligationKind::ConversionPreservesValue:
					return "prove the source value fits the destination type range, or convert inside `wrapping { ... }`";
				case VerificationObligationKind::ConversionProducesValidEnum:
					return "prove the converted value matches one of the enum's declared cases";
				case VerificationObligationKind::FloatToIntFits:
					return "prove `finite(x)` and range bounds fitting the destination integer type before converting via `trunc`/`floor`/`ceil`/`round`";
				case VerificationObligationKind::IndexInBounds:
					return "add `requires index < seq.len`, a loop invariant, or an `if (index >= seq.len)` guard";
				case VerificationObligationKind::SubSliceInBounds:
					return "prove `start <= end && end <= seq.len` with `requires`, a branch, or a loop invariant";
				case VerificationObligationKind::RequiresClause:
					return "establish the callee's `requires` precondition before the call";
				case VerificationObligationKind::EnsuresClause:
					return "strengthen branches/invariants or update the function's `ensures` postcondition";
				case VerificationObligationKind::Assert:
					return "add an intermediate `assert`, `lemma` call, `requires`, or loop `invariant`";
				case VerificationObligationKind::TerminationDecreases:
					return "ensure the `decreases` measure is >= 0 and strictly decreases each iteration/recursion";
				case VerificationObligationKind::LoopInvariant:
					return "establish the `invariant` before the loop and preserve it on every back edge";
				case VerificationObligationKind::StructInvariant:
					return "prove the field values satisfy the struct's `invariant` before constructing or mutating it";
				case VerificationObligationKind::RefinementHolds:
					return "establish the type's `where` refinement predicate with `requires`, a branch, or an `assert`";
				default: return {};
			}
		}

		IRProver::SmtFallbackOutcome IRProver::RunSmtFallback(
			VerificationObligationKind kind,
			const Facts&               facts,
			const std::function<SmtExprId(
				SmtQuery&,
				const std::function<SmtExprId(TermId)>&,
				const std::function<SmtExprId(TermId)>&
			)>&                        build_goal,
			const std::function<void(
				SmtQuery&,
				const std::function<SmtExprId(TermId)>&,
				const std::function<SmtExprId(TermId)>&,
				bool
			)>&                        add_extra_premises
		)
		{
			SmtFallbackOutcome out;
			if (!m_smt_backend || m_options.smt.rlimit == 0 || m_building_summary
			    || m_unfold_depth > 0 || m_forall_depth > 0
			    || (m_options.cancel_flag
			        && m_options.cancel_flag->load(std::memory_order_relaxed)))
				return out;

			// A wrapping integer operation whose operand intervals provably fit within the
			// declared integer type cannot wrap, so its semantics are identical to exact arithmetic.
			auto wrapping_term_is_exact = [&](const Term& t) -> bool
			{
				if (!t.is_wrapping)
					return true;
				const VerificationType* ty = Type(t.type);
				if (!ty || ty->kind != VerificationTypeKind::Integer || !HasCompactDomain(*ty))
					return false;
				if (t.operation == TermOperation::Convert)
				{
					const Interval iv = EvaluateTerm(t.left, facts);
					return iv.known && FitsType(iv.lower, *ty) && FitsType(iv.upper, *ty);
				}
				if (t.operation == TermOperation::Negate)
				{
					const Interval iv = EvaluateTerm(t.left, facts);
					if (!iv.known)
						return false;
					const auto lo = Sub128(0, iv.upper);
					const auto hi = Sub128(0, iv.lower);
					return lo && hi && FitsType(*lo, *ty) && FitsType(*hi, *ty);
				}
				if (t.operation == TermOperation::Add)
				{
					const Interval a = EvaluateTerm(t.left, facts);
					const Interval b = EvaluateTerm(t.right, facts);
					if (!a.known || !b.known)
						return false;
					const auto lo = Add128(a.lower, b.lower);
					const auto hi = Add128(a.upper, b.upper);
					return lo && hi && FitsType(*lo, *ty) && FitsType(*hi, *ty);
				}
				if (t.operation == TermOperation::Subtract)
				{
					const Interval a = EvaluateTerm(t.left, facts);
					const Interval b = EvaluateTerm(t.right, facts);
					if (!a.known || !b.known)
						return false;
					const auto lo = Sub128(a.lower, b.upper);
					const auto hi = Sub128(a.upper, b.lower);
					return lo && hi && FitsType(*lo, *ty) && FitsType(*hi, *ty);
				}
				if (t.operation == TermOperation::Multiply)
				{
					const Interval a = EvaluateTerm(t.left, facts);
					const Interval b = EvaluateTerm(t.right, facts);
					if (!a.known || !b.known)
						return false;
					const Int128 av[2] = {a.lower, a.upper};
					const Int128 bv[2] = {b.lower, b.upper};
					for (int i = 0; i < 2; ++i)
						for (int j = 0; j < 2; ++j)
						{
							const auto prod = Mul128(av[i], bv[j]);
							if (!prod || !FitsType(*prod, *ty))
								return false;
						}
					return true;
				}
				return false;
			};

			auto is_pure_linear_term = [&](const auto& self, TermId raw_t, unsigned d) -> bool
			{
				if (d > 8 || raw_t == InvalidTerm)
					return false;
				const Term* t = m_terms.Get(CanonicalAlias(raw_t, facts));
				if (!t)
					return false;
				switch (t->operation)
				{
					case TermOperation::Constant:
					case TermOperation::Place:
					case TermOperation::Length:
					case TermOperation::Opaque:
					case TermOperation::SpecCall: return true;
					case TermOperation::Convert:
						{
							const VerificationType* dst = Type(t->type);
							const VerificationType* src = Type(t->left);
							return wrapping_term_is_exact(*t) && dst && src
							    && (dst->kind == VerificationTypeKind::Integer
							        || dst->kind == VerificationTypeKind::Enum)
							    && (src->kind == VerificationTypeKind::Integer
							        || src->kind == VerificationTypeKind::Enum)
							    && self(self, t->left, d + 1);
						}
					case TermOperation::Negate:
						return wrapping_term_is_exact(*t) && self(self, t->left, d + 1);
					case TermOperation::Add:
					case TermOperation::Subtract:
						return wrapping_term_is_exact(*t) && self(self, t->left, d + 1)
						    && self(self, t->right, d + 1);
					case TermOperation::Multiply:
						if (!wrapping_term_is_exact(*t))
							return false;
						{
							const Term* lt = m_terms.Get(CanonicalAlias(t->left, facts));
							const Term* rt = m_terms.Get(CanonicalAlias(t->right, facts));
							if (lt && lt->operation == TermOperation::Constant)
								return self(self, t->right, d + 1);
							if (rt && rt->operation == TermOperation::Constant)
								return self(self, t->left, d + 1);
							return false;
						}
					default: return false;
				}
			};

			// pass_mode:
			//   0 = direct pure-linear slice (value_sources + both_only + reverse value_sources bridge)
			//   1 = pure-linear with bounded per-leaf frontier expansion
			//   2 = focused extra-premises pass WITHOUT spec base-case splits (minimal splits!)
			//   3 = focused extra-premises pass WITH spec base-case splits
			//   4 = full pass (with composite intervals, !=, nonzero, disjunctions, ITE)
			auto run_pass = [&](int pass_mode, SmtFallbackOutcome& pass_out) -> bool
			{
				const bool direct_only       = (pass_mode == 0 || pass_mode == 2 || pass_mode == 3);
				const bool linear_only       = (pass_mode <= 1);
				const bool focused_extra     = (pass_mode == 2 || pass_mode == 3);
				const bool include_spec_base = (pass_mode >= 3);
				pass_out               = SmtFallbackOutcome{};
				SmtQuery query;
				query.obligation_kind = VerificationObligationKindName(kind);

			std::unordered_map<TermId, SmtExprId> term_cache;
			std::unordered_map<TermId, SmtVarId>  leaf_vars;
			std::unordered_set<TermId>            relevant_leaves;
			std::unordered_set<TermId>            expanded_leaves;
			std::unordered_map<std::string, int>  used_names;
			bool                                  has_approximated_leaf = false;
			bool                                  has_ite_or_spec       = false;
			bool                                  translating_goal      = false;

			auto unique_name = [&](std::string base) -> std::string
			{
				if (base.empty())
					base = "v";
				const int count = ++used_names[base];
				return count == 1 ? base : (base + "_" + std::to_string(count));
			};

			auto place_name = [&](const auto& self, FunctionId fid, PlaceId pid) -> std::string
			{
				if (!InRange(fid, m_module.functions.size()))
					return "v";
				const VerificationFunction& fn = m_module.functions[fid.value];
				if (!InRange(pid, fn.places.size()))
					return "v";
				const VerificationPlace& pl = fn.places[pid.value];
				if (pl.parent)
				{
					std::string parent_str = self(self, fid, pl.parent);
					return parent_str + "." + std::to_string(pl.field_index);
				}
				if (InRange(pl.symbol, fn.symbols.size()))
				{
					const VerificationSymbol& sym = fn.symbols[pl.symbol.value];
					if (sym.kind == VerificationSymbolKind::EntrySnapshot && sym.snapshot_of)
						return "old(" + self(self, fid, sym.snapshot_of) + ")";
					if (sym.name)
						return std::string(m_module.String(sym.name));
				}
				return "p" + std::to_string(pid.value);
			};

			auto describe_leaf = [&](const auto& self, TermId tid) -> std::string
			{
				const Term* t = m_terms.Get(tid);
				if (!t)
					return "v";
				if (t->operation == TermOperation::Place)
					return place_name(place_name, t->function, t->place);
				if (t->operation == TermOperation::Length)
					return self(self, CanonicalAlias(t->left, facts)) + ".len";
				if (t->operation == TermOperation::Sequence && t->left != InvalidTerm)
					return self(self, CanonicalAlias(t->left, facts));
				if (t->operation == TermOperation::Element)
					return self(self, CanonicalAlias(t->left, facts)) + "["
					     + self(self, CanonicalAlias(t->right, facts)) + "]";
				if (t->operation == TermOperation::SpecCall
				    && InRange(t->function, m_module.functions.size()))
					return std::string(m_module.String(m_module.functions[t->function.value].name))
					     + "(...)";
				return "v" + std::to_string(tid);
			};

			auto get_or_add_leaf = [&](TermId tid, bool approx) -> SmtExprId
			{
				if (auto it = leaf_vars.find(tid); it != leaf_vars.end())
				{
					relevant_leaves.insert(tid);
					return query.Var(it->second);
				}
				if (approx)
					has_approximated_leaf = true;
				const Term*             t    = m_terms.Get(tid);
				const VerificationType* type = t ? Type(t->type) : nullptr;
				std::uint32_t           bw   = 64;
				bool                    sgn  = false;
				bool                    is_b = false;
				if (t && t->operation == TermOperation::Length)
				{
					bw   = 64;
					sgn  = false;
					is_b = false;
				}
				else if (type)
				{
					if (type->kind == VerificationTypeKind::Bool)
					{
						bw   = 1;
						sgn  = false;
						is_b = true;
					}
					else if (type->kind == VerificationTypeKind::Integer
					         || type->kind == VerificationTypeKind::Enum)
					{
						// Never clamp >126-bit integers to a smaller domain (unsound); leave
						// them unbounded (bw = 0) in SMT instead.
						bw  = type->bit_width <= 126u ? type->bit_width : 0u;
						sgn = type->is_signed;
					}
					else
					{
						has_approximated_leaf = true;
					}
				}
				const std::string name = unique_name(describe_leaf(describe_leaf, tid));
				const SmtVarId    vid  = query.AddVar(name, bw, sgn, is_b);
				leaf_vars.emplace(tid, vid);
				relevant_leaves.insert(tid);
				return query.Var(vid);
			};

			auto is_bool_expr = [&](SmtExprId x) -> bool
			{
				return x != kInvalidSmtExpr
				    && query.Sorts()[query.ExprSort(x)].kind == SmtSortKind::Bool;
			};
			auto as_int_expr = [&](SmtExprId x, TermId raw_t = InvalidTerm) -> SmtExprId
			{
				if (x == kInvalidSmtExpr)
					return kInvalidSmtExpr;
				if (!is_bool_expr(x))
					return x;
				const SmtExpr& ex = query.Exprs()[x];
				if (ex.kind == SmtExprKind::BoolConst)
					return query.IntConst(ex.bool_val ? 1 : 0);
				if (raw_t != InvalidTerm)
				{
					const Interval iv = EvaluateTerm(raw_t, facts);
					if (iv.known && iv.lower == iv.upper)
						return query.IntConst(iv.lower);
				}
				// Never synthesize an ungrounded `Ite(b, 1, 0)` disjunction inside
				// integer arithmetic: ProofKernel rejects disjunctions absent from IR.
				return kInvalidSmtExpr;
			};
			auto as_bool_expr = [&](SmtExprId x) -> SmtExprId
			{
				if (x == kInvalidSmtExpr)
					return kInvalidSmtExpr;
				if (is_bool_expr(x))
					return x;
				const SmtExpr& ex = query.Exprs()[x];
				if (ex.kind == SmtExprKind::IntConst)
					return query.BoolConst(ex.int_value != 0);
				return query.Binary(SmtExprKind::Ne, x, query.IntConst(0));
			};

			std::function<SmtExprId(TermId, unsigned)> translate_term =
				[&](TermId raw_tid, unsigned depth) -> SmtExprId
			{
				if (raw_tid == InvalidTerm || depth > 24)
					return kInvalidSmtExpr;
				const TermId tid = CanonicalAlias(raw_tid, facts);
				if (auto it = term_cache.find(tid); it != term_cache.end())
					return it->second;
				const Term* t_ptr = m_terms.Get(tid);
				if (!t_ptr)
					return kInvalidSmtExpr;
				const Term t = *t_ptr;  // Copy by value before any TermArena::Intern!
				SmtExprId  e = kInvalidSmtExpr;
				switch (t.operation)
				{
					case TermOperation::Constant:
						{
							const VerificationType* ty = Type(t.type);
							if (ty && ty->kind == VerificationTypeKind::Bool)
								e = query.BoolConst(t.value != 0);
							else
								e = query.IntConst(ConstantTermValue(t));
							break;
						}
					case TermOperation::Place:
						e = get_or_add_leaf(tid, false);
						break;
					case TermOperation::Length:
						{
							const TermId            seq = CanonicalAlias(t.left, facts);
							const VerificationType* sty = Type(seq);
							if (sty && sty->kind == VerificationTypeKind::Array)
								e = query.IntConst(static_cast<SmtInt128>(sty->array_length));
							else
							{
								const TermId canon_len = m_terms.Intern(
									Term{
										TermOperation::Length,
										seq,
										InvalidTerm,
										VerificationTypeId::Invalid(),
										FunctionId::Invalid(),
										PlaceId::Invalid(),
										0,
										false,
									}
								);
								e = get_or_add_leaf(canon_len, false);
							}
							break;
						}
					case TermOperation::Convert:
						{
							const VerificationType* dst = Type(t.type);
							const VerificationType* src = Type(t.left);
							if (wrapping_term_is_exact(t) && dst && src
							    && (dst->kind == VerificationTypeKind::Integer
							        || dst->kind == VerificationTypeKind::Enum)
							    && (src->kind == VerificationTypeKind::Integer
							        || src->kind == VerificationTypeKind::Enum))
							{
								e = as_int_expr(translate_term(t.left, depth + 1), t.left);
							}
							else
								e = get_or_add_leaf(tid, true);
							break;
						}
					case TermOperation::Negate:
						if (wrapping_term_is_exact(t))
						{
							const SmtExprId a = as_int_expr(translate_term(t.left, depth + 1), t.left);
							if (a != kInvalidSmtExpr)
								e = query.Unary(SmtExprKind::Neg, a);
						}
						else
							e = get_or_add_leaf(tid, true);
						break;
					case TermOperation::Add:
					case TermOperation::Subtract:
					case TermOperation::Multiply:
						if (wrapping_term_is_exact(t))
						{
							const SmtExprId a = as_int_expr(translate_term(t.left, depth + 1), t.left);
							const SmtExprId b = as_int_expr(translate_term(t.right, depth + 1), t.right);
							if (a != kInvalidSmtExpr && b != kInvalidSmtExpr)
							{
								const SmtExprKind op =
									t.operation == TermOperation::Add      ? SmtExprKind::Add
									: t.operation == TermOperation::Subtract ? SmtExprKind::Sub
									                                       : SmtExprKind::Mul;
								e = query.Binary(op, a, b);
							}
						}
						else
							e = get_or_add_leaf(tid, true);
						break;
					case TermOperation::Divide:
					case TermOperation::Remainder:
						{
							const Term* rterm = m_terms.Get(CanonicalAlias(t.right, facts));
							if (!t.is_wrapping && rterm
							    && rterm->operation == TermOperation::Constant
							    && ConstantTermValue(*rterm) > 0)
							{
								const SmtExprId a = as_int_expr(translate_term(t.left, depth + 1), t.left);
								const SmtExprId b = query.IntConst(ConstantTermValue(*rterm));
								if (a != kInvalidSmtExpr)
									e = query.Binary(
										t.operation == TermOperation::Divide ? SmtExprKind::Div
										                                     : SmtExprKind::Mod,
										a,
										b
									);
							}
							else
								e = get_or_add_leaf(tid, true);
							break;
						}
					case TermOperation::BitAnd:
					case TermOperation::BitOr:
					case TermOperation::BitXor:
					case TermOperation::ShiftLeft:
					case TermOperation::ShiftRight:
						{
							const VerificationType* ty = Type(t.type);
							if (ty && ty->kind == VerificationTypeKind::Integer && !ty->is_signed
							    && ty->bit_width <= 64)
							{
								const SmtExprId a = as_int_expr(translate_term(t.left, depth + 1), t.left);
								const SmtExprId b = as_int_expr(translate_term(t.right, depth + 1), t.right);
								if (a != kInvalidSmtExpr && b != kInvalidSmtExpr)
								{
									if (t.operation == TermOperation::ShiftLeft && t.is_wrapping)
									{
										if (ty->bit_width >= 1 && ty->bit_width <= 62)
										{
											const SmtExprId mod_val =
												query.IntConst(SmtInt128{1} << ty->bit_width);
											e = query.Binary(
												SmtExprKind::Mod,
												query.Binary(SmtExprKind::Shl, a, b),
												mod_val
											);
										}
										else
										{
											e = get_or_add_leaf(tid, true);
										}
									}
									else
									{
										SmtExprKind op = SmtExprKind::BitAnd;
										if (t.operation == TermOperation::BitOr)
											op = SmtExprKind::BitOr;
										else if (t.operation == TermOperation::BitXor)
											op = SmtExprKind::BitXor;
										else if (t.operation == TermOperation::ShiftLeft)
											op = SmtExprKind::Shl;
										else if (t.operation == TermOperation::ShiftRight)
											op = SmtExprKind::Shr;
										e = query.Binary(op, a, b);
									}
								}
							}
							else
								e = get_or_add_leaf(tid, true);
							break;
						}
					case TermOperation::LogicalNot:
						{
							const SmtExprId a = as_bool_expr(translate_term(t.left, depth + 1));
							if (a != kInvalidSmtExpr)
								e = query.Unary(SmtExprKind::Not, a);
							break;
						}
					case TermOperation::LogicalAnd:
					case TermOperation::LogicalOr:
					case TermOperation::Equal:
					case TermOperation::NotEqual:
					case TermOperation::Less:
					case TermOperation::LessEqual:
					case TermOperation::Greater:
					case TermOperation::GreaterEqual:
						{
							SmtExprId a = translate_term(t.left, depth + 1);
							SmtExprId b = translate_term(t.right, depth + 1);
							if (a != kInvalidSmtExpr && b != kInvalidSmtExpr)
							{
								SmtExprKind op = SmtExprKind::Eq;
								switch (t.operation)
								{
									case TermOperation::LogicalAnd:
										op = SmtExprKind::And;
										a  = as_bool_expr(a);
										b  = as_bool_expr(b);
										break;
									case TermOperation::LogicalOr:
										op = SmtExprKind::Or;
										a  = as_bool_expr(a);
										b  = as_bool_expr(b);
										break;
									case TermOperation::Equal:
									case TermOperation::NotEqual:
										op = (t.operation == TermOperation::Equal)
										       ? SmtExprKind::Eq
										       : SmtExprKind::Ne;
										if (is_bool_expr(a) != is_bool_expr(b))
										{
											a = as_int_expr(a);
											b = as_int_expr(b);
										}
										break;
									case TermOperation::Less:
										op = SmtExprKind::Lt;
										a  = as_int_expr(a);
										b  = as_int_expr(b);
										break;
									case TermOperation::LessEqual:
										op = SmtExprKind::Le;
										a  = as_int_expr(a);
										b  = as_int_expr(b);
										break;
									case TermOperation::Greater:
										op = SmtExprKind::Gt;
										a  = as_int_expr(a);
										b  = as_int_expr(b);
										break;
									case TermOperation::GreaterEqual:
										op = SmtExprKind::Ge;
										a  = as_int_expr(a);
										b  = as_int_expr(b);
										break;
									default: break;
								}
								e = query.Binary(op, a, b);
							}
							break;
						}
					case TermOperation::Conditional:
						{
							const Term* arms = m_terms.Get(t.right);
							if (arms && arms->operation == TermOperation::Choice)
							{
								const SmtExprId c = as_bool_expr(translate_term(t.left, depth + 1));
								SmtExprId       a = translate_term(arms->left, depth + 1);
								SmtExprId       b = translate_term(arms->right, depth + 1);
								if (c != kInvalidSmtExpr && a != kInvalidSmtExpr
								    && b != kInvalidSmtExpr)
								{
									if (is_bool_expr(a) != is_bool_expr(b))
									{
										a = as_int_expr(a);
										b = as_int_expr(b);
									}
									e = query.Ite(c, a, b);
									has_ite_or_spec = true;
								}
							}
							break;
						}
					case TermOperation::FloatIsFinite:
					case TermOperation::FloatEqual:
					case TermOperation::FloatNotEqual:
					case TermOperation::FloatLess:
					case TermOperation::FloatLessEqual:
					case TermOperation::FloatGreater:
					case TermOperation::FloatGreaterEqual:
						{
							const Interval bv = EvaluateTerm(tid, facts);
							if (bv.known && bv.lower == bv.upper)
								e = query.BoolConst(bv.lower != 0);
							else if (translating_goal)
								has_approximated_leaf = true;
							break;
						}
					case TermOperation::SpecCall:
						has_ite_or_spec = true;
						e = get_or_add_leaf(tid, true);
						break;
					case TermOperation::Opaque:
					case TermOperation::Element:
					case TermOperation::BitNot:
					case TermOperation::FloatToInt:
						e = get_or_add_leaf(tid, true);
						break;
					default:
						if (translating_goal)
							has_approximated_leaf = true;
						return kInvalidSmtExpr;
				}
				if (e != kInvalidSmtExpr)
					term_cache.emplace(tid, e);
				return e;
			};

			auto translate_len = [&](TermId seq_tid) -> SmtExprId
			{
				const TermId            seq = CanonicalAlias(seq_tid, facts);
				const VerificationType* sty = Type(seq);
				if (sty && sty->kind == VerificationTypeKind::Array)
					return query.IntConst(static_cast<SmtInt128>(sty->array_length));
				const TermId len_term = m_terms.Intern(
					Term{
						TermOperation::Length,
						seq,
						InvalidTerm,
						VerificationTypeId::Invalid(),
						FunctionId::Invalid(),
						PlaceId::Invalid(),
						0,
						false,
					}
				);
				return get_or_add_leaf(len_term, false);
			};

			auto translate_val = [&](TermId tid) -> SmtExprId { return translate_term(tid, 0); };

			translating_goal          = true;
			const SmtExprId goal_expr = build_goal(query, translate_val, translate_len);
			translating_goal          = false;
			if (goal_expr == kInvalidSmtExpr)
				return false;
			query.SetGoal(goal_expr);
			if (add_extra_premises && !linear_only)
				add_extra_premises(query, translate_val, translate_len, include_spec_base);

			// Helper: collect all canonical leaf TermIds referenced inside a term DAG.
			auto touches_relevant = [&](TermId root) -> bool
			{
				SmallVector<TermId, 16> stack;
				stack.push_back(root);
				std::size_t steps = 0;
				while (!stack.empty() && steps < 64)
				{
					++steps;
					const TermId cur = CanonicalAlias(stack.back(), facts);
					stack.pop_back();
					if (relevant_leaves.count(cur) != 0)
						return true;
					const Term* t = m_terms.Get(cur);
					if (!t)
						continue;
					if (t->operation == TermOperation::Length)
					{
						const TermId seq       = CanonicalAlias(t->left, facts);
						const TermId canon_len = m_terms.Intern(
							Term{
								TermOperation::Length,
								seq,
								InvalidTerm,
								VerificationTypeId::Invalid(),
								FunctionId::Invalid(),
								PlaceId::Invalid(),
								0,
								false,
							}
						);
						if (relevant_leaves.count(canon_len) != 0)
							return true;
						continue;
					}
					if (t->operation == TermOperation::Place
					    || t->operation == TermOperation::Opaque)
						continue;
					if (t->left != InvalidTerm)
						stack.push_back(t->left);
					if (t->right != InvalidTerm)
						stack.push_back(t->right);
				}
				return false;
			};

			// Backward fact slice: expand only facts connected to `relevant_leaves` (<= 3 hops,
			// <= 32 premises) so SMT queries stay tiny and fast.
			auto is_int_term = [&](TermId tid) -> bool
			{
				const Term* t = m_terms.Get(CanonicalAlias(tid, facts));
				if (!t)
					return false;
				if (t->operation == TermOperation::Length)
					return true;
				const VerificationType* ty = Type(t->type);
				return ty
				    && (ty->kind == VerificationTypeKind::Integer
				        || ty->kind == VerificationTypeKind::Enum);
			};
			auto is_bool_term = [&](TermId tid) -> bool
			{
				const Term* t = m_terms.Get(CanonicalAlias(tid, facts));
				if (!t)
					return false;
				const VerificationType* ty = Type(t->type);
				return ty && ty->kind == VerificationTypeKind::Bool;
			};

			std::size_t       added_premises = 0;
			const std::size_t kMaxPremises =
				focused_extra ? 36u : (direct_only ? 48u : (linear_only ? 64u : 128u));
			std::unordered_set<std::uint64_t> seen_le;
			std::unordered_set<std::uint64_t> seen_lt;
			std::unordered_set<TermId>        seen_composite_iv;
			std::unordered_set<TermId>        seen_rev_src;
			std::unordered_set<TermId>        seen_nz;
			std::unordered_set<std::uint64_t> seen_ne_const;
			std::unordered_set<std::uint64_t> seen_ne_pair;
			auto pair_key = [](TermId a, TermId b) -> std::uint64_t
			{ return (static_cast<std::uint64_t>(a) << 32) | static_cast<std::uint64_t>(b); };

			auto is_unused_snapshot = [&](TermId tid) -> bool
			{
				const TermId c = CanonicalAlias(tid, facts);
				if (relevant_leaves.count(c) != 0)
					return false;
				const Term* t = m_terms.Get(c);
				if (!t || t->operation != TermOperation::Place
				    || !InRange(t->function, m_module.functions.size()))
					return false;
				const VerificationFunction& fn = m_module.functions[t->function.value];
				if (!InRange(t->place, fn.places.size()))
					return false;
				const PlaceId root_place = fn.places[t->place.value].parent
				                             ? fn.places[t->place.value].parent
				                             : t->place;
				if (!InRange(root_place, fn.places.size()))
					return false;
				const SymbolId sym_id = fn.places[root_place.value].symbol;
				return InRange(sym_id, fn.symbols.size())
				    && fn.symbols[sym_id.value].kind == VerificationSymbolKind::EntrySnapshot;
			};

			auto is_unsigned_int_term = [&](TermId tid) -> bool
			{
				const Term* t = m_terms.Get(CanonicalAlias(tid, facts));
				if (!t)
					return false;
				if (t->operation == TermOperation::Length)
					return true;
				const VerificationType* ty = Type(t->type);
				return ty && ty->kind == VerificationTypeKind::Integer && !ty->is_signed;
			};

			auto is_trivial_add_monotone = [&](TermId lhs, TermId rhs) -> bool
			{
				const Term* rt = m_terms.Get(rhs);
				if (!rt || rt->operation != TermOperation::Add || rt->is_wrapping)
					return false;
				const TermId rl = CanonicalAlias(rt->left, facts);
				const TermId rr = CanonicalAlias(rt->right, facts);
				if (lhs == rl && is_unsigned_int_term(rr))
					return true;
				if (lhs == rr && is_unsigned_int_term(rl))
					return true;
				return false;
			};

			const unsigned max_hops = focused_extra ? 2u : (linear_only ? 3u : 4u);
			std::unordered_set<std::uint64_t> seen_disj;
			for (unsigned hop = 0; hop < max_hops && added_premises < kMaxPremises; ++hop)
			{
				const std::size_t prev_leaves = relevant_leaves.size();

				// Expand per-leaf intervals, congruences, value sources, and length facts.
				std::vector<TermId> to_expand;
				for (TermId leaf: relevant_leaves)
					if (expanded_leaves.insert(leaf).second)
						to_expand.push_back(leaf);
				std::sort(to_expand.begin(), to_expand.end());

				for (TermId leaf: to_expand)
				{
					if (added_premises >= kMaxPremises)
						break;
					const SmtExprId leaf_e = translate_term(leaf, 0);
					if (leaf_e == kInvalidSmtExpr)
						continue;
					const Term*             lt  = m_terms.Get(leaf);
					const VerificationType* lty = lt ? Type(lt->type) : nullptr;
					const bool              is_b =
						lty && lty->kind == VerificationTypeKind::Bool;

					if (!is_b)
					{
						if (const Interval* iv = facts.intervals.Get(leaf); iv && iv->known)
						{
							bool   has_impl = false;
							Int128 impl_lo  = 0;
							Int128 impl_hi  = 0;
							if (lt && lt->operation == TermOperation::Length)
							{
								has_impl = true;
								impl_lo  = 0;
								impl_hi  = static_cast<Int128>(
									std::numeric_limits<std::uint64_t>::max()
								);
							}
							else if (lty && lty->kind == VerificationTypeKind::Integer
							         && HasCompactDomain(*lty))
							{
								has_impl = true;
								impl_lo  = TypeMinimum(*lty);
								impl_hi  = TypeMaximum(*lty);
							}
							if (iv->lower == iv->upper)
							{
								query.AddPremise(
									query.Binary(SmtExprKind::Eq, leaf_e, query.IntConst(iv->lower))
								);
								++added_premises;
							}
							else
							{
								if (!has_impl || iv->lower > impl_lo)
								{
									query.AddPremise(
										query.Binary(
											SmtExprKind::Ge,
											leaf_e,
											query.IntConst(iv->lower)
										)
									);
									++added_premises;
								}
								if ((!has_impl || iv->upper < impl_hi)
								    && added_premises < kMaxPremises)
								{
									query.AddPremise(
										query.Binary(
											SmtExprKind::Le,
											leaf_e,
											query.IntConst(iv->upper)
										)
									);
									++added_premises;
								}
							}
						}
						if (const Congruence* cg = facts.congruences.Get(leaf);
						    cg && cg->known && added_premises < kMaxPremises)
						{
							if (cg->modulus == 0)
							{
								query.AddPremise(
									query.Binary(
										SmtExprKind::Eq,
										leaf_e,
										query.IntConst(static_cast<SmtInt128>(cg->residue))
									)
								);
								++added_premises;
							}
							else if (!linear_only && cg->modulus > 1 && cg->modulus <= 1024 && lty
							         && !lty->is_signed)
							{
								query.AddPremise(
									query.Binary(
										SmtExprKind::Eq,
										query.Binary(
											SmtExprKind::Mod,
											leaf_e,
											query.IntConst(static_cast<SmtInt128>(cg->modulus))
										),
										query.IntConst(static_cast<SmtInt128>(cg->residue))
									)
								);
								++added_premises;
							}
						}
						if (!focused_extra)
						{
							if (const TermId* lt_seq = facts.less_than_length.Get(leaf);
							    lt_seq && *lt_seq != InvalidTerm && added_premises < kMaxPremises)
							{
								const SmtExprId len_e = translate_len(*lt_seq);
								if (len_e != kInvalidSmtExpr)
								{
									query.AddPremise(query.Binary(SmtExprKind::Lt, leaf_e, len_e));
									++added_premises;
								}
							}
							if (const TermId* le_seq = facts.at_most_length.Get(leaf);
							    le_seq && *le_seq != InvalidTerm && added_premises < kMaxPremises)
							{
								const SmtExprId len_e = translate_len(*le_seq);
								if (len_e != kInvalidSmtExpr)
								{
									query.AddPremise(query.Binary(SmtExprKind::Le, leaf_e, len_e));
									++added_premises;
								}
							}
						}
					}
					else if (const Interval* iv = facts.intervals.Get(leaf);
					         iv && iv->known && iv->lower == iv->upper
					         && added_premises < kMaxPremises)
					{
						// Preserve exact boolean path facts (`flag == true` / `flag == false`)
						// established by dominating `if (!flag) return;` or `requires` clauses so
						// SMT queries can discharge `!flag || P` and never emit unreachable
						// counterexamples contradicting the active CFG path!
						const SmtExprId be = as_bool_expr(leaf_e);
						if (be != kInvalidSmtExpr)
						{
							query.AddPremise(
								iv->lower != 0 ? be : query.Unary(SmtExprKind::Not, be));
							++added_premises;
						}
					}

					if (const TermId* src = facts.value_sources.Get(leaf);
					    src && *src != InvalidTerm && *src != leaf
					    && ((is_b && is_bool_term(*src)) || (!is_b && is_int_term(*src)))
					    && ((!linear_only && !focused_extra)
					        || (!is_b && is_pure_linear_term(is_pure_linear_term, *src, 0)))
					    && added_premises < kMaxPremises)
					{
						const SmtExprId src_e = translate_term(*src, 0);
						if (src_e != kInvalidSmtExpr && src_e != leaf_e)
						{
							query.AddPremise(query.Binary(SmtExprKind::Eq, leaf_e, src_e));
							++added_premises;
						}
					}

					if (lt && lt->operation == TermOperation::Length)
					{
						const TermId seq = CanonicalAlias(lt->left, facts);
						if (const Interval* liv = facts.length_intervals.Get(seq);
						    liv && liv->known && added_premises < kMaxPremises)
						{
							if (liv->lower > 0)
							{
								query.AddPremise(
									query.Binary(
										SmtExprKind::Ge,
										leaf_e,
										query.IntConst(liv->lower)
									)
								);
								++added_premises;
							}
							if (liv->upper
							        < static_cast<Int128>(
										std::numeric_limits<std::uint64_t>::max()
									)
							    && added_premises < kMaxPremises)
							{
								query.AddPremise(
									query.Binary(
										SmtExprKind::Le,
										leaf_e,
										query.IntConst(liv->upper)
									)
								);
								++added_premises;
							}
						}
						if (const std::uint64_t* min_l = facts.minimum_lengths.Get(seq);
						    min_l && *min_l > 0 && added_premises < kMaxPremises)
						{
							query.AddPremise(
								query.Binary(
									SmtExprKind::Ge,
									leaf_e,
									query.IntConst(static_cast<SmtInt128>(*min_l))
								)
							);
							++added_premises;
						}
						if (const TermId* lsrc = facts.length_sources.Get(seq);
						    lsrc && *lsrc != InvalidTerm && added_premises < kMaxPremises)
						{
							const SmtExprId lsrc_e = translate_term(*lsrc, 0);
							if (lsrc_e != kInvalidSmtExpr && lsrc_e != leaf_e)
							{
								query.AddPremise(query.Binary(SmtExprKind::Eq, leaf_e, lsrc_e));
								++added_premises;
							}
						}
					}
					// Sound UF congruence pull-in for pure `SpecCall` leaves:
					// if `facts` knows intervals or relations on another `SpecCall` term `other`
					// calling the same function whose arguments are proved equal to `leaf`'s,
					// pull `other` into the query via `leaf == other`!
					if (lt && lt->operation == TermOperation::SpecCall
					    && added_premises < kMaxPremises)
					{
						const FunctionId target_fn = lt->function;
						std::size_t      uf_pulled = 0;
						auto try_pull_spec = [&](TermId raw_cand)
						{
							if (uf_pulled >= 6 || added_premises >= kMaxPremises)
								return;
							const TermId cand = CanonicalAlias(raw_cand, facts);
							if (cand == leaf)
								return;
							const Term* ct = m_terms.Get(cand);
							if (!ct || ct->operation != TermOperation::SpecCall
							    || ct->function != target_fn)
								return;
							if (!TermsCongruent(leaf, cand, facts))
								return;
							if (!seen_le.insert(pair_key(leaf, cand)).second)
								return;
							seen_le.insert(pair_key(cand, leaf));
							const SmtExprId ce = translate_term(cand, 0);
							if (ce != kInvalidSmtExpr && ce != leaf_e)
							{
								query.AddPremise(query.Binary(SmtExprKind::Eq, leaf_e, ce));
								++added_premises;
								++uf_pulled;
							}
						};
						for (const auto& [lhs, rhs]: facts.less_equal)
						{
							try_pull_spec(lhs);
							try_pull_spec(rhs);
						}
						for (const auto& [lhs, rhs]: facts.less_than)
						{
							try_pull_spec(lhs);
							try_pull_spec(rhs);
						}
						for (TermId k: facts.intervals.Keys())
							try_pull_spec(k);
					}
					// Sound universal instantiation for relevant `Element(seq, idx)` leaves
					// (e.g. `dp[column]` and `dp[column - 1]` in `dp[column] += dp[column - 1]`):
					// if `facts.forall_facts` proves `forall v in [lo, hi]. body(v)` and `idx`
					// is provably in `[lo, hi]`, instantiate `body[v := idx]` into the query!
					if (!linear_only && lt && lt->operation == TermOperation::Element
					    && added_premises < kMaxPremises && !facts.forall_facts.empty())
					{
						const TermId elem_seq = CanonicalAlias(lt->left, facts);
						const TermId elem_idx = CanonicalAlias(lt->right, facts);
						for (const Facts::ForallFact& ff: facts.forall_facts)
						{
							if (added_premises >= kMaxPremises)
								break;
							// Check if `ff.body` mentions `Element(elem_seq, ...)`.
							bool touches_seq = false;
							{
								std::array<TermId, 64> stk{};
								std::size_t            sp = 0;
								stk[sp++]                 = ff.body;
								while (sp != 0)
								{
									const Term* tn = m_terms.Get(stk[--sp]);
									if (!tn)
										continue;
									if (tn->operation == TermOperation::Element
									    && CanonicalAlias(tn->left, facts) == elem_seq)
									{
										touches_seq = true;
										break;
									}
									if (tn->left != InvalidTerm && sp < stk.size())
										stk[sp++] = tn->left;
									if (tn->right != InvalidTerm && sp < stk.size())
										stk[sp++] = tn->right;
								}
							}
							if (!touches_seq)
								continue;
							const bool in_lo = ProvesTermLessEqual(ff.lo, elem_idx, facts);
							const bool in_hi = ff.inclusive
							                     ? ProvesTermLessEqual(elem_idx, ff.hi, facts)
							                     : ProveStrictLess(elem_idx, ff.hi, facts);
							if (!in_lo || !in_hi)
								continue;
							Substitution sub;
							sub.Add(PlaceKey{ff.owner, ff.var_place}, elem_idx);
							BoundedTermRewrite rw;
							TermId             inst_body =
								SubstituteSummaryTerm(ff.body, ff.owner, sub, rw, true);
							if (inst_body == InvalidTerm || rw.exhausted)
								continue;
							inst_body = SimplifyAdditiveTerm(inst_body);
							const SmtExprId be = translate_term(inst_body, 0);
							if (be != kInvalidSmtExpr && is_bool_expr(be))
							{
								query.AddPremise(be);
								++added_premises;
							}
						}
					}
				}

				// Helper: collect the first relevant leaf touched by `root` (for per-leaf
				// frontier budgets so one hot variable like `qv.var_count` or `vars.len`
				// cannot starve newer local variables like `vi` or `$decreases.entry`!).
				auto first_relevant_leaf = [&](TermId root) -> TermId
				{
					SmallVector<TermId, 16> stack;
					stack.push_back(root);
					std::size_t steps = 0;
					while (!stack.empty() && steps < 64)
					{
						++steps;
						const TermId cur = CanonicalAlias(stack.back(), facts);
						stack.pop_back();
						if (relevant_leaves.count(cur) != 0)
							return cur;
						const Term* t = m_terms.Get(cur);
						if (!t)
							continue;
						if (t->operation == TermOperation::Length)
						{
							const TermId seq       = CanonicalAlias(t->left, facts);
							const TermId canon_len = m_terms.Intern(
								Term{
									TermOperation::Length,
									seq,
									InvalidTerm,
									VerificationTypeId::Invalid(),
									FunctionId::Invalid(),
									PlaceId::Invalid(),
									0,
									false,
								}
							);
							if (relevant_leaves.count(canon_len) != 0)
								return canon_len;
							continue;
						}
						if (t->operation == TermOperation::Place
						    || t->operation == TermOperation::Opaque)
							continue;
						if (t->left != InvalidTerm)
							stack.push_back(t->left);
						if (t->right != InvalidTerm)
							stack.push_back(t->right);
					}
					return InvalidTerm;
				};

				// Classify term depth for priority ordering:
				//   0 = atomic leaf (Place / Length / Constant / Opaque / int Convert of leaf)
				//   1 = flat linear expr (Add / Sub / Neg of atoms)
				//   2 = deeper / compound
				auto term_depth = [&](const auto& self, TermId raw_t, int cap) -> int
				{
					if (raw_t == InvalidTerm || cap <= 0)
						return 2;
					const Term* t = m_terms.Get(CanonicalAlias(raw_t, facts));
					if (!t)
						return 2;
					switch (t->operation)
					{
						case TermOperation::Constant:
						case TermOperation::Place:
						case TermOperation::Length:
						case TermOperation::Opaque:
						case TermOperation::SpecCall: return 0;
						case TermOperation::Convert:
							return !t->is_wrapping ? self(self, t->left, cap) : 2;
						case TermOperation::Negate:
							return (!t->is_wrapping && self(self, t->left, cap - 1) == 0) ? 1 : 2;
						case TermOperation::Add:
						case TermOperation::Subtract:
							return (!t->is_wrapping && self(self, t->left, cap - 1) == 0
							        && self(self, t->right, cap - 1) == 0)
							         ? 1
							         : 2;
						default: return 2;
					}
				};

				// Skip redundant synthetic shifted relations emitted by Store propagation:
				//   - `(+ c a) <= (+ c b)` / `(+ a c) <= (+ b c)` (common summand noise)
				//   - `a <= (- (+ 1 b) 1)` / `a <= (- (+ b 1) 1)` (no-op duplicate of `a <= b`)
				//   - `a <= (+ 1 b)` / `a <= (+ b 1)` when `a <= b` is already in `facts.less_equal`
				auto is_synthetic_shift_noise = [&](TermId cl, TermId cr) -> bool
				{
					const Term* lt = m_terms.Get(cl);
					const Term* rt = m_terms.Get(cr);
					if (!lt || !rt)
						return false;
					if (lt->operation == TermOperation::Add && !lt->is_wrapping)
					{
						const TermId ll = CanonicalAlias(lt->left, facts);
						const TermId lr = CanonicalAlias(lt->right, facts);
						const Term*  r_add = rt;
						if (rt->operation == TermOperation::Subtract && !rt->is_wrapping)
						{
							const Term* rrt = m_terms.Get(CanonicalAlias(rt->right, facts));
							if (rrt && rrt->operation == TermOperation::Constant)
								r_add = m_terms.Get(CanonicalAlias(rt->left, facts));
						}
						if (r_add && r_add->operation == TermOperation::Add && !r_add->is_wrapping)
						{
							const TermId rl = CanonicalAlias(r_add->left, facts);
							const TermId rr = CanonicalAlias(r_add->right, facts);
							if (ll == rl || ll == rr || lr == rl || lr == rr)
								return true;
						}
					}
					if (rt->operation == TermOperation::Subtract && !rt->is_wrapping)
					{
						const Term* rlt = m_terms.Get(CanonicalAlias(rt->left, facts));
						const Term* rrt = m_terms.Get(CanonicalAlias(rt->right, facts));
						if (rlt && rrt && rlt->operation == TermOperation::Add && !rlt->is_wrapping
						    && rrt->operation == TermOperation::Constant
						    && ConstantTermValue(*rrt) == 1)
						{
							const Term* a0 = m_terms.Get(CanonicalAlias(rlt->left, facts));
							const Term* a1 = m_terms.Get(CanonicalAlias(rlt->right, facts));
							if ((a0 && a0->operation == TermOperation::Constant
							     && ConstantTermValue(*a0) == 1)
							    || (a1 && a1->operation == TermOperation::Constant
							        && ConstantTermValue(*a1) == 1))
								return true;
						}
					}
					if (rt->operation == TermOperation::Add && !rt->is_wrapping)
					{
						const TermId rl = CanonicalAlias(rt->left, facts);
						const TermId rr = CanonicalAlias(rt->right, facts);
						const Term*  rlt = m_terms.Get(rl);
						const Term*  rrt = m_terms.Get(rr);
						TermId       base = InvalidTerm;
						if (rlt && rlt->operation == TermOperation::Constant
						    && ConstantTermValue(*rlt) > 0)
							base = rr;
						else if (rrt && rrt->operation == TermOperation::Constant
						         && ConstantTermValue(*rrt) > 0)
							base = rl;
						if (base != InvalidTerm
						    && std::binary_search(
								   facts.less_equal.begin(),
								   facts.less_equal.end(),
								   std::pair<TermId, TermId>{cl, base}
							   ))
							return true;
					}
					return false;
				};

				// Pass 1: emit direct relational constraints where BOTH sides already touch
				// relevant leaves FIRST (atomic depth 0, then flat linear depth 1, then deeper).
				auto emit_lt_pass = [&](bool both_only, std::size_t per_leaf_cap, int max_depth)
				{
					std::unordered_map<TermId, std::size_t> leaf_edges;
					for (std::size_t i = facts.less_than.size(); i > 0; --i)
					{
						if (added_premises >= kMaxPremises)
							break;
						const auto& [lhs, rhs] = facts.less_than[i - 1];
						const TermId cl        = CanonicalAlias(lhs, facts);
						const TermId cr        = CanonicalAlias(rhs, facts);
						if (cl == cr || !is_int_term(cl) || !is_int_term(cr)
						    || is_unused_snapshot(cl) || is_unused_snapshot(cr)
						    || is_synthetic_shift_noise(cl, cr))
							continue;
						if (linear_only
						    && (!is_pure_linear_term(is_pure_linear_term, cl, 0)
						        || !is_pure_linear_term(is_pure_linear_term, cr, 0)))
							continue;
						if (term_depth(term_depth, cl, 2) > max_depth
						    || term_depth(term_depth, cr, 2) > max_depth)
							continue;
						const TermId rl = first_relevant_leaf(cl);
						const TermId rr = first_relevant_leaf(cr);
						const bool   tl = (rl != InvalidTerm);
						const bool   tr = (rr != InvalidTerm);
						if (both_only ? !(tl && tr) : !(tl || tr))
							continue;
						if (!both_only)
						{
							const TermId anchor = tl ? rl : rr;
							if (leaf_edges[anchor] >= per_leaf_cap)
								continue;
						}
						if (!seen_lt.insert(pair_key(cl, cr)).second)
							continue;
						const SmtExprId a = as_int_expr(translate_term(cl, 0));
						const SmtExprId b = as_int_expr(translate_term(cr, 0));
						if (a != kInvalidSmtExpr && b != kInvalidSmtExpr)
						{
							const std::uint64_t gap = CommonCongruenceGap(
								EvaluateCongruence(cl, facts), EvaluateCongruence(cr, facts));
							if (gap > 1 && gap <= 1024)
								query.AddPremise(query.Binary(
									SmtExprKind::Le,
									query.Binary(
										SmtExprKind::Add,
										a,
										query.IntConst(static_cast<SmtInt128>(gap))),
									b));
							else
								query.AddPremise(query.Binary(SmtExprKind::Lt, a, b));
							++added_premises;
							if (!both_only)
								++leaf_edges[tl ? rl : rr];
						}
					}
				};
				auto emit_le_pass = [&](bool both_only, std::size_t per_leaf_cap, int max_depth)
				{
					std::unordered_map<TermId, std::size_t> leaf_edges;
					for (std::size_t i = facts.less_equal.size(); i > 0; --i)
					{
						if (added_premises >= kMaxPremises)
							break;
						const auto& [lhs, rhs] = facts.less_equal[i - 1];
						const TermId cl        = CanonicalAlias(lhs, facts);
						const TermId cr        = CanonicalAlias(rhs, facts);
						if (cl == cr || !is_int_term(cl) || !is_int_term(cr)
						    || is_unused_snapshot(cl) || is_unused_snapshot(cr)
						    || is_trivial_add_monotone(cl, cr)
						    || is_synthetic_shift_noise(cl, cr))
							continue;
						if (linear_only
						    && (!is_pure_linear_term(is_pure_linear_term, cl, 0)
						        || !is_pure_linear_term(is_pure_linear_term, cr, 0)))
							continue;
						if (term_depth(term_depth, cl, 2) > max_depth
						    || term_depth(term_depth, cr, 2) > max_depth)
							continue;
						const TermId rl = first_relevant_leaf(cl);
						const TermId rr = first_relevant_leaf(cr);
						const bool   tl = (rl != InvalidTerm);
						const bool   tr = (rr != InvalidTerm);
						if (both_only ? !(tl && tr) : !(tl || tr))
							continue;
						if (!both_only)
						{
							const TermId anchor = tl ? rl : rr;
							if (leaf_edges[anchor] >= per_leaf_cap)
								continue;
						}
						// Skip leaf-vs-constant bounds already captured by `facts.intervals`.
						const Term* clt = m_terms.Get(cl);
						const Term* crt = m_terms.Get(cr);
						if (clt && crt)
						{
							if (crt->operation == TermOperation::Constant
							    && leaf_vars.count(cl) != 0)
								if (const Interval* iv = facts.intervals.Get(cl);
								    iv && iv->known && iv->upper <= ConstantTermValue(*crt))
									continue;
							if (clt->operation == TermOperation::Constant
							    && leaf_vars.count(cr) != 0)
								if (const Interval* iv = facts.intervals.Get(cr);
								    iv && iv->known && iv->lower >= ConstantTermValue(*clt))
									continue;
						}
						if (!seen_le.insert(pair_key(cl, cr)).second)
							continue;
						const SmtExprId a = as_int_expr(translate_term(cl, 0));
						const SmtExprId b = as_int_expr(translate_term(cr, 0));
						if (a != kInvalidSmtExpr && b != kInvalidSmtExpr)
						{
							query.AddPremise(query.Binary(SmtExprKind::Le, a, b));
							++added_premises;
							if (!both_only)
								++leaf_edges[tl ? rl : rr];
						}
					}
				};
				emit_lt_pass(true, kMaxPremises, 0);
				emit_le_pass(true, kMaxPremises, 0);
				emit_lt_pass(true, kMaxPremises, 1);
				emit_le_pass(true, kMaxPremises, 1);

				// Direct equality-definition bridge from `facts.less_equal`:
				// 1) Forward: relevant atomic leaf `p == expr` (e.g. `$decreases.entry == len - k_snap`,
				//    `k == k_snap + 1`) where both `(p, expr)` and `(expr, p)` are in `facts.less_equal`.
				// 2) Reverse: unreferenced atomic leaf `p == expr` (e.g. `lits_used == dst_off + len`)
				//    where `expr` touches relevant leaves AND `p` has a `<=`/`<` bound with a relevant leaf!
				if (hop <= 1 && added_premises < kMaxPremises)
				{
					std::size_t eq_bridged = 0;
					for (std::size_t i = facts.less_equal.size();
					     i > 0 && added_premises < kMaxPremises && eq_bridged < 12u;
					     --i)
					{
						const auto& [lhs, rhs] = facts.less_equal[i - 1];
						const TermId cl        = CanonicalAlias(lhs, facts);
						const TermId cr        = CanonicalAlias(rhs, facts);
						if (cl == cr || term_depth(term_depth, cl, 2) != 0
						    || term_depth(term_depth, cr, 2) != 1 || !is_int_term(cl)
						    || !is_int_term(cr) || is_unused_snapshot(cl)
						    || !is_pure_linear_term(is_pure_linear_term, cr, 0))
							continue;
						// Require exact equality: both `(lhs, rhs)` and `(rhs, lhs)` present!
						if (!std::binary_search(
								facts.less_equal.begin(),
								facts.less_equal.end(),
								std::pair<TermId, TermId>{rhs, lhs}
							))
							continue;
						bool want = (relevant_leaves.count(cl) != 0);
						if (!want && !focused_extra && touches_relevant(cr))
						{
							if (const TermId* le_s = facts.at_most_length.Get(cl);
							    le_s && touches_relevant(m_terms.Intern(Term{
											TermOperation::Length,
											CanonicalAlias(*le_s, facts),
											InvalidTerm,
											VerificationTypeId::Invalid(),
											FunctionId::Invalid(),
											PlaceId::Invalid(),
											0,
											false,
										})))
								want = true;
							if (!want)
							{
								for (const auto& [a, b]: facts.less_equal)
								{
									const TermId ca = CanonicalAlias(a, facts);
									const TermId cb = CanonicalAlias(b, facts);
									if ((ca == cl && term_depth(term_depth, cb, 2) == 0
									     && relevant_leaves.count(cb) != 0)
									    || (cb == cl && term_depth(term_depth, ca, 2) == 0
									        && relevant_leaves.count(ca) != 0))
									{
										want = true;
										break;
									}
								}
							}
						}
						if (!want)
							continue;
						if (!seen_le.insert(pair_key(cl, cr)).second)
							continue;
						seen_le.insert(pair_key(cr, cl));
						const SmtExprId a = translate_term(cl, 0);
						const SmtExprId b = translate_term(cr, 0);
						if (a != kInvalidSmtExpr && b != kInvalidSmtExpr && a != b)
						{
							query.AddPremise(query.Binary(SmtExprKind::Eq, a, b));
							++added_premises;
							++eq_bridged;
						}
					}
					if (eq_bridged > 0)
					{
						emit_lt_pass(true, kMaxPremises, 0);
						emit_le_pass(true, kMaxPremises, 0);
						emit_lt_pass(true, kMaxPremises, 1);
						emit_le_pass(true, kMaxPremises, 1);
					}
				}

				// Bridge reverse `value_sources` definitions (e.g. `next_lits == new_off + len`
				// where `next_lits <= cl_lits.len`): if an unreferenced Place `k` has a
				// pure-linear source touching relevant leaves AND participates in a
				// `less_equal` / `less_than` with a relevant leaf, pull `k == src` in!
				if (!focused_extra && hop <= 1 && added_premises < kMaxPremises)
				{
					std::size_t rev_added = 0;
					for (TermId cand: facts.value_sources.Keys())
					{
						if (added_premises >= kMaxPremises || rev_added >= 8u)
							break;
						const TermId c = CanonicalAlias(cand, facts);
						if (relevant_leaves.count(c) != 0 || seen_rev_src.count(c) != 0
						    || !is_int_term(c) || is_unused_snapshot(c))
							continue;
						const TermId* src = facts.value_sources.Get(cand);
						if (!src || *src == InvalidTerm || *src == c || !is_int_term(*src)
						    || !is_pure_linear_term(is_pure_linear_term, *src, 0)
						    || !touches_relevant(*src))
							continue;
						bool linked = false;
						for (const auto& [lhs, rhs]: facts.less_equal)
						{
							const TermId cl = CanonicalAlias(lhs, facts);
							const TermId cr = CanonicalAlias(rhs, facts);
							if ((cl == c && touches_relevant(cr))
							    || (cr == c && touches_relevant(cl)))
							{
								linked = true;
								break;
							}
						}
						if (!linked)
						{
							for (const auto& [lhs, rhs]: facts.less_than)
							{
								const TermId cl = CanonicalAlias(lhs, facts);
								const TermId cr = CanonicalAlias(rhs, facts);
								if ((cl == c && touches_relevant(cr))
								    || (cr == c && touches_relevant(cl)))
								{
									linked = true;
									break;
								}
							}
						}
						if (!linked)
							continue;
						seen_rev_src.insert(c);
						const SmtExprId ce = translate_term(c, 0);
						const SmtExprId se = translate_term(*src, 0);
						if (ce != kInvalidSmtExpr && se != kInvalidSmtExpr && ce != se)
						{
							query.AddPremise(query.Binary(SmtExprKind::Eq, ce, se));
							++added_premises;
							++rev_added;
						}
					}
					if (rev_added > 0)
					{
						emit_lt_pass(true, kMaxPremises, 1);
						emit_le_pass(true, kMaxPremises, 1);
					}
				}

				// Expand tightened composite-term intervals & 1-sided frontier only in
				// pass_mode >= 1 (keeping pass_mode == 0 ultra-clean and uncrowded!).
				if (!direct_only)
				{
					emit_lt_pass(true, kMaxPremises, 2);
					emit_le_pass(true, kMaxPremises, 2);
					emit_lt_pass(false, linear_only ? 6u : 10u, 0);
					emit_le_pass(false, linear_only ? 6u : 10u, 0);
					emit_lt_pass(false, linear_only ? 6u : 10u, 1);
					emit_le_pass(false, linear_only ? 6u : 10u, 1);
					emit_lt_pass(false, linear_only ? 4u : 8u, 2);
					emit_le_pass(false, linear_only ? 4u : 8u, 2);

					facts.intervals.ForEach(
						[&](TermId tid, const Interval& iv)
						{
							if (added_premises >= kMaxPremises || !iv.known)
								return;
							const TermId ctid = CanonicalAlias(tid, facts);
							if (leaf_vars.count(ctid) != 0 || !is_int_term(ctid)
							    || !touches_relevant(ctid))
								return;
							const Term* ct = m_terms.Get(ctid);
							if (!ct || ct->operation == TermOperation::Constant
							    || ct->operation == TermOperation::Place
							    || ct->operation == TermOperation::Length
							    || ct->operation == TermOperation::Opaque)
								return;
							if (linear_only && !is_pure_linear_term(is_pure_linear_term, ctid, 0))
								return;
							const VerificationType* cty      = Type(ct->type);
							bool                    lo_tight = true;
							bool                    hi_tight = true;
							if (cty && cty->kind == VerificationTypeKind::Integer
							    && HasCompactDomain(*cty))
							{
								lo_tight = iv.lower > TypeMinimum(*cty);
								hi_tight = iv.upper < TypeMaximum(*cty);
							}
							if (!lo_tight && !hi_tight)
								return;
							if (!seen_composite_iv.insert(ctid).second)
								return;
							const SmtExprId ce = translate_term(ctid, 0);
							if (ce == kInvalidSmtExpr)
								return;
							if (iv.lower == iv.upper)
							{
								query.AddPremise(
									query.Binary(SmtExprKind::Eq, ce, query.IntConst(iv.lower))
								);
								++added_premises;
							}
							else
							{
								if (lo_tight)
								{
									query.AddPremise(
										query.Binary(
											SmtExprKind::Ge, ce, query.IntConst(iv.lower))
									);
									++added_premises;
								}
								if (hi_tight && added_premises < kMaxPremises)
								{
									query.AddPremise(
										query.Binary(
											SmtExprKind::Le, ce, query.IntConst(iv.upper))
									);
									++added_premises;
								}
							}
						}
					);
				}
				if (!linear_only)
				{
					for (const auto& [t, k]: facts.not_equal_const)
					{
						if (added_premises >= kMaxPremises)
							break;
						if (!is_int_term(t) || !touches_relevant(t))
							continue;
						const Interval tiv = EvaluateTerm(t, facts);
						if (tiv.known && (tiv.lower > k || tiv.upper < k))
							continue;
						const std::uint64_t nk =
							(static_cast<std::uint64_t>(t) << 32)
							^ static_cast<std::uint64_t>(static_cast<std::int64_t>(k));
						if (!seen_ne_const.insert(nk).second)
							continue;
						const SmtExprId a = translate_term(t, 0);
						if (a != kInvalidSmtExpr)
						{
							query.AddPremise(query.Binary(SmtExprKind::Ne, a, query.IntConst(k)));
							++added_premises;
						}
					}
					for (const auto& [l, r]: facts.not_equal)
					{
						if (added_premises >= kMaxPremises)
							break;
						if (!is_int_term(l) || !is_int_term(r)
						    || (!touches_relevant(l) && !touches_relevant(r)))
							continue;
						if (!seen_ne_pair.insert(pair_key(l, r)).second)
							continue;
						const SmtExprId a = translate_term(l, 0);
						const SmtExprId b = translate_term(r, 0);
						if (a != kInvalidSmtExpr && b != kInvalidSmtExpr)
						{
							query.AddPremise(query.Binary(SmtExprKind::Ne, a, b));
							++added_premises;
						}
					}
					for (TermId nz: facts.nonzero)
					{
						if (added_premises >= kMaxPremises)
							break;
						if (!is_int_term(nz) || !touches_relevant(nz))
							continue;
						const Interval nz_iv = EvaluateTerm(nz, facts);
						if (nz_iv.known && (nz_iv.lower > 0 || nz_iv.upper < 0))
							continue;
						if (!seen_nz.insert(nz).second)
							continue;
						const SmtExprId a = translate_term(nz, 0);
						if (a != kInvalidSmtExpr)
						{
							query.AddPremise(query.Binary(SmtExprKind::Ne, a, query.IntConst(0)));
							++added_premises;
						}
					}
					if (hop <= 1)
					{
						for (const auto& [d1, d2]: facts.disjunctions)
						{
							if (added_premises >= kMaxPremises)
								break;
							if (!is_bool_term(d1) || !is_bool_term(d2))
								continue;
							if (focused_extra
							        ? (!touches_relevant(d1) || !touches_relevant(d2))
							        : (!touches_relevant(d1) && !touches_relevant(d2)))
								continue;
							if (focused_extra)
							{
								// In focused mode, keep only disjunctions whose leaves are
								// already relevant (prevents dragging in unrelated variables!).
								bool all_in = true;
								auto check_leaves = [&](TermId root)
								{
									std::array<TermId, 32> stk{};
									std::size_t            sp = 0;
									stk[sp++]                 = root;
									while (sp != 0 && all_in)
									{
										const TermId c = CanonicalAlias(stk[--sp], facts);
										const Term*  t = m_terms.Get(c);
										if (!t || t->operation == TermOperation::Constant)
											continue;
										if (t->operation == TermOperation::Place
										    || t->operation == TermOperation::Opaque
										    || t->operation == TermOperation::SpecCall
										    || t->operation == TermOperation::Element)
										{
											if (relevant_leaves.count(c) == 0)
												all_in = false;
											continue;
										}
										if (t->left != InvalidTerm && sp < stk.size())
											stk[sp++] = t->left;
										if (t->right != InvalidTerm && sp < stk.size())
											stk[sp++] = t->right;
									}
								};
								check_leaves(d1);
								check_leaves(d2);
								if (!all_in)
									continue;
							}
							if (!seen_disj.insert(pair_key(d1, d2)).second)
								continue;
							const SmtExprId a = translate_term(d1, 0);
							const SmtExprId b = translate_term(d2, 0);
							if (a != kInvalidSmtExpr && b != kInvalidSmtExpr)
							{
								query.AddPremise(query.Binary(SmtExprKind::Or, a, b));
								++added_premises;
							}
						}
					}
				}

				if (relevant_leaves.size() == prev_leaves && to_expand.empty())
					break;
			}

			// Final interval flush: ensure every leaf introduced on the last hop receives
			// its tight interval / length bounds even if `kMaxPremises` was nearly full.
			{
				std::size_t flush_added = 0;
				for (TermId leaf: relevant_leaves)
				{
					if (flush_added >= 32 || !expanded_leaves.insert(leaf).second)
						continue;
					const SmtExprId leaf_e = translate_term(leaf, 0);
					if (leaf_e == kInvalidSmtExpr)
						continue;
					const Term*             lt  = m_terms.Get(leaf);
					const VerificationType* lty = lt ? Type(lt->type) : nullptr;
					if (lty && lty->kind == VerificationTypeKind::Bool)
						continue;
					if (const Interval* iv = facts.intervals.Get(leaf); iv && iv->known)
					{
						if (iv->lower == iv->upper)
						{
							query.AddPremise(
								query.Binary(SmtExprKind::Eq, leaf_e, query.IntConst(iv->lower)));
							++flush_added;
						}
						else
						{
							query.AddPremise(
								query.Binary(SmtExprKind::Ge, leaf_e, query.IntConst(iv->lower)));
							query.AddPremise(
								query.Binary(SmtExprKind::Le, leaf_e, query.IntConst(iv->upper)));
							flush_added += 2;
						}
					}
					if (lt && lt->operation == TermOperation::Length)
					{
						const TermId seq = CanonicalAlias(lt->left, facts);
						if (const Interval* liv = facts.length_intervals.Get(seq);
						    liv && liv->known)
						{
							if (liv->lower > 0)
							{
								query.AddPremise(
									query.Binary(SmtExprKind::Ge, leaf_e, query.IntConst(liv->lower)));
								++flush_added;
							}
							if (liv->upper < static_cast<Int128>(std::numeric_limits<std::uint64_t>::max()))
							{
								query.AddPremise(
									query.Binary(SmtExprKind::Le, leaf_e, query.IntConst(liv->upper)));
								++flush_added;
							}
						}
					}
				}
			}

			// Sound post-BFS congruence tightening across all discovered relevant leaves:
			// if `a ≡ b (mod g)` (`g > 1`) and `a < b`, then `a + g <= b` (pure linear!).
			if (relevant_leaves.size() >= 2 && relevant_leaves.size() <= 32)
			{
				auto eval_leaf_cong = [&](TermId t) -> Congruence
				{
					Congruence cg = EvaluateCongruence(t, facts);
					if (cg.known)
						return cg;
					const Term* tn = m_terms.Get(t);
					if (tn && tn->operation == TermOperation::Length)
					{
						const TermId seq = CanonicalAlias(tn->left, facts);
						for (TermId k: facts.congruences.Keys())
						{
							const Term* kn = m_terms.Get(k);
							if (kn && kn->operation == TermOperation::Length
							    && CanonicalAlias(kn->left, facts) == seq)
							{
								if (const Congruence* kcg = facts.congruences.Get(k);
								    kcg && kcg->known)
									return *kcg;
							}
						}
					}
					return Congruence::Unknown();
				};
				std::vector<std::pair<TermId, Congruence>> cong_leaves;
				for (TermId leaf: relevant_leaves)
				{
					const Congruence cg = eval_leaf_cong(leaf);
					if (cg.known && cg.modulus > 1 && cg.modulus <= 1024)
						cong_leaves.emplace_back(leaf, cg);
				}
				std::size_t cong_added = 0;
				for (std::size_t i = 0; i < cong_leaves.size() && cong_added < 12; ++i)
				{
					for (std::size_t j = 0; j < cong_leaves.size() && cong_added < 12; ++j)
					{
						if (i == j)
							continue;
						const std::uint64_t gap =
							CommonCongruenceGap(cong_leaves[i].second, cong_leaves[j].second);
						if (gap <= 1 || gap > 1024)
							continue;
						const TermId a_tid = cong_leaves[i].first;
						const TermId b_tid = cong_leaves[j].first;
						// For Length terms with Invalid type, also check typed Length in `facts`.
						auto proves_lt = [&](TermId x, TermId y) -> bool
						{
							if (ProveStrictLess(x, y, facts))
								return true;
							const Term* yn = m_terms.Get(y);
							if (yn && yn->operation == TermOperation::Length)
							{
								const TermId seq = CanonicalAlias(yn->left, facts);
								if (ProvesTermBelowLength(x, seq, facts))
									return true;
							}
							if (const Term* xn = m_terms.Get(x))
							{
								const Term   xcopy = *xn;
								const TermId one   = m_terms.Intern(Term{
                                    TermOperation::Constant,
                                    InvalidTerm,
                                    InvalidTerm,
                                    xcopy.type,
                                    xcopy.function,
                                    PlaceId::Invalid(),
                                    1,
                                    false,
                                });
								const TermId succ = m_terms.Intern(Term{
									TermOperation::Add,
									x,
									one,
									xcopy.type,
									xcopy.function,
									PlaceId::Invalid(),
									0,
									false,
								});
								if (ProvesTermLessEqual(succ, y, facts))
									return true;
							}
							return false;
						};
						if (!proves_lt(a_tid, b_tid))
							continue;
						const SmtExprId ae = as_int_expr(translate_term(a_tid, 0));
						const SmtExprId be = as_int_expr(translate_term(b_tid, 0));
						if (ae != kInvalidSmtExpr && be != kInvalidSmtExpr && ae != be)
						{
							query.AddPremise(query.Binary(
								SmtExprKind::Le,
								query.Binary(
									SmtExprKind::Add,
									ae,
									query.IntConst(static_cast<SmtInt128>(gap))),
								be));
							++cong_added;
						}
					}
				}
			}

			// Sound UF & Array-Element congruence across all discovered leaves in `relevant_leaves`:
			// 1) Two `SpecCall` leaves of the same function with congruent args => `s1 == s2`.
			// 2) Two `Element(seq, idx)` leaves on the same canonical array with congruent
			//    indices (ignoring `Term::function` / widening `Convert` differences!) => `e1 == e2`.
			{
				std::vector<TermId> spec_leaves;
				std::vector<TermId> elem_leaves;
				for (TermId leaf: relevant_leaves)
				{
					const Term* lt = m_terms.Get(leaf);
					if (lt && lt->operation == TermOperation::SpecCall)
						spec_leaves.push_back(leaf);
					else if (lt && lt->operation == TermOperation::Element)
						elem_leaves.push_back(leaf);
				}
				std::size_t uf_pairs = 0;
				for (std::size_t i = 0; i < spec_leaves.size() && uf_pairs < 16; ++i)
				{
					const Term* t1 = m_terms.Get(spec_leaves[i]);
					if (!t1)
						continue;
					for (std::size_t j = i + 1; j < spec_leaves.size() && uf_pairs < 16; ++j)
					{
						const Term* t2 = m_terms.Get(spec_leaves[j]);
						if (!t2 || t2->function != t1->function)
							continue;
						if (!TermsCongruent(spec_leaves[i], spec_leaves[j], facts))
							continue;
						if (!seen_le.insert(pair_key(spec_leaves[i], spec_leaves[j])).second)
							continue;
						seen_le.insert(pair_key(spec_leaves[j], spec_leaves[i]));
						const SmtExprId e1 = translate_term(spec_leaves[i], 0);
						const SmtExprId e2 = translate_term(spec_leaves[j], 0);
						if (e1 != kInvalidSmtExpr && e2 != kInvalidSmtExpr && e1 != e2)
						{
							query.AddPremise(query.Binary(SmtExprKind::Eq, e1, e2));
							++uf_pairs;
						}
					}
				}
				for (std::size_t i = 0; i < elem_leaves.size() && uf_pairs < 24; ++i)
				{
					const Term* t1 = m_terms.Get(elem_leaves[i]);
					if (!t1)
						continue;
					const TermId s1 = CanonicalAlias(t1->left, facts);
					const TermId i1 = UnwrapValuePreservingConvert(t1->right, facts);
					for (std::size_t j = i + 1; j < elem_leaves.size() && uf_pairs < 24; ++j)
					{
						const Term* t2 = m_terms.Get(elem_leaves[j]);
						if (!t2)
							continue;
						if (CanonicalAlias(t2->left, facts) != s1)
							continue;
						const TermId i2 = UnwrapValuePreservingConvert(t2->right, facts);
						if (!TermsCongruent(i1, i2, facts))
							continue;
						if (!seen_le.insert(pair_key(elem_leaves[i], elem_leaves[j])).second)
							continue;
						seen_le.insert(pair_key(elem_leaves[j], elem_leaves[i]));
						const SmtExprId e1 = translate_term(elem_leaves[i], 0);
						const SmtExprId e2 = translate_term(elem_leaves[j], 0);
						if (e1 != kInvalidSmtExpr && e2 != kInvalidSmtExpr && e1 != e2)
						{
							query.AddPremise(query.Binary(SmtExprKind::Eq, e1, e2));
							++uf_pairs;
						}
					}
				}
			}

			if (!linear_only)
				++m_result.statistics.smt_queries;
			const CanonicalSmtVC canonical = CanonicalizeSmtQuery(query, m_options.smt.rlimit);
			const std::string    version   = m_smt_backend->Version();

			SmtResult smt_res;
			if (m_proof_cache)
			{
				if (auto cached = m_proof_cache->Lookup(query, canonical.hash, version))
				{
					++m_result.statistics.smt_cache_hits;
					smt_res = std::move(*cached);
				}
			}
			if (!smt_res.cache_hit)
			{
				smt_res = m_smt_backend->Check(query, m_options.smt.rlimit);
				if (m_proof_cache
				    && (smt_res.verdict == SmtVerdict::Unsat
				        || (!linear_only && smt_res.verdict == SmtVerdict::Sat
				            && !has_approximated_leaf)))
					m_proof_cache->Store(query, smt_res);
			}

			if (smt_res.verdict == SmtVerdict::Unsat)
			{
				if (linear_only)
					++m_result.statistics.smt_queries;
				++m_result.statistics.smt_proved;
				pass_out.proved = true;
				// ProofKernel's IR provenance checker does not unfold `spec` summaries or
				// synthesized `Conditional` ITE disjunctions. In non-strict mode, record an
				// honest DomainStep witness (the SMT query itself was still verified by
				// SmtProofChecker); in `--strict-kernel` mode, always attach the proof so
				// ProofKernel enforces full IR-grounded provenance.
				if (!has_ite_or_spec || m_options.strict_kernel)
				{
					pass_out.proof     = std::move(smt_res.proof);
					pass_out.rup_proof = std::move(smt_res.rup_proof);
				}
				// Record explicit IR provenance bindings for every query variable so the
				// ProofKernel can independently ground every Farkas constraint and RUP check.
				std::unordered_map<TermId, ValueId> term_to_val;
				if (InRange(m_current_fn, m_module.functions.size()))
				{
					const VerificationFunction& cur_fn = m_module.functions[m_current_fn.value];
					term_to_val.reserve(cur_fn.values.size());
					for (std::uint32_t vi = 0; vi < cur_fn.values.size(); ++vi)
					{
						const ValueId vid = ValueId::FromIndex(vi);
						const TermId  vt  = CanonicalAlias(m_terms.ForValue(m_current_fn, vid), facts);
						if (vt != InvalidTerm)
							term_to_val.emplace(vt, vid);
					}
				}
				pass_out.ir_bindings.reserve(leaf_vars.size());
				for (const auto& [ltid, svid]: leaf_vars)
				{
					KernelIrVarBinding b;
					b.var_id     = svid;
					b.kind       = KernelIrVarKind::Aux;
					b.ir_id      = 0;
					const Term* lt = m_terms.Get(ltid);
					if (lt && lt->operation == TermOperation::Place
					    && lt->function == m_current_fn && lt->place.IsValid())
					{
						b.kind  = KernelIrVarKind::Place;
						b.ir_id = lt->place.value;
					}
					else if (lt && lt->operation == TermOperation::Length)
					{
						const TermId seq = CanonicalAlias(lt->left, facts);
						const Term*  st  = m_terms.Get(seq);
						if (st && st->operation == TermOperation::Place
						    && st->function == m_current_fn && st->place.IsValid())
						{
							b.kind  = KernelIrVarKind::PlaceLength;
							b.ir_id = st->place.value;
						}
						else if (auto vit = term_to_val.find(seq); vit != term_to_val.end())
						{
							b.kind  = KernelIrVarKind::ValueLength;
							b.ir_id = vit->second.value;
						}
					}
					else if (auto vit = term_to_val.find(ltid); vit != term_to_val.end())
					{
						b.kind  = KernelIrVarKind::Value;
						b.ir_id = vit->second.value;
					}
					pass_out.ir_bindings.push_back(b);
				}
				std::sort(
					pass_out.ir_bindings.begin(),
					pass_out.ir_bindings.end(),
					[](const KernelIrVarBinding& a, const KernelIrVarBinding& b)
					{ return a.var_id < b.var_id; }
				);
				return true;
			}
			if (!linear_only && !focused_extra && smt_res.verdict == SmtVerdict::Sat
			    && !has_approximated_leaf && !smt_res.model.empty())
			{
				// Validate the candidate counterexample against exact boolean/scalar path facts
				// before emitting it so an under-constrained SMT slice never reports an
				// unreachable assignment contradicting dominating CFG path conditions.
				bool model_consistent = true;
				for (const auto& [ltid, svid]: leaf_vars)
				{
					const Interval* iv = facts.intervals.Get(ltid);
					if (!iv || !iv->known || iv->lower != iv->upper)
						continue;
					if (svid >= query.Vars().size())
						continue;
					const std::string& vname = query.Vars()[svid].name;
					for (const auto& entry: smt_res.model)
					{
						if (entry.name != vname)
							continue;
						const Term*             lt  = m_terms.Get(ltid);
						const VerificationType* lty = lt ? Type(lt->type) : nullptr;
						if (lty && lty->kind == VerificationTypeKind::Bool)
						{
							const std::string expected = (iv->lower != 0) ? "true" : "false";
							if (entry.value != expected)
								model_consistent = false;
						}
						break;
					}
					if (!model_consistent)
						break;
				}
				if (model_consistent)
				{
					++m_result.statistics.smt_counterexamples;
					pass_out.counterexample.reserve(smt_res.model.size());
					for (const auto& entry: smt_res.model)
						pass_out.counterexample.emplace_back(entry.name, entry.value);
				}
				return false;
			}
			if (!linear_only && !focused_extra)
				++m_result.statistics.smt_unknowns;
			return false;
			};

			// Fast Tier-2a0 direct pure-linear slice, then Tier-2a1 per-leaf frontier
			// pure-linear slice, then focused extra-premises passes (if provided), then full pass.
			if (run_pass(0, out))
				return out;
			if (run_pass(1, out))
				return out;
			if (add_extra_premises && run_pass(2, out))
				return out;
			if (add_extra_premises && run_pass(3, out))
				return out;
			(void)run_pass(4, out);
			return out;
		}

		IRProver::SmtFallbackOutcome IRProver::TrySmtConditionFallback(
			VerificationObligationKind kind,
			TermId                     condition,
			const Facts&               facts
		)
		{
			const TermId cond_canon = CanonicalAlias(condition, facts);
			const Term*  cond_node  = m_terms.Get(cond_canon);
			if (cond_node && cond_node->operation == TermOperation::Forall)
			{
				const Term   fc     = *cond_node;
				const Term*  bounds = m_terms.Get(fc.right);
				if (!bounds || bounds->operation != TermOperation::Choice
				    || fc.left == InvalidTerm || bounds->left == InvalidTerm
				    || bounds->right == InvalidTerm)
					return {};
				const TermId lo        = CanonicalAlias(bounds->left, facts);
				const TermId hi        = CanonicalAlias(bounds->right, facts);
				const TermId body      = fc.left;
				const bool   inclusive = (fc.value != 0);
				const TermId sk        = m_terms.Place(fc.function, fc.place);
				if (sk == InvalidTerm)
					return {};

				Facts sk_facts = facts;
				sk_facts.live_places.Set(sk, 1);
				if (const VerificationType* sk_ty = Type(sk))
				{
					const Interval dom = DeclaredInterval(*sk_ty);
					if (dom.known)
						sk_facts.intervals.Set(sk, dom);
				}
				InsertSortedUnique(sk_facts.less_equal, std::pair<TermId, TermId>{lo, sk});
				if (inclusive)
					InsertSortedUnique(sk_facts.less_equal, std::pair<TermId, TermId>{sk, hi});
				else
				{
					InsertSortedUnique(sk_facts.less_than, std::pair<TermId, TermId>{sk, hi});
					InsertSortedUnique(sk_facts.less_equal, std::pair<TermId, TermId>{sk, hi});
				}
				ReduceFacts(sk_facts);

				return RunSmtFallback(
					kind,
					sk_facts,
					[&](SmtQuery&                               q,
					    const std::function<SmtExprId(TermId)>& tr_val,
					    const std::function<SmtExprId(TermId)>&) -> SmtExprId
					{
						const SmtExprId sk_e = tr_val(sk);
						const SmtExprId lo_e = tr_val(lo);
						const SmtExprId hi_e = tr_val(hi);
						const SmtExprId bd_e = tr_val(body);
						if (sk_e == kInvalidSmtExpr || lo_e == kInvalidSmtExpr
						    || hi_e == kInvalidSmtExpr || bd_e == kInvalidSmtExpr)
							return kInvalidSmtExpr;
						const SmtExprId range_e = q.Binary(
							SmtExprKind::And,
							q.Binary(SmtExprKind::Le, lo_e, sk_e),
							q.Binary(
								inclusive ? SmtExprKind::Le : SmtExprKind::Lt, sk_e, hi_e));
						return q.Binary(SmtExprKind::Implies, range_e, bd_e);
					},
					[&](SmtQuery&                               q,
					    const std::function<SmtExprId(TermId)>& tr_val,
					    const std::function<SmtExprId(TermId)>&,
					    bool                                    include_spec_base)
					{
						const SmtExprId sk_e = tr_val(sk);
						if (sk_e == kInvalidSmtExpr)
							return;
						std::vector<TermId> all_specs;
						std::vector<TermId> body_seqs;
						auto collect_body_info = [&](TermId root, bool collect_s)
						{
							std::array<TermId, 96> stk{};
							std::size_t            sp = 0;
							stk[sp++]                 = root;
							while (sp != 0 && all_specs.size() < 24)
							{
								const TermId cur = CanonicalAlias(stk[--sp], sk_facts);
								const Term*  tn  = m_terms.Get(cur);
								if (!tn)
									continue;
								if (collect_s && tn->operation == TermOperation::Element)
								{
									const TermId sq = CanonicalAlias(tn->left, sk_facts);
									if (std::find(body_seqs.begin(), body_seqs.end(), sq)
									    == body_seqs.end())
										body_seqs.push_back(sq);
								}
								if (tn->operation == TermOperation::SpecCall)
								{
									if (std::find(all_specs.begin(), all_specs.end(), cur)
									    == all_specs.end())
										all_specs.push_back(cur);
									SmallVector<TermId, 8> sargs;
									if (m_terms.UnpackSpecCall(cur, sargs))
										for (TermId sa: sargs)
											if (sp < stk.size())
												stk[sp++] = sa;
									continue;
								}
								if (tn->left != InvalidTerm && sp < stk.size())
									stk[sp++] = tn->left;
								if (tn->right != InvalidTerm && sp < stk.size())
									stk[sp++] = tn->right;
							}
						};
						auto term_mentions_sk = [&](TermId root) -> bool
						{
							std::array<TermId, 64> stk{};
							std::size_t            sp = 0;
							stk[sp++]                 = root;
							while (sp != 0)
							{
								const TermId cur = CanonicalAlias(stk[--sp], sk_facts);
								if (cur == sk)
									return true;
								const Term* tn = m_terms.Get(cur);
								if (!tn)
									continue;
								if (tn->operation == TermOperation::SpecCall)
								{
									SmallVector<TermId, 8> sargs;
									if (m_terms.UnpackSpecCall(cur, sargs))
										for (TermId sa: sargs)
											if (sp < stk.size())
												stk[sp++] = sa;
									continue;
								}
								if (tn->left != InvalidTerm && sp < stk.size())
									stk[sp++] = tn->left;
								if (tn->right != InvalidTerm && sp < stk.size())
									stk[sp++] = tn->right;
							}
							return false;
						};
						auto term_touches_body_seq = [&](TermId root) -> bool
						{
							if (body_seqs.empty())
								return true;
							std::array<TermId, 64> stk{};
							std::size_t            sp = 0;
							stk[sp++]                 = root;
							while (sp != 0)
							{
								const Term* tn = m_terms.Get(CanonicalAlias(stk[--sp], sk_facts));
								if (!tn)
									continue;
								if (tn->operation == TermOperation::Element)
								{
									const TermId sq = CanonicalAlias(tn->left, sk_facts);
									if (std::find(body_seqs.begin(), body_seqs.end(), sq)
									    != body_seqs.end())
										return true;
								}
								if (tn->left != InvalidTerm && sp < stk.size())
									stk[sp++] = tn->left;
								if (tn->right != InvalidTerm && sp < stk.size())
									stk[sp++] = tn->right;
							}
							return false;
						};
						collect_body_info(body, true);

						// 1) Instantiate every active overlapping `forall_facts` at `sk` as a
						//    guarded implication `(ff.lo <= sk && sk <= ff.hi) => ff.body[v := sk]`.
						for (const Facts::ForallFact& ff: facts.forall_facts)
						{
							if (!term_touches_body_seq(ff.body))
								continue;
							// Skip `ff` provably disjoint from `[lo, hi]`.
							const bool disjoint_below =
								ff.inclusive ? ProveStrictLess(ff.hi, lo, sk_facts)
								             : ProvesTermLessEqual(ff.hi, lo, sk_facts);
							const bool disjoint_above =
								inclusive ? ProveStrictLess(hi, ff.lo, sk_facts)
								          : ProvesTermLessEqual(hi, ff.lo, sk_facts);
							if (disjoint_below || disjoint_above)
								continue;
							Substitution sub;
							sub.Add(PlaceKey{ff.owner, ff.var_place}, sk);
							BoundedTermRewrite rw;
							TermId             inst_body =
								SubstituteSummaryTerm(ff.body, ff.owner, sub, rw, true);
							if (inst_body == InvalidTerm || rw.exhausted)
								continue;
							inst_body = SimplifyAdditiveTerm(inst_body);
							// If `ff`'s range is a single constant `k` (`ff.lo == ff.hi == k`,
							// inclusive), simplify any `Conditional` inside `inst_body` under `sk == k`
							// (e.g. `c in 0..=0 => 0 <= row_old` eliminates the inner `ite`!).
							const Interval flo_iv = EvaluateTerm(ff.lo, sk_facts);
							const Interval fhi_iv = EvaluateTerm(ff.hi, sk_facts);
							const bool     exact_singleton =
								ff.inclusive && flo_iv.known && fhi_iv.known
								&& flo_iv.lower == flo_iv.upper
								&& fhi_iv.lower == fhi_iv.upper
								&& flo_iv.lower == fhi_iv.lower;
							if (exact_singleton)
							{
								Facts pt_facts = sk_facts;
								pt_facts.intervals.Set(sk, flo_iv);
								ReduceFacts(pt_facts);
								const Term* ib = m_terms.Get(inst_body);
								if (ib && ib->operation == TermOperation::Equal)
								{
									const Term   ib_copy = *ib;
									const TermId sl      = SimplifyTerm(ib_copy.left, pt_facts);
									const TermId sr      = SimplifyTerm(ib_copy.right, pt_facts);
									if (sl != InvalidTerm && sr != InvalidTerm
									    && (sl != ib_copy.left || sr != ib_copy.right))
										inst_body = m_terms.Intern(Term{
											TermOperation::Equal, sl, sr, ib_copy.type,
											FunctionId::Invalid(), PlaceId::Invalid(), 0, false});
								}
							}
							collect_body_info(inst_body, false);
							const SmtExprId fl_e = tr_val(ff.lo);
							const SmtExprId fh_e = tr_val(ff.hi);
							const SmtExprId fb_e = tr_val(inst_body);
							if (fl_e == kInvalidSmtExpr || fh_e == kInvalidSmtExpr
							    || fb_e == kInvalidSmtExpr)
								continue;
							const bool known_lo = ProvesTermLessEqual(ff.lo, sk, sk_facts);
							const bool known_hi = ff.inclusive
							                        ? ProvesTermLessEqual(sk, ff.hi, sk_facts)
							                        : ProveStrictLess(sk, ff.hi, sk_facts);
							if (known_lo && known_hi)
								q.AddPremise(fb_e);
							else
							{
								SmtExprId g = kInvalidSmtExpr;
								if (known_lo)
									g = q.Binary(
										ff.inclusive ? SmtExprKind::Le : SmtExprKind::Lt,
										sk_e,
										fh_e);
								else if (known_hi)
									g = q.Binary(SmtExprKind::Le, fl_e, sk_e);
								else
									g = q.Binary(
										SmtExprKind::And,
										q.Binary(SmtExprKind::Le, fl_e, sk_e),
										q.Binary(
											ff.inclusive ? SmtExprKind::Le : SmtExprKind::Lt,
											sk_e,
											fh_e));
								q.AddPremise(q.Binary(SmtExprKind::Implies, g, fb_e));
							}
						}

						// 2) McCarthy read-over-write for every in-range `element_facts` entry on
						//    sequences touched by `body`: `(sk == ef.index) => (seq[sk] == ef.value)`.
						for (const Facts::ElementFact& ef: facts.element_facts)
						{
							const TermId ef_seq = CanonicalAlias(ef.sequence, sk_facts);
							if (!body_seqs.empty()
							    && std::find(body_seqs.begin(), body_seqs.end(), ef_seq)
							           == body_seqs.end())
								continue;
							if (ProveStrictLess(ef.index, lo, sk_facts)
							    || (inclusive ? ProveStrictLess(hi, ef.index, sk_facts)
							                  : ProvesTermLessEqual(hi, ef.index, sk_facts)))
								continue;
							const VerificationType* seq_ty = Type(ef.sequence);
							const VerificationTypeId elem_ty =
								(seq_ty && seq_ty->element)
									? seq_ty->element
									: (m_terms.Get(ef.value) ? m_terms.Get(ef.value)->type
									                         : VerificationTypeId::Invalid());
							if (!elem_ty)
								continue;
							const TermId elem_sk = m_terms.Intern(Term{
								TermOperation::Element,
								ef_seq,
								sk,
								elem_ty,
								FunctionId::Invalid(),
								PlaceId::Invalid(),
								0,
								false,
							});
							collect_body_info(ef.value, false);
							const SmtExprId idx_e  = tr_val(ef.index);
							const SmtExprId val_e  = tr_val(ef.value);
							const SmtExprId elem_e = tr_val(elem_sk);
							if (idx_e == kInvalidSmtExpr || val_e == kInvalidSmtExpr
							    || elem_e == kInvalidSmtExpr)
								continue;
							q.AddPremise(q.Binary(
								SmtExprKind::Implies,
								q.Binary(SmtExprKind::Eq, sk_e, idx_e),
								q.Binary(SmtExprKind::Eq, elem_e, val_e)));
						}

						// 3) Non-recursive guarded base-case unfolding from `m_function_summaries`
						//    for `SpecCall`s mentioning `sk` (simplifying tautological/false guards
						//    so DPLL split depth stays minimal!).
						auto simplify_guard_term = [&](const auto& self, TermId raw, int d) -> TermId
						{
							if (d > 8 || raw == InvalidTerm)
								return raw;
							const TermId cur = CanonicalAlias(raw, sk_facts);
							const Term*  tn  = m_terms.Get(cur);
							if (!tn)
								return cur;
							if (tn->operation == TermOperation::LogicalAnd)
							{
								const TermId a = self(self, tn->left, d + 1);
								const TermId b = self(self, tn->right, d + 1);
								if (a == InvalidTerm || b == InvalidTerm)
									return InvalidTerm;
								const auto is_taut = [&](TermId t) -> bool
								{
									const Term* x = m_terms.Get(t);
									if (!x || x->operation != TermOperation::LogicalOr)
										return false;
									const Term* xl = m_terms.Get(x->left);
									const Term* xr = m_terms.Get(x->right);
									return (xr && xr->operation == TermOperation::LogicalNot
									        && xr->left == x->left)
									    || (xl && xl->operation == TermOperation::LogicalNot
									        && xl->left == x->right);
								};
								if (is_taut(a) || ProveCondition(a, sk_facts))
									return b;
								if (is_taut(b) || ProveCondition(b, sk_facts))
									return a;
								if (a == tn->left && b == tn->right)
									return cur;
								return m_terms.Intern(Term{
									TermOperation::LogicalAnd, a, b, tn->type,
									FunctionId::Invalid(), PlaceId::Invalid(), 0, false});
							}
							if (tn->operation == TermOperation::LogicalOr)
							{
								const TermId a = self(self, tn->left, d + 1);
								const TermId b = self(self, tn->right, d + 1);
								if (a == InvalidTerm || b == InvalidTerm)
									return InvalidTerm;
								if (ProveConditionFalse(a, sk_facts))
									return b;
								if (ProveConditionFalse(b, sk_facts))
									return a;
								if (a == tn->left && b == tn->right)
									return cur;
								return m_terms.Intern(Term{
									TermOperation::LogicalOr, a, b, tn->type,
									FunctionId::Invalid(), PlaceId::Invalid(), 0, false});
							}
							return cur;
						};
						for (TermId stid: all_specs)
						{
							if (!include_spec_base)
								break;
							if (!term_mentions_sk(stid))
								continue;
							const Term* sn = m_terms.Get(stid);
							if (!sn || sn->operation != TermOperation::SpecCall
							    || !InRange(sn->function, m_module.functions.size())
							    || !InRange(sn->function, m_function_summaries.size())
							    || m_function_summary_states[sn->function.value] != 2)
								continue;
							const auto& callee  = m_module.functions[sn->function.value];
							const auto& summary = m_function_summaries[sn->function.value];
							if (!summary.guarded_complete)
								continue;
							SmallVector<TermId, 8> sargs;
							if (!m_terms.UnpackSpecCall(stid, sargs))
								continue;
							Substitution  sub;
							std::uint32_t pi = 0;
							for (const VerificationSymbol& sym: callee.symbols)
							{
								if (sym.kind == VerificationSymbolKind::Parameter
								    && pi < sargs.size())
									sub.Add(PlaceKey{callee.id, sym.place}, sargs[pi++]);
							}
							const SmtExprId se = tr_val(stid);
							if (se == kInvalidSmtExpr)
								continue;
							for (const GuardedResultCase& gc: summary.guarded_results)
							{
								// Only emit base-case (non-SpecCall) guarded equations here.
								const Term* rn = m_terms.Get(gc.result);
								if (!rn || rn->operation == TermOperation::SpecCall)
									continue;
								BoundedTermRewrite rw;
								TermId g_t =
									SubstituteSummaryTerm(gc.guard, callee.id, sub, rw);
								const TermId r_t =
									SubstituteSummaryTerm(gc.result, callee.id, sub, rw);
								if (g_t == InvalidTerm || r_t == InvalidTerm || rw.exhausted)
									continue;
								g_t = simplify_guard_term(
									simplify_guard_term, SimplifyAdditiveTerm(g_t), 0);
								if (g_t == InvalidTerm || ProveConditionFalse(g_t, sk_facts))
									continue;
								const SmtExprId re = tr_val(SimplifyAdditiveTerm(r_t));
								if (re == kInvalidSmtExpr)
									continue;
								if (ProveCondition(g_t, sk_facts))
								{
									q.AddPremise(q.Binary(SmtExprKind::Eq, se, re));
									continue;
								}
								const SmtExprId ge = tr_val(g_t);
								if (ge != kInvalidSmtExpr)
									q.AddPremise(q.Binary(
										SmtExprKind::Implies,
										ge,
										q.Binary(SmtExprKind::Eq, se, re)));
							}
						}

						// 4) Conditional UF congruence for `SpecCall` pairs differing in 1 arg
						//    where at least one mentions `sk` and the differing arg is not provably
						//    unequal: `(a_j == b_j) => (s1 == s2)`.
						for (std::size_t i = 0; i < all_specs.size(); ++i)
						{
							const Term*            t1 = m_terms.Get(all_specs[i]);
							SmallVector<TermId, 8> a1;
							if (!t1 || !m_terms.UnpackSpecCall(all_specs[i], a1))
								continue;
							const bool m1 = term_mentions_sk(all_specs[i]);
							for (std::size_t j = i + 1; j < all_specs.size(); ++j)
							{
								if (!m1 && !term_mentions_sk(all_specs[j]))
									continue;
								const Term*            t2 = m_terms.Get(all_specs[j]);
								SmallVector<TermId, 8> a2;
								if (!t2 || t2->function != t1->function
								    || !m_terms.UnpackSpecCall(all_specs[j], a2)
								    || a1.size() != a2.size())
									continue;
								int diff_idx = -1;
								int diff_cnt = 0;
								for (std::size_t k = 0; k < a1.size(); ++k)
								{
									if (!TermsCongruent(a1[k], a2[k], sk_facts))
									{
										diff_idx = static_cast<int>(k);
										++diff_cnt;
									}
								}
								if (diff_cnt == 1)
								{
									if (ProveStrictLess(a1[diff_idx], a2[diff_idx], sk_facts)
									    || ProveStrictLess(a2[diff_idx], a1[diff_idx], sk_facts))
										continue;
									const SmtExprId s1e = tr_val(all_specs[i]);
									const SmtExprId s2e = tr_val(all_specs[j]);
									const SmtExprId x1e = tr_val(a1[diff_idx]);
									const SmtExprId x2e = tr_val(a2[diff_idx]);
									if (s1e != kInvalidSmtExpr && s2e != kInvalidSmtExpr
									    && x1e != kInvalidSmtExpr && x2e != kInvalidSmtExpr)
										q.AddPremise(q.Binary(
											SmtExprKind::Implies,
											q.Binary(SmtExprKind::Eq, x1e, x2e),
											q.Binary(SmtExprKind::Eq, s1e, s2e)));
								}
							}
						}
					}
				);
			}
			return RunSmtFallback(
				kind,
				facts,
				[&](SmtQuery&,
				    const std::function<SmtExprId(TermId)>& tr_val,
				    const std::function<SmtExprId(TermId)>&) -> SmtExprId
				{ return tr_val(condition); }
			);
		}

		IRProver::SmtFallbackOutcome IRProver::TrySmtArithmeticFallback(
			VerificationOperation   operation,
			TermId                  left_term,
			TermId                  right_term,
			const VerificationType& type,
			const Facts&            facts
		)
		{
			if (!HasCompactDomain(type))
				return {};
			const Int128   lo   = TypeMinimum(type);
			const Int128   hi   = TypeMaximum(type);
			const Interval l_iv = (operation == VerificationOperation::CheckedShiftLeft)
			                          ? EvaluateTerm(left_term, facts)
			                          : Interval{};
			const Interval r_iv = (operation == VerificationOperation::CheckedShiftLeft)
			                          ? EvaluateTerm(right_term, facts)
			                          : Interval{};
			return RunSmtFallback(
				VerificationObligationKind::ArithmeticFits,
				facts,
				[&](SmtQuery&                               q,
				    const std::function<SmtExprId(TermId)>& tr_val,
				    const std::function<SmtExprId(TermId)>&) -> SmtExprId
				{
					const SmtExprId l = tr_val(left_term);
					const SmtExprId r = tr_val(right_term);
					if (l == kInvalidSmtExpr || r == kInvalidSmtExpr)
						return kInvalidSmtExpr;
					SmtExprId res = kInvalidSmtExpr;
					if (operation == VerificationOperation::CheckedAdd)
						res = q.Binary(SmtExprKind::Add, l, r);
					else if (operation == VerificationOperation::CheckedSubtract)
						res = q.Binary(SmtExprKind::Sub, l, r);
					else if (operation == VerificationOperation::CheckedMultiply)
						res = q.Binary(SmtExprKind::Mul, l, r);
					else if (operation == VerificationOperation::CheckedShiftLeft)
					{
						if (r_iv.known && r_iv.lower == r_iv.upper && r_iv.lower >= 0
						    && r_iv.lower < static_cast<Int128>(type.bit_width)
						    && r_iv.lower < 126)
						{
							const Int128 factor = static_cast<Int128>(
								UInt128{1} << static_cast<unsigned>(r_iv.lower)
							);
							res = q.Binary(SmtExprKind::Mul, l, q.IntConst(factor));
						}
						else if (l_iv.known)
						{
							Int128 max_k = -1;
							const std::uint32_t limit = std::min<std::uint32_t>(type.bit_width, 126u);
							for (std::uint32_t k = 0; k < limit; ++k)
							{
								const Int128 factor = static_cast<Int128>(UInt128{1} << k);
								const auto   p_lo   = Mul128(l_iv.lower, factor);
								const auto   p_hi   = Mul128(l_iv.upper, factor);
								if (p_lo && p_hi && FitsType(*p_lo, type) && FitsType(*p_hi, type))
									max_k = static_cast<Int128>(k);
								else
									break;
							}
							if (max_k < 0)
								return kInvalidSmtExpr;
							const SmtExprId l_ok = q.Binary(
								SmtExprKind::And,
								q.Binary(SmtExprKind::Ge, l, q.IntConst(l_iv.lower)),
								q.Binary(SmtExprKind::Le, l, q.IntConst(l_iv.upper))
							);
							const SmtExprId r_ok = q.Binary(
								SmtExprKind::And,
								q.Binary(SmtExprKind::Ge, r, q.IntConst(0)),
								q.Binary(SmtExprKind::Le, r, q.IntConst(max_k))
							);
							return q.Binary(SmtExprKind::And, l_ok, r_ok);
						}
						else
							return kInvalidSmtExpr;
					}
					else
						return kInvalidSmtExpr;
					return q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::Ge, res, q.IntConst(lo)),
						q.Binary(SmtExprKind::Le, res, q.IntConst(hi))
					);
				}
			);
		}

		IRProver::SmtFallbackOutcome IRProver::TrySmtBoundsFallback(
			TermId                  sequence,
			TermId                  index,
			const VerificationType& sequence_type,
			const Facts&            facts
		)
		{
			return RunSmtFallback(
				VerificationObligationKind::IndexInBounds,
				facts,
				[&](SmtQuery&                               q,
				    const std::function<SmtExprId(TermId)>& tr_val,
				    const std::function<SmtExprId(TermId)>& tr_len) -> SmtExprId
				{
					const SmtExprId idx_e = tr_val(index);
					if (idx_e == kInvalidSmtExpr)
						return kInvalidSmtExpr;
					const SmtExprId len_e =
						sequence_type.kind == VerificationTypeKind::Array
							? q.IntConst(static_cast<SmtInt128>(sequence_type.array_length))
							: tr_len(sequence);
					if (len_e == kInvalidSmtExpr)
						return kInvalidSmtExpr;
					return q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::Ge, idx_e, q.IntConst(0)),
						q.Binary(SmtExprKind::Lt, idx_e, len_e)
					);
				}
			);
		}

		IRProver::SmtFallbackOutcome IRProver::TrySmtSubSliceFallback(
			TermId                  sequence,
			TermId                  start,
			TermId                  end,
			const VerificationType& sequence_type,
			const Facts&            facts
		)
		{
			return RunSmtFallback(
				VerificationObligationKind::SubSliceInBounds,
				facts,
				[&](SmtQuery&                               q,
				    const std::function<SmtExprId(TermId)>& tr_val,
				    const std::function<SmtExprId(TermId)>& tr_len) -> SmtExprId
				{
					const SmtExprId s_e = tr_val(start);
					const SmtExprId e_e = tr_val(end);
					if (s_e == kInvalidSmtExpr || e_e == kInvalidSmtExpr)
						return kInvalidSmtExpr;
					const SmtExprId len_e =
						sequence_type.kind == VerificationTypeKind::Array
							? q.IntConst(static_cast<SmtInt128>(sequence_type.array_length))
							: tr_len(sequence);
					if (len_e == kInvalidSmtExpr)
						return kInvalidSmtExpr;
					return q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::Ge, s_e, q.IntConst(0)),
						q.Binary(
							SmtExprKind::And,
							q.Binary(SmtExprKind::Le, s_e, e_e),
							q.Binary(SmtExprKind::Le, e_e, len_e)
						)
					);
				}
			);
		}

		void IRProver::Obligation(
			VerificationObligationKind                       kind,
			OriginId                                         origin,
			bool                                             proved,
			std::string                                      message,
			std::string                                      detail,
			std::vector<std::pair<std::string, std::string>> counterexample,
			ProofWitness                                     witness
		)
		{
			const SourceSpan span = Span(origin);
			m_result.outcomes.push_back(
				VerificationObligationOutcome{kind, span, proved}
			);
			if (proved)
			{
				// `NonredundantRequires` is a lint check (proving the absence of a deduction
				// from the abstract domain is not a safety certificate), so never emit a
				// synthetic ConstantEval certificate entry for it.
				if (kind == VerificationObligationKind::NonredundantRequires)
					return;
				if (witness.kind == ProofWitnessKind::DomainStep && witness.rule_name.empty())
					witness.rule_name = std::string("abstract_domain_")
					                  + VerificationObligationKindName(kind);
				std::uint32_t clause_idx = 0;
				for (std::size_t i = m_result.certificate.obligations.size(); i > 0; --i)
				{
					const ObligationCertificate& prev = m_result.certificate.obligations[i - 1];
					if (prev.function_id == m_current_fn && prev.instruction_id == m_current_inst
					    && prev.kind == kind)
						++clause_idx;
				}
				m_result.certificate.obligations.push_back(
					ObligationCertificate{
						m_current_fn,
						m_current_block,
						m_current_inst,
						kind,
						clause_idx,
						span,
						std::move(witness),
					}
				);
				return;
			}
			++m_result.unresolved_count;
			if (!counterexample.empty())
			{
				std::string witness_str = "counterexample: ";
				for (std::size_t i = 0; i < counterexample.size(); ++i)
				{
					if (i != 0)
						witness_str += ", ";
					witness_str += counterexample[i].first + " = " + counterexample[i].second;
				}
				if (!detail.empty())
					detail += "\n";
				detail += witness_str;
			}
			Diagnostic diag{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Prover,
				span,
				std::move(message),
				std::move(detail),
				VerificationObligationKindName(kind),
				std::move(counterexample),
				SuggestionForObligation(kind),
			};
			m_result.diagnostics.push_back(std::move(diag));
		}

		Facts IRProver::BindCallFacts(
			const VerificationFunction&    caller,
			const VerificationInstruction& call,
			const VerificationFunction&    callee,
			const Facts&                   caller_facts
		)
		{
			Facts bound(m_fact_storage);
			SmallVector<TermId, 16> actual_terms;
			SmallVector<TermId, 16> formal_terms;
			auto bind_leaf = [&](PlaceId formal_place, VerificationTypeId formal_type_id, TermId actual)
			{
				const TermId canonical_actual = CanonicalAlias(actual, caller_facts);
				const TermId formal           = m_terms.Place(callee.id, formal_place);
				bound.live_places.Set(formal, 1);
				actual_terms.push_back(canonical_actual);
				formal_terms.push_back(formal);

				Interval                value          = EvaluateTerm(canonical_actual, caller_facts);
				const VerificationType* parameter_type = Type(formal_type_id);
				if (!value.known && parameter_type)
					value = DeclaredInterval(*parameter_type);
				if (value.known)
					bound.intervals.Set(formal, value);
				if (IsKnownNonzero(canonical_actual, caller_facts))
					InsertSortedUnique(bound.nonzero, formal);
				for (const auto& entry: caller_facts.not_equal_const)
					if (entry.first == canonical_actual)
						InsertSortedUnique(
							bound.not_equal_const,
							std::pair<TermId, Int128>{formal, entry.second}
						);

				if (!parameter_type
				    || (parameter_type->kind != VerificationTypeKind::Slice
				        && parameter_type->kind != VerificationTypeKind::Array
				        && parameter_type->kind != VerificationTypeKind::DynamicArray))
					return;
				const Interval length = EvaluateLength(canonical_actual, caller_facts);
				if (length.known)
					bound.length_intervals.Set(formal, length);
				if (const std::uint64_t* minimum =
				        caller_facts.minimum_lengths.Get(canonical_actual))
					bound.minimum_lengths.Set(formal, *minimum);
			};

			auto find_child_place = [](const VerificationFunction& fn,
			                           PlaceId                     parent,
			                           std::uint32_t               field_index) -> PlaceId
			{
				for (std::size_t idx = 0; idx < fn.places.size(); ++idx)
					if (fn.places[idx].parent == parent
					    && fn.places[idx].field_index == field_index)
						return PlaceId::FromIndex(static_cast<std::uint32_t>(idx));
				return PlaceId::Invalid();
			};

			auto bind_recursive = [&](const auto&        self,
			                          PlaceId            formal_place,
			                          VerificationTypeId formal_type_id,
			                          ValueId            actual_value,
			                          PlaceId            actual_place) -> void
			{
				const VerificationType* formal_type = Type(formal_type_id);
				if (formal_type && formal_type->kind == VerificationTypeKind::Struct)
				{
					const VerificationInstruction* def =
						InRange(actual_value, caller.values.size())
						    && InRange(
								caller.values[actual_value.value].definition,
								caller.instructions.size()
							)
						    ? &caller.instructions
								  [caller.values[actual_value.value].definition.value]
						    : nullptr;
					if (!actual_place && def && def->operation == VerificationOperation::Load)
						actual_place = def->place;
					for (std::size_t idx = 0; idx < callee.places.size(); ++idx)
					{
						if (callee.places[idx].parent != formal_place)
							continue;
						const PlaceId child_formal =
							PlaceId::FromIndex(static_cast<std::uint32_t>(idx));
						const std::uint32_t field_idx = callee.places[idx].field_index;
						ValueId             child_val;
						PlaceId             child_actual_place;
						if (def && def->operation == VerificationOperation::ConstructAggregate
						    && field_idx < def->operand_count)
							child_val = caller.operands[def->first_operand + field_idx];
						else if (actual_place)
							child_actual_place =
								find_child_place(caller, actual_place, field_idx);
						self(
							self,
							child_formal,
							callee.places[idx].type,
							child_val,
							child_actual_place
						);
					}
					return;
				}
				const TermId actual_term =
					actual_value       ? m_terms.ForValue(caller.id, actual_value)
					: actual_place     ? m_terms.Place(caller.id, actual_place)
					                   : InvalidTerm;
				bind_leaf(formal_place, formal_type_id, actual_term);
			};

			std::uint32_t parameter_index = 0;
			for (const VerificationSymbol& symbol: callee.symbols)
			{
				if (symbol.kind != VerificationSymbolKind::Parameter)
					continue;
				if (parameter_index >= call.operand_count)
					break;
				const ValueId argument = caller.operands[call.first_operand + parameter_index++];
				bind_recursive(
					bind_recursive,
					symbol.place,
					symbol.type,
					argument,
					PlaceId::Invalid()
				);
			}

			for (std::size_t left = 0; left < actual_terms.size(); ++left)
				for (std::size_t right = 0; right < actual_terms.size(); ++right)
				{
					if (left != right
					    && ProvesTermLessEqual(
						   actual_terms[left],
						   actual_terms[right],
						   caller_facts
					   ))
						InsertSortedUnique(
							bound.less_equal,
							std::pair<TermId, TermId>{formal_terms[left], formal_terms[right]}
						);
					if (left != right
					    && std::binary_search(
						   caller_facts.less_than.begin(),
						   caller_facts.less_than.end(),
						   std::pair<TermId, TermId>{actual_terms[left], actual_terms[right]}
					   ))
						InsertSortedUnique(
							bound.less_than,
							std::pair<TermId, TermId>{formal_terms[left], formal_terms[right]}
						);
					if (actual_terms[left] == InvalidTerm || actual_terms[right] == InvalidTerm)
						continue;
					for (TermId candidate: caller_facts.less_than_length.Keys())
						if (const TermId* sequence = caller_facts.less_than_length.Get(candidate))
							if (CanonicalAlias(*sequence, caller_facts) == actual_terms[right]
							    && ProvesTermLessEqual(
								   actual_terms[left],
								   candidate,
								   caller_facts
								   ))
							{
								bound.less_than_length.Set(formal_terms[left], formal_terms[right]);
								break;
							}
				}

			for (std::size_t sequence = 0; sequence < actual_terms.size(); ++sequence)
				if (const TermId* source = caller_facts.length_sources.Get(actual_terms[sequence]))
					for (std::size_t scalar = 0; scalar < actual_terms.size(); ++scalar)
						if (CanonicalAlias(*source, caller_facts) == actual_terms[scalar])
						{
							bound.length_sources.Set(formal_terms[sequence], formal_terms[scalar]);
							break;
						}
			ReduceFacts(bound);
			return bound;
		}

		TermId IRProver::ResolveValueSources(
			TermId             term_id,
			const Facts&       facts,
			BoundedTermRewrite& rewrite
		) const
		{
			if (term_id == InvalidTerm || rewrite.exhausted)
				return InvalidTerm;
			term_id = CanonicalAlias(term_id, facts);
			for (std::size_t index = 0; index < rewrite.memo_size; ++index)
				if (rewrite.memo[index].first == term_id)
					return rewrite.memo[index].second;
			if (!rewrite.Spend())
				return InvalidTerm;

			TermId result = term_id;
			if (const TermId* source = facts.value_sources.Get(term_id);
			    source && *source != term_id)
				result = ResolveValueSources(*source, facts, rewrite);
			else
			{
				const Term* term = m_terms.Get(term_id);
				if (!term)
					result = InvalidTerm;
				else
				{
					const Term   copy = *term;
					const TermId left = copy.left == InvalidTerm
					                      ? InvalidTerm
					                      : ResolveValueSources(copy.left, facts, rewrite);
					const TermId right = copy.right == InvalidTerm
					                       ? InvalidTerm
					                       : ResolveValueSources(copy.right, facts, rewrite);
					if ((copy.left != InvalidTerm && left == InvalidTerm)
					    || (copy.right != InvalidTerm && right == InvalidTerm))
						result = InvalidTerm;
					else if (left != copy.left || right != copy.right)
					{
						Term rebuilt  = copy;
						rebuilt.left  = left;
						rebuilt.right = right;
						result        = m_terms.Intern(rebuilt);
					}
				}
			}
			if (rewrite.memo_size < rewrite.memo.size())
				rewrite.memo[rewrite.memo_size++] = {term_id, result};
			else
				rewrite.exhausted = true;
			return rewrite.exhausted ? InvalidTerm : result;
		}

		TermId IRProver::SubstituteSummaryTerm(
			TermId              term_id,
			FunctionId          function,
			const Substitution& substitution,
			BoundedTermRewrite& rewrite,
			bool                keep_unmapped
		) const
		{
			if (term_id == InvalidTerm || rewrite.exhausted)
				return InvalidTerm;
			for (std::size_t index = 0; index < rewrite.memo_size; ++index)
				if (rewrite.memo[index].first == term_id)
					return rewrite.memo[index].second;
			if (!rewrite.Spend())
				return InvalidTerm;

			const Term* term = m_terms.Get(term_id);
			TermId result = InvalidTerm;
			if (term && term->operation == TermOperation::Place)
			{
				if (term->function == function)
					result = substitution.Find(term->function, term->place);
				if (result == InvalidTerm && keep_unmapped)
					result = term_id;
			}
			else if (term)
			{
				const Term   copy = *term;
				const TermId left = copy.left == InvalidTerm
				                      ? InvalidTerm
				                      : SubstituteSummaryTerm(
						                    copy.left,
						                    function,
						                    substitution,
						                    rewrite,
						                    keep_unmapped
					                    );
				const TermId right = copy.right == InvalidTerm
				                       ? InvalidTerm
				                       : SubstituteSummaryTerm(
						                     copy.right,
						                     function,
						                     substitution,
						                     rewrite,
						                     keep_unmapped
					                     );
				if ((copy.left == InvalidTerm || left != InvalidTerm)
				    && (copy.right == InvalidTerm || right != InvalidTerm))
				{
					Term rebuilt  = copy;
					rebuilt.left  = left;
					rebuilt.right = right;
					result        = m_terms.Intern(rebuilt);
				}
			}
			if (rewrite.memo_size < rewrite.memo.size())
				rewrite.memo[rewrite.memo_size++] = {term_id, result};
			else
				rewrite.exhausted = true;
			return rewrite.exhausted ? InvalidTerm : result;
		}

		TermId IRProver::BooleanConstant(bool value) const
		{
			if (!m_bool_type)
				return InvalidTerm;
			return m_terms.Intern(Term{
				TermOperation::Constant,
				InvalidTerm,
				InvalidTerm,
				m_bool_type,
				FunctionId::Invalid(),
				PlaceId::Invalid(),
				value ? 1u : 0u,
				false,
			});
		}

		TermId IRProver::MakeLogicalNot(TermId term_id, BoundedTermRewrite& rewrite) const
		{
			const Term* term = m_terms.Get(term_id);
			if (!term || term->type != m_bool_type)
				return InvalidTerm;
			if (term->operation == TermOperation::Constant)
				return BooleanConstant(term->value == 0);
			if (term->operation == TermOperation::LogicalNot)
				return term->left;
			if (!rewrite.Spend())
				return InvalidTerm;
			return m_terms.Intern(Term{
				TermOperation::LogicalNot,
				term_id,
				InvalidTerm,
				m_bool_type,
				term->function,
				PlaceId::Invalid(),
				0,
				false,
			});
		}

		TermId IRProver::MakeLogicalBinary(
			TermOperation       operation,
			TermId              left,
			TermId              right,
			BoundedTermRewrite& rewrite
		) const
		{
			if (operation != TermOperation::LogicalAnd && operation != TermOperation::LogicalOr)
				return InvalidTerm;
			const Term* left_term  = m_terms.Get(left);
			const Term* right_term = m_terms.Get(right);
			if (!left_term || !right_term || left_term->type != m_bool_type
			    || right_term->type != m_bool_type)
				return InvalidTerm;
			if (left == right)
				return left;
			auto constant = [](const Term* term) -> std::optional<bool>
			{
				return term->operation == TermOperation::Constant
				         ? std::optional<bool>{term->value != 0}
				         : std::nullopt;
			};
			const auto left_value  = constant(left_term);
			const auto right_value = constant(right_term);
			if (operation == TermOperation::LogicalAnd)
			{
				if ((left_value && !*left_value) || (right_value && !*right_value))
					return BooleanConstant(false);
				if (left_value && *left_value)
					return right;
				if (right_value && *right_value)
					return left;
			}
			else
			{
				if ((left_value && *left_value) || (right_value && *right_value))
					return BooleanConstant(true);
				if (left_value && !*left_value)
					return right;
				if (right_value && !*right_value)
					return left;
			}
			if (!rewrite.Spend())
				return InvalidTerm;
			return m_terms.Intern(Term{
				operation,
				left,
				right,
				m_bool_type,
				left_term->function,
				PlaceId::Invalid(),
				0,
				false,
			});
		}

		TermId IRProver::MakeConditional(
			TermId              guard,
			TermId              when_true,
			TermId              when_false,
			BoundedTermRewrite& rewrite
		) const
		{
			const Term* guard_term = m_terms.Get(guard);
			const Term* true_term  = m_terms.Get(when_true);
			const Term* false_term = m_terms.Get(when_false);
			if (!guard_term || !true_term || !false_term || guard_term->type != m_bool_type
			    || true_term->type != false_term->type)
				return InvalidTerm;
			if (guard_term->operation == TermOperation::Constant)
				return guard_term->value == 0 ? when_false : when_true;
			if (when_true == when_false)
				return when_true;
			if (!rewrite.Spend())
				return InvalidTerm;
			const TermId choice = m_terms.Intern(Term{
				TermOperation::Choice,
				when_true,
				when_false,
				true_term->type,
				true_term->function,
				PlaceId::Invalid(),
				0,
				false,
			});
			if (choice == InvalidTerm || !rewrite.Spend())
				return InvalidTerm;
			return m_terms.Intern(Term{
				TermOperation::Conditional,
				guard,
				choice,
				true_term->type,
				true_term->function,
				PlaceId::Invalid(),
				0,
				false,
			});
		}

		bool IRProver::IsInstantiableResult(
			TermId                       term_id,
			FunctionId                   function,
			const SmallVector<PlaceId, 8>& stable_parameters
		) const
		{
			static constexpr std::size_t MaxTerms = BoundedTermRewrite::Capacity;
			std::array<TermId, MaxTerms> pending{};
			std::array<TermId, MaxTerms> seen{};
			std::size_t pending_count = 0;
			std::size_t seen_count    = 0;
			auto enqueue = [&](TermId candidate)
			{
				if (candidate == InvalidTerm)
					return true;
				if (std::find(seen.begin(), seen.begin() + seen_count, candidate)
				    != seen.begin() + seen_count)
					return true;
				if (seen_count >= MaxTerms)
					return false;
				seen[seen_count++]       = candidate;
				pending[pending_count++] = candidate;
				return true;
			};
			if (!enqueue(term_id))
				return false;
			while (pending_count != 0)
			{
				const Term* term = m_terms.Get(pending[--pending_count]);
				if (!term)
					return false;
				switch (term->operation)
				{
					case TermOperation::Place:
						if (term->function != function
						    || std::find(
							   stable_parameters.begin(),
							   stable_parameters.end(),
							   term->place
						       ) == stable_parameters.end()
						    || term->left != InvalidTerm || term->right != InvalidTerm)
							return false;
						break;
					case TermOperation::Constant:
					case TermOperation::FloatConstant:
					case TermOperation::Sequence:
						if (term->left != InvalidTerm || term->right != InvalidTerm)
							return false;
						break;
					case TermOperation::Length:
					case TermOperation::Convert:
					case TermOperation::FloatConvert:
					case TermOperation::FloatToInt:
					case TermOperation::FloatIsFinite:
					case TermOperation::FloatTrunc:
					case TermOperation::FloatFloor:
					case TermOperation::FloatCeil:
					case TermOperation::FloatRound:
					case TermOperation::FloatNegate:
					case TermOperation::Negate:
					case TermOperation::BitNot:
					case TermOperation::LogicalNot:
						if (term->left == InvalidTerm || term->right != InvalidTerm
						    || !enqueue(term->left))
							return false;
						break;
					case TermOperation::Invalid:
					case TermOperation::Opaque: return false;
					case TermOperation::SpecCall:
						if ((term->left != InvalidTerm && !enqueue(term->left))
						    || (term->right != InvalidTerm && !enqueue(term->right)))
							return false;
						break;
					case TermOperation::Forall:
						if (term->left == InvalidTerm || term->right == InvalidTerm
						    || !enqueue(term->right))
							return false;
						break;
					default:
						if (term->left == InvalidTerm || term->right == InvalidTerm
						    || !enqueue(term->left) || !enqueue(term->right))
							return false;
						break;
				}
			}
			return true;
		}

		void IRProver::ComputeGuardedResultSummary(
			const VerificationFunction&    function,
			const std::vector<BlockInput>&  inputs,
			const SmallVector<PlaceId, 8>& stable_parameters,
			FunctionSummary&                summary
		)
		{
			static constexpr std::size_t MaxBlocks       = 64;
			static constexpr std::size_t MaxEdges        = 128;
			static constexpr std::size_t MaxInstructions = 256;
			static constexpr std::size_t MaxParameters   = 8;
			static constexpr std::size_t MaxCases        = 8;
			static constexpr std::size_t MaxTerms        = BoundedTermRewrite::Capacity;

			auto scalar_type = [&](VerificationTypeId type_id)
			{
				const VerificationType* type = Type(type_id);
				return type && (type->kind == VerificationTypeKind::Bool
				                || type->kind == VerificationTypeKind::Integer
				                || type->kind == VerificationTypeKind::Enum);
			};
			if (summary.expression_result || !function.is_contract_pure || function.is_extern
			    || function.is_global_initializer || !function.entry
			    || !scalar_type(function.return_type))
				return;

			std::size_t parameter_count = 0;
			for (const VerificationSymbol& symbol: function.symbols)
			{
				if (symbol.kind == VerificationSymbolKind::Global)
					return;
				if (symbol.kind != VerificationSymbolKind::Parameter)
					continue;
				++parameter_count;
				if (symbol.out || !scalar_type(symbol.type))
					return;
			}
			for (const VerificationPlace& place: function.places)
				if (place.kind != VerificationPlaceKind::Scalar)
					return;

			const bool over_shape_budget = function.blocks.size() > MaxBlocks
			                            || function.edges.size() > MaxEdges
			                            || function.instructions.size() > MaxInstructions
			                            || parameter_count > MaxParameters;
			if (over_shape_budget)
			{
				++m_result.statistics.guarded_summary_budget_fallbacks;
				return;
			}

			auto is_parameter_place = [&](PlaceId place)
			{
				return std::any_of(
					function.symbols.begin(),
					function.symbols.end(),
					[&](const VerificationSymbol& symbol)
					{
						return symbol.kind == VerificationSymbolKind::Parameter
						    && symbol.place == place;
					}
				);
			};
			auto is_ghost_snapshot_place = [&](PlaceId place)
			{
				return std::any_of(
					function.symbols.begin(),
					function.symbols.end(),
					[&](const VerificationSymbol& symbol)
					{
						if (symbol.place != place)
							return false;
						if (symbol.kind == VerificationSymbolKind::EntrySnapshot)
							return true;
						const std::string_view name = m_module.String(symbol.name);
						return name.size() >= 4 && name.substr(0, 4) == "$dec";
					}
				);
			};
			for (const VerificationInstruction& instruction: function.instructions)
			{
				if (function.ensures_block && instruction.block == function.ensures_block)
					continue;
				bool parameter_materialization = false;
				switch (instruction.operation)
				{
					case VerificationOperation::AllocateAutomatic:
					case VerificationOperation::ByteStringConstant:
					case VerificationOperation::StringConstant:
					case VerificationOperation::Index:
					case VerificationOperation::SubSlice:
					case VerificationOperation::BitExtract:
					case VerificationOperation::Member:
					case VerificationOperation::RawPointer:
					case VerificationOperation::WideLoad:
					case VerificationOperation::CountTrailingZeros:
					case VerificationOperation::CountLeadingZeros:
					case VerificationOperation::ByteSwap:
					case VerificationOperation::BitReverse:
					case VerificationOperation::SimdMismatch16:
					case VerificationOperation::SimdMismatch32:
					case VerificationOperation::RangeHasNext:
					case VerificationOperation::RangeElement:
					case VerificationOperation::LookupTable: return;
					case VerificationOperation::Store:
						// A formal is represented by a synthesized self-store during IR
						// lowering, and functions with `ensures` / `decreases` materialize
						// read-only entry/measure snapshots. Verify those exact shapes.
						parameter_materialization =
							instruction.operand_count == 1
							&& ((OriginIs(instruction.origin, OriginKind::Synthesized)
							     && is_parameter_place(instruction.place)
							     && OperandTerm(function, instruction, 0)
							            == m_terms.Place(function.id, instruction.place))
							    || is_ghost_snapshot_place(instruction.place));
						if (!parameter_materialization)
							return;
						break;
					case VerificationOperation::Load:
						if (!InRange(instruction.place, function.places.size())
						    || function.places[instruction.place.value].kind
						           != VerificationPlaceKind::Scalar)
							return;
						break;
					case VerificationOperation::SpecCall:
						if (!InRange(instruction.callee, m_module.functions.size())
						    || !m_module.functions[instruction.callee.value].is_spec)
							return;
						break;
					case VerificationOperation::Call:
						if (!InRange(instruction.callee, m_module.functions.size()))
							return;
						{
							const VerificationFunction& callee =
								m_module.functions[instruction.callee.value];
							if (callee.id == function.id || callee.is_extern
							    || !callee.is_contract_pure)
								return;
						}
						break;
					default: break;
				}
				for (std::uint32_t effect_index = instruction.first_effect;
				     effect_index < instruction.first_effect + instruction.effect_count;
				     ++effect_index)
				{
					if (effect_index >= function.effects.size())
						return;
					const VerificationEffectKind kind = function.effects[effect_index].kind;
					const bool matching_parameter_materialization =
						parameter_materialization && kind == VerificationEffectKind::WritePlace
						&& instruction.operation == VerificationOperation::Store
						&& function.effects[effect_index].place == instruction.place;
					if ((kind == VerificationEffectKind::WritePlace
					     && !matching_parameter_materialization)
					    || kind == VerificationEffectKind::WriteRegion
					    || kind == VerificationEffectKind::Observable
					    || kind == VerificationEffectKind::UnknownWrite)
						return;
				}
			}

			std::array<bool, MaxBlocks> structurally_reachable{};
			std::array<BlockId, MaxBlocks> pending_blocks{};
			std::size_t pending_begin = 0;
			std::size_t pending_end   = 0;
			std::size_t reachable_count = 0;
			structurally_reachable[function.entry.value] = true;
			pending_blocks[pending_end++] = function.entry;
			while (pending_begin < pending_end)
			{
				const BlockId block_id = pending_blocks[pending_begin++];
				++reachable_count;
				const VerificationTerminator& terminator =
					function.blocks[block_id.value].terminator;
				if (terminator.kind != VerificationTerminatorKind::Jump
				    && terminator.kind != VerificationTerminatorKind::Branch
				    && terminator.kind != VerificationTerminatorKind::Return)
					return;
				if (terminator.kind == VerificationTerminatorKind::Return)
				{
					if (!InRange(terminator.value, function.values.size())
					    || terminator.edge_count != 0)
						return;
					continue;
				}
				if ((terminator.kind == VerificationTerminatorKind::Jump
				     && terminator.edge_count != 1)
				    || (terminator.kind == VerificationTerminatorKind::Branch
				        && (terminator.edge_count != 2
				            || !InRange(terminator.value, function.values.size()))))
					return;
				std::size_t normal_edges = 0;
				std::size_t true_edges   = 0;
				std::size_t false_edges  = 0;
				for (std::uint32_t edge_index = terminator.first_edge;
				     edge_index < terminator.first_edge + terminator.edge_count;
				     ++edge_index)
				{
					if (edge_index >= function.edges.size())
						return;
					const VerificationEdge& edge = function.edges[edge_index];
					if (!InRange(edge.to, function.blocks.size())
					    || edge.from != block_id
					    || (edge.kind != VerificationEdgeKind::Normal
					        && edge.kind != VerificationEdgeKind::True
					        && edge.kind != VerificationEdgeKind::False))
						return;
					if (edge.kind == VerificationEdgeKind::Normal)
						++normal_edges;
					else if (edge.kind == VerificationEdgeKind::True)
						++true_edges;
					else
						++false_edges;
					if (!structurally_reachable[edge.to.value])
					{
						structurally_reachable[edge.to.value] = true;
						pending_blocks[pending_end++] = edge.to;
					}
				}
				if ((terminator.kind == VerificationTerminatorKind::Jump
				     && (normal_edges != 1 || true_edges != 0 || false_edges != 0))
				    || (terminator.kind == VerificationTerminatorKind::Branch
				        && (normal_edges != 0 || true_edges != 1 || false_edges != 1)))
					return;
			}

			// Block identifiers reflect construction order, not dominance order;
			// short-circuit lowering deliberately creates forward semantic edges that
			// can point to a numerically earlier merge block. Kahn ordering detects
			// real cycles without mistaking those edges for loops.
			std::array<std::uint16_t, MaxBlocks> indegree{};
			for (const VerificationEdge& edge: function.edges)
				if (InRange(edge.from, function.blocks.size())
				    && InRange(edge.to, function.blocks.size())
				    && structurally_reachable[edge.from.value]
				    && structurally_reachable[edge.to.value])
					++indegree[edge.to.value];
			std::array<BlockId, MaxBlocks> topological_order{};
			std::size_t topological_count = 0;
			pending_begin = 0;
			pending_end   = 0;
			for (std::size_t block = 0; block < function.blocks.size(); ++block)
				if (structurally_reachable[block] && indegree[block] == 0)
					pending_blocks[pending_end++] = BlockId::FromIndex(
						static_cast<std::uint32_t>(block)
					);
			while (pending_begin < pending_end)
			{
				const BlockId block = pending_blocks[pending_begin++];
				topological_order[topological_count++] = block;
				const VerificationTerminator& terminator = function.blocks[block.value].terminator;
				for (std::uint32_t edge_index = terminator.first_edge;
				     edge_index < terminator.first_edge + terminator.edge_count;
				     ++edge_index)
				{
					const BlockId target = function.edges[edge_index].to;
					if (--indegree[target.value] == 0)
						pending_blocks[pending_end++] = target;
				}
			}
			if (topological_count != reachable_count)
				return;

			++m_result.statistics.guarded_summaries_computed;
			std::array<TermId, MaxBlocks> block_guards{};
			std::array<TermId, MaxEdges>  edge_guards{};
			block_guards.fill(InvalidTerm);
			edge_guards.fill(InvalidTerm);
			const TermId true_term = BooleanConstant(true);
			if (true_term == InvalidTerm)
				return;
			block_guards[function.entry.value] = true_term;
			std::array<std::optional<Facts>, MaxBlocks> exit_facts;
			SmallVector<GuardedResultCase, MaxCases> cases;
			BoundedTermRewrite path_terms;
			bool failed = false;

			auto resolved = [&](TermId term, const Facts& facts)
			{
				BoundedTermRewrite rewrite;
				const TermId result = ResolveValueSources(term, facts, rewrite);
				if (rewrite.exhausted)
					failed = true;
				return result;
			};
			auto add_case = [&](TermId guard, TermId result)
			{
				const Term* guard_term = m_terms.Get(guard);
				const Term* result_term = m_terms.Get(result);
				if (!guard_term || !result_term || guard_term->type != m_bool_type
				    || result_term->type != function.return_type)
				{
					failed = true;
					return;
				}
				if (guard_term->operation == TermOperation::Constant && guard_term->value == 0)
					return;
				for (GuardedResultCase& candidate: cases)
					if (candidate.result == result)
					{
						candidate.guard = MakeLogicalBinary(
							TermOperation::LogicalOr,
							candidate.guard,
							guard,
							path_terms
						);
						failed = failed || candidate.guard == InvalidTerm;
						return;
					}
				if (cases.size() >= MaxCases)
				{
					failed = true;
					return;
				}
				cases.push_back(GuardedResultCase{guard, result});
			};
			auto propagate = [&](std::uint32_t edge_index, TermId guard)
			{
				if (guard == InvalidTerm || edge_index >= function.edges.size())
				{
					failed = true;
					return;
				}
				edge_guards[edge_index] = guard;
				const BlockId target = function.edges[edge_index].to;
				TermId& target_guard = block_guards[target.value];
				if (target_guard == InvalidTerm)
					target_guard = guard;
				else
					target_guard = MakeLogicalBinary(
						TermOperation::LogicalOr,
						target_guard,
						guard,
						path_terms
					);
				failed = failed || target_guard == InvalidTerm;
			};

			const bool saved_building_summary = m_building_summary;
			m_building_summary                = true;
			for (std::size_t order_index = 0;
			     order_index < topological_count && !failed;
			     ++order_index)
			{
				const std::size_t block_index = topological_order[order_index].value;
				if (!structurally_reachable[block_index]
				    || block_guards[block_index] == InvalidTerm)
					continue;
				Facts facts = block_index < inputs.size() && inputs[block_index].facts
				                ? *inputs[block_index].facts
				                : InitialFacts(function);
				const VerificationBlock& block = function.blocks[block_index];
				for (InstructionId instruction_id = block.first_instruction;
				     instruction_id;
				     instruction_id = function.instructions[instruction_id.value].next)
					ProcessInstruction(
						function,
						function.instructions[instruction_id.value],
						facts,
						false
					);
				exit_facts[block_index] = facts;

				const VerificationTerminator& terminator = block.terminator;
				if (terminator.kind == VerificationTerminatorKind::Return)
				{
					const VerificationValue& return_value = function.values[terminator.value.value];
					const VerificationInstruction& definition =
						function.instructions[return_value.definition.value];
					if (definition.operation == VerificationOperation::Phi)
					{
						for (std::uint32_t input_index = definition.first_phi_input;
						     input_index < definition.first_phi_input + definition.phi_input_count;
						     ++input_index)
						{
							if (input_index >= function.phi_inputs.size())
							{
								failed = true;
								break;
							}
							const VerificationPhiInput& input = function.phi_inputs[input_index];
							TermId input_guard = InvalidTerm;
							for (std::size_t edge_index = 0;
							     edge_index < function.edges.size();
							     ++edge_index)
								if (function.edges[edge_index].from == input.predecessor
								    && function.edges[edge_index].to.value == block_index
								    && edge_guards[edge_index] != InvalidTerm)
									input_guard = input_guard == InvalidTerm
									                ? edge_guards[edge_index]
									                : MakeLogicalBinary(
										                  TermOperation::LogicalOr,
										                  input_guard,
										                  edge_guards[edge_index],
										                  path_terms
									                  );
							if (input_guard == InvalidTerm
							    || !InRange(input.predecessor, function.blocks.size())
							    || !exit_facts[input.predecessor.value])
							{
								failed = true;
								break;
							}
							add_case(
								input_guard,
								resolved(
									m_terms.ForValue(function.id, input.value),
									*exit_facts[input.predecessor.value]
								)
							);
						}
					}
					else
						add_case(
							block_guards[block_index],
							resolved(m_terms.ForValue(function.id, terminator.value), facts)
						);
					continue;
				}

				TermId condition = InvalidTerm;
				if (terminator.kind == VerificationTerminatorKind::Branch)
					condition = resolved(m_terms.ForValue(function.id, terminator.value), facts);
				for (std::uint32_t edge_index = terminator.first_edge;
				     edge_index < terminator.first_edge + terminator.edge_count;
				     ++edge_index)
				{
					const VerificationEdge& edge = function.edges[edge_index];
					TermId guard = block_guards[block_index];
					if (edge.kind == VerificationEdgeKind::True)
						guard = MakeLogicalBinary(
							TermOperation::LogicalAnd,
							guard,
							condition,
							path_terms
						);
					else if (edge.kind == VerificationEdgeKind::False)
					{
						const TermId negated = MakeLogicalNot(condition, path_terms);
						guard = MakeLogicalBinary(
							TermOperation::LogicalAnd,
							guard,
							negated,
							path_terms
						);
					}
					propagate(edge_index, guard);
				}
			}

			m_building_summary = saved_building_summary;
			for (const GuardedResultCase& item: cases)
				if (!IsInstantiableResult(item.guard, function.id, stable_parameters)
				    || !IsInstantiableResult(item.result, function.id, stable_parameters))
					failed = true;

			std::array<TermId, MaxTerms> seen{};
			std::array<TermId, MaxTerms> pending{};
			std::size_t seen_count = 0;
			std::size_t pending_count = 0;
			auto enqueue = [&](TermId term)
			{
				if (term == InvalidTerm
				    || std::find(seen.begin(), seen.begin() + seen_count, term)
				           != seen.begin() + seen_count)
					return;
				if (seen_count >= MaxTerms || pending_count >= MaxTerms)
				{
					failed = true;
					return;
				}
				seen[seen_count++]       = term;
				pending[pending_count++] = term;
			};
			for (const GuardedResultCase& item: cases)
			{
				enqueue(item.guard);
				enqueue(item.result);
			}
			while (pending_count != 0 && !failed)
			{
				const Term* term = m_terms.Get(pending[--pending_count]);
				if (!term)
				{
					failed = true;
					break;
				}
				enqueue(term->left);
				enqueue(term->right);
			}

			if (failed || path_terms.exhausted || cases.empty())
			{
				++m_result.statistics.guarded_summary_budget_fallbacks;
				return;
			}
			summary.guarded_results = std::move(cases);
			summary.guarded_complete = true;
			m_result.statistics.guarded_summary_cases += summary.guarded_results.size();
		}

		FunctionSummary IRProver::ComputeFunctionSummary(
			const VerificationFunction& function,
			const std::vector<BlockInput>& inputs
		)
		{
			++m_result.statistics.function_summaries_computed;
			FunctionSummary summary;
			if (function.is_lemma)
				return summary;
			SmallVector<PlaceId, 8> stable_parameters;
			for (const VerificationSymbol& symbol: function.symbols)
			{
				if (symbol.kind != VerificationSymbolKind::Parameter || symbol.out)
					continue;
				const bool written = std::any_of(
					function.instructions.begin(),
					function.instructions.end(),
					[&](const VerificationInstruction& instruction)
					{
						return instruction.operation == VerificationOperation::Store
						    && instruction.place == symbol.place
						    && !OriginIs(instruction.origin, OriginKind::Synthesized);
					}
				);
				if (!written)
					stable_parameters.push_back(symbol.place);
			}

			bool summary_eligible = !function.is_extern && !function.is_global_initializer;
			for (const VerificationEdge& edge: function.edges)
				if (edge.kind == VerificationEdgeKind::Goto || edge.to.value <= edge.from.value)
				{
					summary_eligible = false;
					break;
				}

			bool first_return = true;
			if (summary_eligible)
			{
				for (std::size_t block_index = 0; block_index < inputs.size(); ++block_index)
				{
					if (!inputs[block_index].facts)
						continue;
					Facts facts = *inputs[block_index].facts;
					const VerificationBlock& block = function.blocks[block_index];
					for (InstructionId instruction_id = block.first_instruction;
					     instruction_id;
					     instruction_id = function.instructions[instruction_id.value].next)
					{
						const VerificationInstruction& instruction =
							function.instructions[instruction_id.value];
						ProcessInstruction(function, instruction, facts, false);
					}

					if (block.terminator.kind != VerificationTerminatorKind::Return
					    || !block.terminator.value)
						continue;
					const TermId result_term =
						m_terms.ForValue(function.id, block.terminator.value);
					if (first_return)
					{
						summary.upper_bound_parameters = stable_parameters;
						summary.expression_result      = block.terminator.value;
						first_return                    = false;
					}
					else
					{
						summary.expression_result = ValueId::Invalid();
					}
					for (auto candidate = summary.upper_bound_parameters.begin();
					     candidate != summary.upper_bound_parameters.end();)
					{
						const TermId parameter = m_terms.Place(function.id, *candidate);
						if (!ProvesTermLessEqual(result_term, parameter, facts))
							candidate = summary.upper_bound_parameters.erase(candidate);
						else
							++candidate;
					}
				}
			}
			if (summary.expression_result)
			{
				const TermId expression = m_terms.ForValue(function.id, summary.expression_result);
				if (!IsInstantiableResult(expression, function.id, stable_parameters))
					summary.expression_result = ValueId::Invalid();
			}
			ComputeGuardedResultSummary(function, inputs, stable_parameters, summary);
			summary.has_result = (summary_eligible && !first_return)
			                  || summary.guarded_complete;
			summary.supported  = summary_eligible;
			return summary;
		}

		const FunctionSummary& IRProver::GetFunctionSummary(
			const VerificationFunction& function
		)
		{
			if (!InRange(function.id, m_function_summaries.size()))
			{
				static const FunctionSummary unsupported = []
				{
					FunctionSummary result;
					result.supported = false;
					return result;
				}();
				return unsupported;
			}
			std::uint8_t& state = m_function_summary_states[function.id.value];
			if (state == 2)
				return m_function_summaries[function.id.value];
			if (state == 1)
			{
				m_function_summaries[function.id.value].supported = false;
				return m_function_summaries[function.id.value];
			}
			state = 1;
			std::vector<BlockInput> inputs = ComputeBlockInputs(function);
			if (m_result.cancelled)
			{
				state = 0;
				static const FunctionSummary unsupported = []
				{
					FunctionSummary result;
					result.supported = false;
					return result;
				}();
				return unsupported;
			}
			m_function_summaries[function.id.value] =
				ComputeFunctionSummary(function, inputs);
			state = 2;
			return m_function_summaries[function.id.value];
		}

		Substitution IRProver::BuildCallSubstitution(
			const VerificationFunction&    caller,
			const VerificationInstruction& call,
			const VerificationFunction&    callee
		)
		{
			Substitution result;
			std::uint32_t parameter_index = 0;
			for (const VerificationSymbol& parameter: callee.symbols)
			{
				if (parameter.kind != VerificationSymbolKind::Parameter)
					continue;
				if (parameter_index >= call.operand_count)
					break;
				const ValueId argument = caller.operands[call.first_operand + parameter_index++];
				result.Add(
					PlaceKey{callee.id, parameter.place},
					m_terms.ForValue(caller.id, argument)
				);
			}
			return result;
		}

		void IRProver::CheckCallContracts(
			const VerificationFunction&    caller,
			const VerificationInstruction& call,
			const VerificationFunction&    callee,
			const Facts&                   caller_facts
		)
		{
			std::size_t contract_count = 0;
			InstructionId last_contract = InstructionId::Invalid();
			for (std::size_t index = 0; index < callee.instructions.size(); ++index)
				if (callee.instructions[index].operation == VerificationOperation::Assume)
				{
					++contract_count;
					last_contract = InstructionId::FromIndex(static_cast<std::uint32_t>(index));
				}
			if (contract_count == 0 || !InRange(callee.entry, callee.blocks.size()))
				return;
			++m_result.statistics.call_contracts_checked;
			Substitution caller_sub = BuildCallSubstitution(caller, call, callee);
			{
				auto find_child_place = [](const VerificationFunction& fn,
				                           PlaceId                     parent,
				                           std::uint32_t               field_index) -> PlaceId
				{
					for (std::size_t idx = 0; idx < fn.places.size(); ++idx)
						if (fn.places[idx].parent == parent
						    && fn.places[idx].field_index == field_index)
							return PlaceId::FromIndex(static_cast<std::uint32_t>(idx));
					return PlaceId::Invalid();
				};
				std::uint32_t p_idx = 0;
				for (const VerificationSymbol& sym: callee.symbols)
				{
					if (sym.kind != VerificationSymbolKind::Parameter)
						continue;
					if (p_idx >= call.operand_count)
						break;
					const ValueId arg_val = caller.operands[call.first_operand + p_idx++];
					const VerificationType* ptype = Type(sym.type);
					if (!ptype || ptype->kind != VerificationTypeKind::Struct)
						continue;
					const VerificationInstruction* def =
						InRange(arg_val, caller.values.size())
						    && InRange(
								caller.values[arg_val.value].definition,
								caller.instructions.size()
							)
						    ? &caller.instructions
								  [caller.values[arg_val.value].definition.value]
						    : nullptr;
					auto bind_sub_fields = [&](const auto&                    self,
					                           PlaceId                        formal_parent,
					                           const VerificationInstruction* actual_def,
					                           PlaceId                        actual_parent) -> void
					{
						if (!actual_parent && actual_def
						    && actual_def->operation == VerificationOperation::Load)
							actual_parent = actual_def->place;
						for (std::size_t pi = 0; pi < callee.places.size(); ++pi)
						{
							if (callee.places[pi].parent != formal_parent)
								continue;
							const PlaceId formal_child =
								PlaceId::FromIndex(static_cast<std::uint32_t>(pi));
							const std::uint32_t field_idx = callee.places[pi].field_index;
							const VerificationType* ftype = Type(callee.places[pi].type);
							if (actual_def
							    && actual_def->operation == VerificationOperation::ConstructAggregate
							    && field_idx < actual_def->operand_count)
							{
								const ValueId child_val =
									caller.operands[actual_def->first_operand + field_idx];
								caller_sub.Add(
									PlaceKey{callee.id, formal_child},
									m_terms.ForValue(caller.id, child_val)
								);
								if (ftype && ftype->kind == VerificationTypeKind::Struct)
								{
									const VerificationInstruction* child_def =
										InRange(child_val, caller.values.size())
										    && InRange(
												caller.values[child_val.value].definition,
												caller.instructions.size()
											)
										    ? &caller.instructions
												  [caller.values[child_val.value].definition.value]
										    : nullptr;
									self(self, formal_child, child_def, PlaceId::Invalid());
								}
							}
							else if (actual_parent)
							{
								if (PlaceId actual_child =
								        find_child_place(caller, actual_parent, field_idx))
								{
									caller_sub.Add(
										PlaceKey{callee.id, formal_child},
										m_terms.Place(caller.id, actual_child)
									);
									if (ftype && ftype->kind == VerificationTypeKind::Struct)
										self(self, formal_child, nullptr, actual_child);
								}
							}
						}
					};
					bind_sub_fields(bind_sub_fields, sym.place, def, PlaceId::Invalid());
				}
			}
			Facts facts = BindCallFacts(caller, call, callee, caller_facts);
			const VerificationBlock& entry = callee.blocks[callee.entry.value];
			std::size_t entry_contracts = 0;
			for (InstructionId instruction_id = entry.first_instruction; instruction_id;
			     instruction_id = callee.instructions[instruction_id.value].next)
				if (callee.instructions[instruction_id.value].operation
				    == VerificationOperation::Assume)
					++entry_contracts;

			auto check_block = [&](const VerificationBlock& block, Facts block_facts)
			{
				std::size_t remaining = 0;
				for (InstructionId instruction_id = block.first_instruction; instruction_id;
				     instruction_id = callee.instructions[instruction_id.value].next)
					if (callee.instructions[instruction_id.value].operation
					    == VerificationOperation::Assume)
						++remaining;
				if (remaining == 0)
					return std::size_t{0};
				const std::size_t found = remaining;
				for (InstructionId instruction_id = block.first_instruction; instruction_id;
				     instruction_id = callee.instructions[instruction_id.value].next)
				{
					const VerificationInstruction& instruction =
						callee.instructions[instruction_id.value];
					if (instruction.operation == VerificationOperation::Assume
					    && instruction.operand_count == 1)
					{
						const ValueId cond_val = callee.operands[instruction.first_operand];
						const TermId  caller_cond =
							m_terms.ForValue(callee.id, cond_val, caller_sub);
						const TermId condition = OperandTerm(callee, instruction, 0);
						bool               proved =
							(caller_cond != InvalidTerm
							 && ProveCondition(caller_cond, caller_facts))
							|| ProveCondition(condition, block_facts);
						SmtFallbackOutcome smt_out;
						if ((!proved || m_options.strict_kernel) && caller_cond != InvalidTerm)
							smt_out = TrySmtConditionFallback(
								VerificationObligationKind::RequiresClause,
								caller_cond,
								caller_facts
							);
						proved = proved || smt_out.proved;
						ProofWitness pw;
						if (AttachSmtProof(pw, smt_out))
						{
						}
						else
						{
							// If the callee's requires clause evaluated to exact constant `true`
							// strictly from constant call arguments or float predicates (e.g.
							// pure `encoded_len(27) <= 36`, `day <= days_in_gregorian_month(2024, 2)`,
							// `finite(0.5) && ...`, `choose_bounded(34, 17, cap) <= u32.max`), emit
							// a genuine verified RUP witness (never `DomainStep` or `ConstantEval`),
							// which ProofKernel independently re-evaluates from VerificationIR!
							auto clause_is_const_or_float = [&](TermId root, const Facts& f) -> bool
							{
								if (root == InvalidTerm)
									return false;
								if (ContainsFloatPredicate(root))
									return true;
								SmallVector<TermId, 32> stack;
								SmallVector<TermId, 32> visited;
								stack.push_back(root);
								while (!stack.empty() && visited.size() < 64)
								{
									const TermId cur = CanonicalAlias(stack.back(), f);
									stack.pop_back();
									if (std::find(visited.begin(), visited.end(), cur)
									    != visited.end())
										continue;
									visited.push_back(cur);
									const Term* tn = m_terms.Get(cur);
									if (!tn)
										return false;
									if (tn->operation == TermOperation::Place
									    || tn->operation == TermOperation::Length
									    || tn->operation == TermOperation::Opaque)
									{
										const Interval iv = EvaluateTerm(cur, f);
										if (!iv.known || iv.lower != iv.upper)
											return false;
										continue;
									}
									if (tn->operation == TermOperation::Element)
										return false;
									if (tn->operation == TermOperation::SpecCall)
									{
										SmallVector<TermId, 8> sargs;
										if (!m_terms.UnpackSpecCall(cur, sargs))
											return false;
										for (TermId sa: sargs)
											stack.push_back(sa);
										continue;
									}
									if (tn->left != InvalidTerm)
										stack.push_back(tn->left);
									if (tn->right != InvalidTerm)
										stack.push_back(tn->right);
								}
								return !visited.empty();
							};
							const Interval blk_eval =
								proved ? EvaluateTerm(condition, block_facts) : Interval::Unknown();
							const Interval cal_eval =
								(proved && caller_cond != InvalidTerm)
									? EvaluateTerm(caller_cond, caller_facts)
									: Interval::Unknown();
							if (proved
							    && ((cal_eval.known && cal_eval.lower == 1 && cal_eval.upper == 1
							         && clause_is_const_or_float(caller_cond, caller_facts))
							        || (blk_eval.known && blk_eval.lower == 1 && blk_eval.upper == 1
							            && clause_is_const_or_float(condition, block_facts))))
							{
								SmtFallbackOutcome const_smt = RunSmtFallback(
									VerificationObligationKind::RequiresClause,
									caller_facts,
									[&](SmtQuery& q,
									    const std::function<SmtExprId(TermId)>&,
									    const std::function<SmtExprId(TermId)>&) -> SmtExprId
									{ return q.BoolConst(true); });
								if (!AttachSmtProof(pw, const_smt))
									pw.rule_name = "abstract_domain_requires_clause";
							}
							else
								pw.rule_name = "abstract_domain_requires_clause";
						}
						Obligation(
							VerificationObligationKind::RequiresClause,
							call.origin,
							proved,
							"cannot establish contract for call to `"
								+ std::string(m_module.String(callee.name)) + "`",
							"required expression begins at line "
								+ std::to_string(Span(instruction.origin).begin.line),
							std::move(smt_out.counterexample),
							std::move(pw)
						);
						--remaining;
					}
					ProcessInstruction(callee, instruction, block_facts, false);
					if (remaining == 0)
						break;
				}
				return found;
			};

			// Most contracts lower to a straight-line entry prefix. Keep that path
			// allocation-free. Short-circuit contract expressions introduce CFG
			// blocks, so evaluate those obligations from their actual reaching facts.
			if (entry_contracts == contract_count)
			{
				(void)check_block(entry, std::move(facts));
				return;
			}

			const std::vector<BlockInput> inputs =
				ComputeBlockInputs(callee, std::move(facts), last_contract);
			std::size_t checked = 0;
			for (std::size_t block = 0; block < inputs.size(); ++block)
			{
				if (!inputs[block].facts)
					continue;
				checked += check_block(callee.blocks[block], *inputs[block].facts);
			}
			if (checked != contract_count)
				m_result.supported = false;
		}

		void IRProver::ApplyCallEnsures(
			const VerificationFunction&    caller,
			const VerificationInstruction& call,
			const VerificationFunction&    callee,
			const SmallVector<TermId, 16>& old_arg_terms,
			Facts&                         caller_facts
		)
		{
			if (!callee.has_explicit_ensures || !InRange(callee.ensures_block, callee.blocks.size()))
				return;
			Substitution sub;
			sub.return_result =
				call.result ? m_terms.ForValue(caller.id, call.result) : InvalidTerm;

			SmallVector<std::pair<PlaceId, std::uint32_t>, 16> param_places;
			std::uint32_t                                      param_index = 0;
			auto find_child_place = [](const VerificationFunction& fn,
			                           PlaceId                     parent,
			                           std::uint32_t               field_index) -> PlaceId
			{
				for (std::size_t idx = 0; idx < fn.places.size(); ++idx)
					if (fn.places[idx].parent == parent
					    && fn.places[idx].field_index == field_index)
						return PlaceId::FromIndex(static_cast<std::uint32_t>(idx));
				return PlaceId::Invalid();
			};
			for (const VerificationSymbol& symbol: callee.symbols)
			{
				if (symbol.kind != VerificationSymbolKind::Parameter)
					continue;
				if (param_index >= call.operand_count)
					break;
				const std::uint32_t idx = param_index++;
				param_places.emplace_back(symbol.place, idx);
				const ValueId arg_val  = caller.operands[call.first_operand + idx];
				const TermId  arg_term = m_terms.ForValue(caller.id, arg_val);
				const TermId  bound_arg =
					(!symbol.out && idx < old_arg_terms.size()
					 && old_arg_terms[idx] != InvalidTerm)
						? old_arg_terms[idx]
						: arg_term;
				sub.Add(PlaceKey{callee.id, symbol.place}, bound_arg);
				// Also bind struct field sub-places if callee accesses param.field in ensures,
				// unless a by-value struct argument was snapshotted because it aliased an `out`.
				const VerificationType* ptype = Type(symbol.type);
				if (ptype && ptype->kind == VerificationTypeKind::Struct
				    && (symbol.out || bound_arg == arg_term))
				{
					const VerificationInstruction* def =
						InRange(arg_val, caller.values.size())
						    && InRange(
								caller.values[arg_val.value].definition,
								caller.instructions.size()
							)
						    ? &caller.instructions
								  [caller.values[arg_val.value].definition.value]
						    : nullptr;
					auto bind_sub_fields = [&](const auto&                    self,
					                           PlaceId                        formal_parent,
					                           const VerificationInstruction* actual_def,
					                           PlaceId                        actual_parent) -> void
					{
						if (!actual_parent && actual_def
						    && actual_def->operation == VerificationOperation::Load)
							actual_parent = actual_def->place;
						for (std::size_t pi = 0; pi < callee.places.size(); ++pi)
						{
							if (callee.places[pi].parent != formal_parent)
								continue;
							const PlaceId formal_child =
								PlaceId::FromIndex(static_cast<std::uint32_t>(pi));
							const std::uint32_t field_idx = callee.places[pi].field_index;
							const VerificationType* ftype = Type(callee.places[pi].type);
							if (actual_def
							    && actual_def->operation == VerificationOperation::ConstructAggregate
							    && field_idx < actual_def->operand_count)
							{
								const ValueId child_val =
									caller.operands[actual_def->first_operand + field_idx];
								sub.Add(
									PlaceKey{callee.id, formal_child},
									m_terms.ForValue(caller.id, child_val)
								);
								if (ftype && ftype->kind == VerificationTypeKind::Struct)
								{
									const VerificationInstruction* child_def =
										InRange(child_val, caller.values.size())
										    && InRange(
												caller.values[child_val.value].definition,
												caller.instructions.size()
											)
										    ? &caller.instructions
												  [caller.values[child_val.value].definition.value]
										    : nullptr;
									self(self, formal_child, child_def, PlaceId::Invalid());
								}
							}
							else if (actual_parent)
							{
								if (PlaceId actual_child =
								        find_child_place(caller, actual_parent, field_idx))
								{
									sub.Add(
										PlaceKey{callee.id, formal_child},
										m_terms.Place(caller.id, actual_child)
									);
									if (ftype && ftype->kind == VerificationTypeKind::Struct)
										self(self, formal_child, nullptr, actual_child);
								}
							}
						}
					};
					bind_sub_fields(bind_sub_fields, symbol.place, def, PlaceId::Invalid());
				}
			}
			for (const VerificationSymbol& symbol: callee.symbols)
			{
				if (symbol.kind != VerificationSymbolKind::EntrySnapshot || !symbol.snapshot_of)
					continue;
				for (const auto& [p_place, pi]: param_places)
					if (p_place == symbol.snapshot_of && pi < old_arg_terms.size())
					{
						sub.Add(PlaceKey{callee.id, symbol.place}, old_arg_terms[pi]);
						break;
					}
			}

			SmallVector<BlockId, 16> pending;
			SmallVector<BlockId, 16> visited;
			pending.push_back(callee.ensures_block);
			while (!pending.empty() && visited.size() < 64)
			{
				const BlockId block_id = pending.back();
				pending.pop_back();
				if (!InRange(block_id, callee.blocks.size())
				    || std::find(visited.begin(), visited.end(), block_id) != visited.end())
					continue;
				visited.push_back(block_id);
				const VerificationBlock& block = callee.blocks[block_id.value];
				for (InstructionId iid = block.first_instruction; iid;
				     iid = callee.instructions[iid.value].next)
				{
					const VerificationInstruction& ins = callee.instructions[iid.value];
					if (ins.operation == VerificationOperation::EnsuresClause
					    && ins.operand_count == 1)
					{
						const ValueId cond_val = callee.operands[ins.first_operand];
						const TermId  cond_term = m_terms.ForValue(callee.id, cond_val, sub);
						if (cond_term != InvalidTerm)
							RefineTrue(cond_term, caller_facts);
					}
				}
				const VerificationTerminator& term = block.terminator;
				for (std::uint32_t ei = term.first_edge; ei < term.first_edge + term.edge_count;
				     ++ei)
					if (ei < callee.edges.size())
						pending.push_back(callee.edges[ei].to);
			}
		}

		void IRProver::ProcessCall(
			const VerificationFunction&    function,
			const VerificationInstruction& instruction,
			Facts&                         facts,
			bool                           emit
		)
		{
			++m_result.statistics.call_transfers;
			if (!instruction.callee)
			{
				for (std::uint32_t effect_index = instruction.first_effect;
				     effect_index < instruction.first_effect + instruction.effect_count;
				     ++effect_index)
					if (function.effects[effect_index].kind
					        == VerificationEffectKind::UnknownWrite
					    && !instruction.in_unsafe)
						m_result.supported = false;
				return;
			}
			const VerificationFunction& callee = m_module.functions[instruction.callee.value];
			const TermId call_term = instruction.result
			                       ? m_terms.ForValue(function.id, instruction.result)
			                       : InvalidTerm;
			// Capture pre-call argument snapshots for BOTH `out` parameters AND any
			// by-value argument whose term depends on ANY place written by the call
			// (e.g. `f(out x, x)` or `f(out y, out x)` with `y == x`).
			SmallVector<TermId, 16> old_arg_terms;
			if (callee.has_explicit_ensures)
			{
				SmallVector<PlaceId, 16> written_places;
				for (std::uint32_t ei = instruction.first_effect;
				     ei < instruction.first_effect + instruction.effect_count;
				     ++ei)
					if (function.effects[ei].kind == VerificationEffectKind::WritePlace
					    && function.effects[ei].place)
						written_places.push_back(function.effects[ei].place);
				{
					std::uint32_t pi = 0;
					for (const VerificationSymbol& parameter: callee.symbols)
					{
						if (parameter.kind != VerificationSymbolKind::Parameter)
							continue;
						if (pi >= instruction.operand_count)
							break;
						if (parameter.out)
						{
							const TermId raw_a = m_terms.ForValue(
								function.id,
								function.operands[instruction.first_operand + pi]
							);
							if (const Term* rn = m_terms.Get(raw_a);
							    rn && rn->operation == TermOperation::Place && rn->place)
								written_places.push_back(rn->place);
						}
						++pi;
					}
				}
				auto depends_on_any_written = [&](TermId t) -> bool
				{
					for (PlaceId wp: written_places)
						if (m_terms.DependsOn(t, m_terms.BeginDependencyQuery(function.id, wp)))
							return true;
					return false;
				};

				std::uint32_t param_index = 0;
				for (const VerificationSymbol& parameter: callee.symbols)
				{
					if (parameter.kind != VerificationSymbolKind::Parameter)
						continue;
					if (param_index >= instruction.operand_count)
						break;
					const ValueId arg_val =
						function.operands[instruction.first_operand + param_index];
					const TermId raw_arg  = m_terms.ForValue(function.id, arg_val);
					const TermId arg_term = CanonicalAlias(raw_arg, facts);
					TermId       old_term = arg_term;
					const bool   needs_snapshot =
						parameter.out || depends_on_any_written(raw_arg)
						|| depends_on_any_written(arg_term);
					if (needs_snapshot)
					{
						const Interval          iv       = EvaluateTerm(arg_term, facts);
						const VerificationType* arg_type = Type(arg_term);
						TermId                  reusable = InvalidTerm;
						if (arg_term != raw_arg && !depends_on_any_written(arg_term))
							reusable = arg_term;
						else
						{
							for (TermId alias: facts.aliases.Keys())
								if (const TermId* root = facts.aliases.Get(alias);
								    root && *root == raw_arg && alias != raw_arg
								    && !depends_on_any_written(alias))
								{
									reusable = alias;
									break;
								}
							if (reusable == InvalidTerm)
								if (const TermId* src = facts.value_sources.Get(arg_term);
								    src && *src != arg_term && !depends_on_any_written(*src))
									reusable = *src;
							if (reusable == InvalidTerm)
							{
								const auto first_eq = std::lower_bound(
									facts.less_equal.begin(),
									facts.less_equal.end(),
									std::pair<TermId, TermId>{arg_term, InvalidTerm}
								);
								for (auto it = first_eq;
								     it != facts.less_equal.end() && it->first == arg_term;
								     ++it)
								{
									const TermId candidate = it->second;
									if (candidate == arg_term
									    || !std::binary_search(
											   facts.less_equal.begin(),
											   facts.less_equal.end(),
											   std::pair<TermId, TermId>{candidate, arg_term}
										   ))
										continue;
									if (!depends_on_any_written(candidate))
									{
										reusable = candidate;
										break;
									}
								}
							}
						}
						if (iv.known && iv.lower == iv.upper && arg_type
						    && arg_type->kind == VerificationTypeKind::Integer
						    && arg_type->bit_width <= 64)
						{
							const bool          neg = iv.lower < 0;
							const std::uint64_t mag =
								neg ? static_cast<std::uint64_t>(-iv.lower)
								    : static_cast<std::uint64_t>(iv.lower);
							old_term = m_terms.Intern(Term{
								TermOperation::Constant,
								InvalidTerm,
								InvalidTerm,
								parameter.type,
								function.id,
								PlaceId::Invalid(),
								mag,
								false,
								neg,
							});
						}
						else if (reusable != InvalidTerm)
						{
							old_term = reusable;
						}
						else
						{
							const Term* arg_node = m_terms.Get(arg_term);
							old_term             = m_terms.Intern(Term{
                                TermOperation::Opaque,
                                InvalidTerm,
                                InvalidTerm,
                                arg_node ? arg_node->type : parameter.type,
                                function.id,
                                PlaceId::Invalid(),
                                0x80000000u | (instruction.first_operand + param_index),
                                false,
                                false,
                            });
							if (iv.known)
								facts.intervals.Set(old_term, iv);
							if (IsKnownNonzero(arg_term, facts))
								InsertSortedUnique(facts.nonzero, old_term);
							const Congruence cg = EvaluateCongruence(arg_term, facts);
							if (cg.known)
								facts.congruences.Set(old_term, cg);
							const Interval len_iv = EvaluateLength(arg_term, facts);
							if (len_iv.known)
								facts.length_intervals.Set(old_term, len_iv);
							SmallVector<std::pair<TermId, TermId>, 8> copy_le;
							for (const auto& rel: facts.less_equal)
							{
								if (rel.first == arg_term && rel.second != arg_term
								    && !depends_on_any_written(rel.second))
									copy_le.emplace_back(old_term, rel.second);
								else if (rel.second == arg_term && rel.first != arg_term
								         && !depends_on_any_written(rel.first))
									copy_le.emplace_back(rel.first, old_term);
							}
							for (const auto& rel: copy_le)
								InsertSortedUnique(facts.less_equal, rel);
							SmallVector<std::pair<TermId, TermId>, 8> copy_lt;
							for (const auto& rel: facts.less_than)
							{
								if (rel.first == arg_term && rel.second != arg_term
								    && !depends_on_any_written(rel.second))
									copy_lt.emplace_back(old_term, rel.second);
								else if (rel.second == arg_term && rel.first != arg_term
								         && !depends_on_any_written(rel.first))
									copy_lt.emplace_back(rel.first, old_term);
							}
							for (const auto& rel: copy_lt)
								InsertSortedUnique(facts.less_than, rel);
						}
					}
					old_arg_terms.push_back(old_term);
					++param_index;
				}
			}
			if (emit)
				CheckCallContracts(function, instruction, callee, facts);
			if (!callee.has_explicit_ensures)
			{
				const FunctionSummary& summary = GetFunctionSummary(callee);
				const Substitution     substitution =
					summary.expression_result || summary.guarded_complete
						? BuildCallSubstitution(function, instruction, callee)
						: Substitution{};
				TermId instantiated_result = InvalidTerm;
				if (summary.expression_result)
					instantiated_result = m_terms.ForValue(
						callee.id,
						summary.expression_result,
						substitution
					);

				if (instantiated_result == InvalidTerm && summary.guarded_complete)
				{
					SmallVector<GuardedResultCase, 8> possible;
					BoundedTermRewrite                substitution_rewrite;
					for (const GuardedResultCase& guarded: summary.guarded_results)
					{
						const TermId guard = SubstituteSummaryTerm(
							guarded.guard,
							callee.id,
							substitution,
							substitution_rewrite
						);
						const TermId result = SubstituteSummaryTerm(
							guarded.result,
							callee.id,
							substitution,
							substitution_rewrite
						);
						if (guard == InvalidTerm || result == InvalidTerm)
						{
							possible.clear();
							break;
						}
						if (ProveCondition(guard, facts))
						{
							instantiated_result = result;
							break;
						}
						const Interval guard_value = EvaluateTerm(guard, facts);
						if (guard_value.known && guard_value.upper == 0)
							continue;
						possible.push_back(GuardedResultCase{guard, result});
					}
					if (instantiated_result == InvalidTerm && !possible.empty()
					    && !substitution_rewrite.exhausted)
					{
						instantiated_result = possible.back().result;
						BoundedTermRewrite conditional_rewrite;
						for (std::size_t index = possible.size() - 1; index != 0; --index)
						{
							instantiated_result = MakeConditional(
								possible[index - 1].guard,
								possible[index - 1].result,
								instantiated_result,
								conditional_rewrite
							);
							if (instantiated_result == InvalidTerm)
								break;
						}
					}
				}
				if (call_term != InvalidTerm && summary.has_result)
				{
					const Interval instantiated_interval =
						instantiated_result == InvalidTerm
							? Interval::Unknown()
							: EvaluateTerm(instantiated_result, facts);
					if (instantiated_interval.known)
						facts.intervals.Set(call_term, instantiated_interval);
					if (instantiated_result != InvalidTerm)
					{
						facts.value_sources.Set(call_term, instantiated_result);
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{call_term, instantiated_result}
						);
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{instantiated_result, call_term}
						);
					}
				}
				std::uint32_t parameter_index = 0;
				for (const VerificationSymbol& parameter: callee.symbols)
				{
					if (parameter.kind != VerificationSymbolKind::Parameter)
						continue;
					if (parameter_index >= instruction.operand_count)
						break;
					const ValueId argument_value =
						function.operands[instruction.first_operand + parameter_index++];
					if (std::find(
							summary.upper_bound_parameters.begin(),
							summary.upper_bound_parameters.end(),
							parameter.place
						) != summary.upper_bound_parameters.end())
					{
						const TermId argument = m_terms.ForValue(function.id, argument_value);
						if (call_term != InvalidTerm && argument != InvalidTerm)
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{call_term, argument}
							);
					}
				}
			}

			for (std::uint32_t effect_index = instruction.first_effect;
			     effect_index < instruction.first_effect + instruction.effect_count;
			     ++effect_index)
			{
				const VerificationEffect& effect = function.effects[effect_index];
				if (effect.kind == VerificationEffectKind::WritePlace && effect.place)
				{
					const TermId written = m_terms.Place(function.id, effect.place);
					if (facts.live_places.Get(written))
					{
						ReparentAliases(facts, written);
						ForgetPlace(
							facts,
							m_terms.BeginDependencyQuery(function.id, effect.place)
						);
					}
					facts.live_places.Set(written, 1);
					if (effect.region)
						InvalidateRegionAndAliases(function, effect.region, facts);
				}
				else if (effect.kind == VerificationEffectKind::WriteRegion && effect.region)
				{
					InvalidateRegionAndAliases(function, effect.region, facts);
				}
				else if (effect.kind == VerificationEffectKind::UnknownWrite)
				{
					for (TermId region: facts.region_intervals.Keys())
						facts.region_intervals.Erase(region);
					facts.element_facts.clear();
					facts.forall_facts.clear();
					facts.disjunctions.clear();
					InvalidateAddressTakenPlaces(function, facts);
					if (!instruction.in_unsafe)
						m_result.supported = false;
				}
			}
			if (callee.has_explicit_ensures)
				ApplyCallEnsures(function, instruction, callee, old_arg_terms, facts);
			ReduceFacts(facts);
		}

		std::optional<Int128> IRProver::EvaluateSpecCall(
			FunctionId                    callee_id,
			const SmallVector<Int128, 8>& args,
			std::size_t&                  step_budget,
			std::size_t                   depth
		) const
		{
			if (depth >= 256 || !InRange(callee_id, m_module.functions.size()))
				return std::nullopt;
			const VerificationFunction& callee = m_module.functions[callee_id.value];
			if (!callee.is_spec || !InRange(callee.entry, callee.blocks.size()))
				return std::nullopt;
			SpecEvalKey cache_key;
			cache_key.callee = callee_id;
			for (Int128 a: args)
				cache_key.args.push_back(a);
			if (const auto cached = m_spec_eval_cache.find(cache_key);
			    cached != m_spec_eval_cache.end())
				return cached->second;
			if (step_budget == 0)
				return std::nullopt;

			std::vector<Int128>       values(callee.values.size(), 0);
			std::vector<std::uint8_t> value_known(callee.values.size(), 0);
			std::vector<Int128>       places(callee.places.size(), 0);
			std::vector<std::uint8_t> place_known(callee.places.size(), 0);

			BlockId current_block = callee.entry;
			BlockId prev_block    = BlockId::Invalid();
			bool    budget_hit    = false;

			auto eval_value = [&](ValueId vid) -> std::optional<Int128>
			{
				if (!InRange(vid, values.size()) || !value_known[vid.value])
					return std::nullopt;
				return values[vid.value];
			};

			while (InRange(current_block, callee.blocks.size()))
			{
				if (step_budget == 0)
				{
					budget_hit = true;
					return std::nullopt;
				}
				--step_budget;
				const VerificationBlock& block = callee.blocks[current_block.value];
				for (InstructionId iid = block.first_instruction; iid;
				     iid = callee.instructions[iid.value].next)
				{
					if (step_budget == 0)
					{
						budget_hit = true;
						return std::nullopt;
					}
					--step_budget;
					const VerificationInstruction& ins = callee.instructions[iid.value];
					auto op = [&](std::uint32_t idx) -> std::optional<Int128>
					{
						if (idx >= ins.operand_count)
							return std::nullopt;
						return eval_value(callee.operands[ins.first_operand + idx]);
					};
					auto set_res = [&](Int128 v)
					{
						if (ins.result && InRange(ins.result, values.size()))
						{
							values[ins.result.value]      = v;
							value_known[ins.result.value] = true;
						}
					};
					const VerificationType* res_type = Type(ins.type);

					switch (ins.operation)
					{
						case VerificationOperation::Parameter:
							if (ins.immediate >= args.size())
								return std::nullopt;
							set_res(args[static_cast<std::size_t>(ins.immediate)]);
							break;
						case VerificationOperation::IntegerConstant:
							set_res(
								ins.immediate_negative ? -static_cast<Int128>(ins.immediate)
								                       : static_cast<Int128>(ins.immediate)
							);
							break;
						case VerificationOperation::BoolConstant:
							set_res(ins.immediate != 0 ? 1 : 0);
							break;
						case VerificationOperation::Load:
							if (!InRange(ins.place, places.size()) || !place_known[ins.place.value])
								return std::nullopt;
							set_res(places[ins.place.value]);
							break;
						case VerificationOperation::Store:
							if (ins.operand_count != 1 || !InRange(ins.place, places.size()))
								return std::nullopt;
							if (const auto v = op(0))
							{
								places[ins.place.value]      = *v;
								place_known[ins.place.value] = true;
							}
							else
								return std::nullopt;
							break;
						case VerificationOperation::Convert:
							{
								const auto v = op(0);
								if (!v || !res_type)
									return std::nullopt;
								if (res_type->kind == VerificationTypeKind::Bool)
									set_res(*v != 0 ? 1 : 0);
								else if (res_type->kind == VerificationTypeKind::Integer
								         || res_type->kind == VerificationTypeKind::Enum)
								{
									if (!ins.in_wrapping && !FitsType(*v, *res_type))
										return std::nullopt;
									if (ins.in_wrapping && res_type->bit_width <= 64)
									{
										const std::uint64_t mask =
											UnsignedMaximum(res_type->bit_width);
										std::uint64_t bits =
											static_cast<std::uint64_t>(static_cast<UInt128>(*v))
											& mask;
										if (res_type->is_signed && res_type->bit_width > 0
										    && (bits & (std::uint64_t{1}
										                << (res_type->bit_width - 1)))
										           != 0)
										{
											const Int128 sign_ext =
												static_cast<Int128>(bits)
												- static_cast<Int128>(
													UInt128{1} << res_type->bit_width
												);
											set_res(sign_ext);
										}
										else
											set_res(static_cast<Int128>(bits));
									}
									else if (ins.in_wrapping)
										return std::nullopt;
									else
										set_res(*v);
								}
								else
									return std::nullopt;
								break;
							}
						case VerificationOperation::LogicalNot:
							if (const auto v = op(0))
								set_res(*v == 0 ? 1 : 0);
							else
								return std::nullopt;
							break;
						case VerificationOperation::CheckedNegate:
							{
								const auto v = op(0);
								if (!v || !res_type)
									return std::nullopt;
								const auto r = Neg128(*v);
								if (!r || !FitsType(*r, *res_type))
									return std::nullopt;
								set_res(*r);
								break;
							}
						case VerificationOperation::CheckedAdd:
							{
								const auto l = op(0);
								const auto r = op(1);
								if (!l || !r || !res_type)
									return std::nullopt;
								const auto s = Add128(*l, *r);
								if (!s || !FitsType(*s, *res_type))
									return std::nullopt;
								set_res(*s);
								break;
							}
						case VerificationOperation::CheckedSubtract:
							{
								const auto l = op(0);
								const auto r = op(1);
								if (!l || !r || !res_type)
									return std::nullopt;
								const auto d = Sub128(*l, *r);
								if (!d || !FitsType(*d, *res_type))
									return std::nullopt;
								set_res(*d);
								break;
							}
						case VerificationOperation::CheckedMultiply:
							{
								const auto l = op(0);
								const auto r = op(1);
								if (!l || !r || !res_type)
									return std::nullopt;
								const auto p = Mul128(*l, *r);
								if (!p || !FitsType(*p, *res_type))
									return std::nullopt;
								set_res(*p);
								break;
							}
						case VerificationOperation::Divide:
							{
								const auto l = op(0);
								const auto r = op(1);
								if (!l || !r || *r == 0 || !res_type)
									return std::nullopt;
								if (res_type->is_signed && *l == TypeMinimum(*res_type) && *r == -1)
									return std::nullopt;
								set_res(*l / *r);
								break;
							}
						case VerificationOperation::Remainder:
							{
								const auto l = op(0);
								const auto r = op(1);
								if (!l || !r || *r == 0)
									return std::nullopt;
								set_res(*l % *r);
								break;
							}
						case VerificationOperation::BitAnd:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(static_cast<Int128>(
									static_cast<UInt128>(*l) & static_cast<UInt128>(*r)
								));
							else
								return std::nullopt;
							break;
						case VerificationOperation::BitOr:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(static_cast<Int128>(
									static_cast<UInt128>(*l) | static_cast<UInt128>(*r)
								));
							else
								return std::nullopt;
							break;
						case VerificationOperation::BitXor:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(static_cast<Int128>(
									static_cast<UInt128>(*l) ^ static_cast<UInt128>(*r)
								));
							else
								return std::nullopt;
							break;
						case VerificationOperation::ShiftRight:
							{
								const auto l = op(0);
								const auto r = op(1);
								if (!l || !r || !res_type || *r < 0
								    || *r >= static_cast<Int128>(res_type->bit_width)
								    || *r >= 128)
									return std::nullopt;
								if (res_type->is_signed)
									set_res(ArithmeticShiftRight128(*l, static_cast<std::uint32_t>(*r)));
								else if (*l < 0)
									return std::nullopt;
								else
									set_res(static_cast<Int128>(
										static_cast<UInt128>(*l) >> static_cast<unsigned>(*r)
									));
								break;
							}
						case VerificationOperation::CheckedShiftLeft:
							{
								const auto l = op(0);
								const auto r = op(1);
								if (!l || !r || !res_type || *r < 0
								    || *r >= static_cast<Int128>(res_type->bit_width))
									return std::nullopt;
								if (*l == 0)
								{
									set_res(0);
									break;
								}
								if (*r >= 127)
									return std::nullopt;
								const auto shifted = Mul128(
									*l,
									static_cast<Int128>(UInt128{1} << static_cast<unsigned>(*r))
								);
								if (!shifted || !FitsType(*shifted, *res_type))
									return std::nullopt;
								set_res(*shifted);
								break;
							}
						case VerificationOperation::Equal:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(*l == *r ? 1 : 0);
							else
								return std::nullopt;
							break;
						case VerificationOperation::NotEqual:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(*l != *r ? 1 : 0);
							else
								return std::nullopt;
							break;
						case VerificationOperation::Less:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(*l < *r ? 1 : 0);
							else
								return std::nullopt;
							break;
						case VerificationOperation::LessEqual:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(*l <= *r ? 1 : 0);
							else
								return std::nullopt;
							break;
						case VerificationOperation::Greater:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(*l > *r ? 1 : 0);
							else
								return std::nullopt;
							break;
						case VerificationOperation::GreaterEqual:
							if (const auto l = op(0), r = op(1); l && r)
								set_res(*l >= *r ? 1 : 0);
							else
								return std::nullopt;
							break;
						case VerificationOperation::Phi:
							{
								bool found = false;
								for (std::uint32_t pi = ins.first_phi_input;
								     pi < ins.first_phi_input + ins.phi_input_count;
								     ++pi)
								{
									const VerificationPhiInput& in = callee.phi_inputs[pi];
									if (in.predecessor == prev_block)
									{
										if (const auto v = eval_value(in.value))
										{
											set_res(*v);
											found = true;
										}
										break;
									}
								}
								if (!found)
									return std::nullopt;
								break;
							}
						case VerificationOperation::SpecCall:
							{
								SmallVector<Int128, 8> sub_args;
								for (std::uint32_t ai = 0; ai < ins.operand_count; ++ai)
								{
									const auto a = op(ai);
									if (!a)
										return std::nullopt;
									sub_args.push_back(*a);
								}
								const auto sub_res =
									EvaluateSpecCall(ins.callee, sub_args, step_budget, depth + 1);
								if (!sub_res)
								{
									if (step_budget == 0 || depth + 1 >= 256)
										budget_hit = true;
									return std::nullopt;
								}
								set_res(*sub_res);
								break;
							}
						case VerificationOperation::Assume:
							if (const auto c = op(0); !c || *c == 0)
								return std::nullopt;
							break;
						case VerificationOperation::Assert:
						case VerificationOperation::EnsuresCheck:
						case VerificationOperation::TerminationCheck:
						case VerificationOperation::RefinementCheck:
						case VerificationOperation::Discard: break;
						default: return std::nullopt;
					}
				}

				const VerificationTerminator& term = block.terminator;
				prev_block                         = current_block;
				if (term.kind == VerificationTerminatorKind::Return)
				{
					const auto ret = eval_value(term.value);
					if (ret && !budget_hit && m_spec_eval_cache.size() < 65536)
						m_spec_eval_cache.emplace(std::move(cache_key), ret);
					return ret;
				}
				if (term.kind == VerificationTerminatorKind::Jump && term.edge_count == 1)
				{
					current_block = callee.edges[term.first_edge].to;
					continue;
				}
				if (term.kind == VerificationTerminatorKind::Branch && term.edge_count == 2)
				{
					const auto cond = eval_value(term.value);
					if (!cond)
						return std::nullopt;
					const VerificationEdgeKind want =
						*cond != 0 ? VerificationEdgeKind::True : VerificationEdgeKind::False;
					BlockId next;
					for (std::uint32_t ei = term.first_edge; ei < term.first_edge + term.edge_count;
					     ++ei)
						if (callee.edges[ei].kind == want)
						{
							next = callee.edges[ei].to;
							break;
						}
					current_block = next;
					continue;
				}
				if (term.kind == VerificationTerminatorKind::Switch)
				{
					const auto val = eval_value(term.value);
					if (!val)
						return std::nullopt;
					BlockId next;
					BlockId def_target;
					for (std::uint32_t ei = term.first_edge; ei < term.first_edge + term.edge_count;
					     ++ei)
					{
						const VerificationEdge& e = callee.edges[ei];
						if (e.kind == VerificationEdgeKind::Default)
							def_target = e.to;
						else if (e.kind == VerificationEdgeKind::Case)
						{
							const Int128 lo = e.case_lower_negative
							                    ? -static_cast<Int128>(e.case_lower)
							                    : static_cast<Int128>(e.case_lower);
							const Int128 hi = e.case_upper_negative
							                    ? -static_cast<Int128>(e.case_upper)
							                    : static_cast<Int128>(e.case_upper);
							if (*val >= lo && *val <= hi)
							{
								next = e.to;
								break;
							}
						}
					}
					current_block = next ? next : def_target;
					continue;
				}
				return std::nullopt;
			}
			return std::nullopt;
		}

		TermId IRProver::UnfoldSpecTerm(TermId spec_term, const Facts& facts) const
		{
			if (m_building_summary || m_unfold_depth >= 1)
				return InvalidTerm;
			const Term* node = m_terms.Get(spec_term);
			if (!node || node->operation != TermOperation::SpecCall)
				return InvalidTerm;
			const FunctionId callee_id = node->function;
			if (!InRange(callee_id, m_module.functions.size())
			    || !InRange(callee_id, m_function_summaries.size())
			    || m_function_summary_states[callee_id.value] != 2)
				return InvalidTerm;
			const VerificationFunction& callee  = m_module.functions[callee_id.value];
			const FunctionSummary&      summary = m_function_summaries[callee_id.value];
			if (!summary.expression_result && !summary.guarded_complete)
				return InvalidTerm;

			SmallVector<TermId, 8> arg_terms;
			if (!m_terms.UnpackSpecCall(spec_term, arg_terms))
				return InvalidTerm;
			Substitution  sub;
			std::uint32_t pi = 0;
			for (const VerificationSymbol& sym: callee.symbols)
			{
				if (sym.kind != VerificationSymbolKind::Parameter)
					continue;
				if (pi >= arg_terms.size())
					break;
				sub.Add(PlaceKey{callee.id, sym.place}, arg_terms[pi++]);
			}

			++m_unfold_depth;
			TermId result = InvalidTerm;
			if (summary.expression_result)
				result = m_terms.ForValue(callee.id, summary.expression_result, sub);
			else if (summary.guarded_complete)
			{
				TermId             unique_candidate = InvalidTerm;
				std::size_t        feasible_count   = 0;
				BoundedTermRewrite rw;
				for (const GuardedResultCase& guarded: summary.guarded_results)
				{
					const TermId guard =
						SubstituteSummaryTerm(guarded.guard, callee.id, sub, rw);
					if (guard == InvalidTerm)
					{
						feasible_count = 2;
						break;
					}
					if (ProveCondition(guard, facts))
					{
						result = SubstituteSummaryTerm(guarded.result, callee.id, sub, rw);
						break;
					}
					if (ProveConditionFalse(guard, facts))
						continue;
					++feasible_count;
					if (feasible_count == 1)
						unique_candidate =
							SubstituteSummaryTerm(guarded.result, callee.id, sub, rw);
				}
				if (result == InvalidTerm && feasible_count == 1)
					result = unique_candidate;
			}
			--m_unfold_depth;
			if (result != InvalidTerm)
				result = SimplifyAdditiveTerm(result);
			return result;
		}

		TermId IRProver::SimplifyAdditiveTerm(TermId term_id) const
		{
			const Term* node = m_terms.Get(term_id);
			if (!node)
				return term_id;
			const Term copy = *node;
			if (copy.operation == TermOperation::Add || copy.operation == TermOperation::Subtract)
			{
				if (copy.is_wrapping)
					return term_id;
				const TermId l = SimplifyAdditiveTerm(copy.left);
				const TermId r = SimplifyAdditiveTerm(copy.right);
				const Term*  ln = m_terms.Get(l);
				const Term*  rn = m_terms.Get(r);
				if (ln && rn && rn->operation == TermOperation::Constant && !rn->is_negative)
				{
					const std::uint64_t c2 = rn->value;
					if (c2 == 0)
						return l;
					if (!ln->is_wrapping
					    && (ln->operation == TermOperation::Add
					        || ln->operation == TermOperation::Subtract))
					{
						const Term* lrn = m_terms.Get(ln->right);
						if (lrn && lrn->operation == TermOperation::Constant && !lrn->is_negative)
						{
							const TermId        base = ln->left;
							const std::uint64_t c1   = lrn->value;
							const bool          s1   = ln->operation == TermOperation::Add;
							const bool          s2   = copy.operation == TermOperation::Add;
							if (s1 == s2)
							{
								if (c1 <= std::numeric_limits<std::uint64_t>::max() - c2)
								{
									const TermId c_term = m_terms.Intern(Term{
										TermOperation::Constant,
										InvalidTerm,
										InvalidTerm,
										copy.type,
										copy.function,
										PlaceId::Invalid(),
										c1 + c2,
										false,
									});
									return m_terms.Intern(Term{
										copy.operation,
										base,
										c_term,
										copy.type,
										copy.function,
										PlaceId::Invalid(),
										0,
										false,
									});
								}
							}
							else if (c1 == c2)
								return base;
							else if (c1 > c2)
							{
								const TermId c_term = m_terms.Intern(Term{
									TermOperation::Constant,
									InvalidTerm,
									InvalidTerm,
									copy.type,
									copy.function,
									PlaceId::Invalid(),
									c1 - c2,
									false,
								});
								return m_terms.Intern(Term{
									s1 ? TermOperation::Add : TermOperation::Subtract,
									base,
									c_term,
									copy.type,
									copy.function,
									PlaceId::Invalid(),
									0,
									false,
								});
							}
							else
							{
								const TermId c_term = m_terms.Intern(Term{
									TermOperation::Constant,
									InvalidTerm,
									InvalidTerm,
									copy.type,
									copy.function,
									PlaceId::Invalid(),
									c2 - c1,
									false,
								});
								return m_terms.Intern(Term{
									s2 ? TermOperation::Add : TermOperation::Subtract,
									base,
									c_term,
									copy.type,
									copy.function,
									PlaceId::Invalid(),
									0,
									false,
								});
							}
						}
					}
				}
				if (l != copy.left || r != copy.right)
				{
					Term rebuilt  = copy;
					rebuilt.left  = l;
					rebuilt.right = r;
					return m_terms.Intern(rebuilt);
				}
				return term_id;
			}
			if (copy.left != InvalidTerm || copy.right != InvalidTerm)
			{
				const TermId l =
					copy.left != InvalidTerm ? SimplifyAdditiveTerm(copy.left) : InvalidTerm;
				const TermId r =
					copy.right != InvalidTerm ? SimplifyAdditiveTerm(copy.right) : InvalidTerm;
				if (l != copy.left || r != copy.right)
				{
					Term rebuilt  = copy;
					rebuilt.left  = l;
					rebuilt.right = r;
					return m_terms.Intern(rebuilt);
				}
			}
			return term_id;
		}

		TermId IRProver::SimplifyTerm(TermId term_id, const Facts& facts, int depth) const
		{
			if (term_id == InvalidTerm || depth >= 3)
				return term_id;
			term_id          = CanonicalAlias(term_id, facts);
			const Term* node = m_terms.Get(term_id);
			if (!node)
				return term_id;
			const Term copy = *node;
			if (copy.operation == TermOperation::Conditional)
			{
				const Term* choice = m_terms.Get(copy.right);
				if (choice && choice->operation == TermOperation::Choice)
				{
					const TermId when_true  = choice->left;
					const TermId when_false = choice->right;
					if (ProveCondition(copy.left, facts))
						return SimplifyTerm(when_true, facts, depth + 1);
					if (ProveConditionFalse(copy.left, facts))
						return SimplifyTerm(when_false, facts, depth + 1);
				}
			}
			if (copy.operation == TermOperation::SpecCall)
			{
				const TermId unfolded = UnfoldSpecTerm(term_id, facts);
				if (unfolded != InvalidTerm && unfolded != term_id)
					return SimplifyTerm(unfolded, facts, depth + 1);
			}
			if (copy.operation == TermOperation::Convert)
			{
				const TermId unwrapped = UnwrapValuePreservingConvert(term_id, facts);
				if (unwrapped != term_id)
					return SimplifyTerm(unwrapped, facts, depth + 1);
			}
			if (copy.operation == TermOperation::Add || copy.operation == TermOperation::Subtract)
			{
				const TermId sl = SimplifyTerm(copy.left, facts, depth + 1);
				const TermId sr = SimplifyTerm(copy.right, facts, depth + 1);
				if (sl != copy.left || sr != copy.right)
				{
					Term rebuilt  = copy;
					rebuilt.left  = sl;
					rebuilt.right = sr;
					return SimplifyAdditiveTerm(m_terms.Intern(rebuilt));
				}
			}
			return term_id;
		}

		bool IRProver::TermsCongruent(TermId left, TermId right, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery(facts);
			return TermsCongruent(left, right, facts, cache, 0);
		}

		bool IRProver::TermsCongruent(
			TermId           left,
			TermId           right,
			const Facts&     facts,
			ProofQueryCache& cache,
			int              depth
		) const
		{
			if (left == InvalidTerm || right == InvalidTerm || depth > 2)
				return false;
			left  = UnwrapValuePreservingConvert(CanonicalAlias(left, facts), facts, cache);
			right = UnwrapValuePreservingConvert(CanonicalAlias(right, facts), facts, cache);
			if (left == right)
				return true;
			const AffineExpression fast_diff = NormalizeAffineCached(left, right, facts, cache);
			if (fast_diff.valid && fast_diff.coefficients.empty()
			    && fast_diff.constant.magnitude.IsZero())
				return true;
			const Term* ln = m_terms.Get(left);
			const Term* rn = m_terms.Get(right);
			if (!ln || !rn)
				return false;
			if (ln->operation == TermOperation::SpecCall && rn->operation == TermOperation::SpecCall
			    && ln->function == rn->function && ln->value == rn->value)
			{
				SmallVector<TermId, 8> la;
				SmallVector<TermId, 8> ra;
				if (m_terms.UnpackSpecCall(left, la) && m_terms.UnpackSpecCall(right, ra)
				    && la.size() == ra.size())
				{
					bool all_eq = true;
					for (std::size_t i = 0; i < la.size(); ++i)
					{
						if (TermsCongruent(la[i], ra[i], facts, cache, depth + 1))
							continue;
						const AffineExpression arg_diff =
							NormalizeAffineWithEqualitiesCached(la[i], ra[i], facts, cache);
						if (arg_diff.valid && arg_diff.coefficients.empty()
						    && arg_diff.constant.magnitude.IsZero())
							continue;
						if (depth <= 1 && ProvesTermLessEqual(la[i], ra[i], facts, cache)
						    && ProvesTermLessEqual(ra[i], la[i], facts, cache))
							continue;
						all_eq = false;
						break;
					}
					if (all_eq)
						return true;
				}
			}
			if (ln->operation == TermOperation::Element && rn->operation == TermOperation::Element)
				return TermsCongruent(ln->left, rn->left, facts, cache, depth + 1)
				    && TermsCongruent(ln->right, rn->right, facts, cache, depth + 1);
			if (depth == 0)
			{
				const AffineExpression eq_diff =
					NormalizeAffineWithEqualitiesCached(left, right, facts, cache);
				if (eq_diff.valid && eq_diff.coefficients.empty()
				    && eq_diff.constant.magnitude.IsZero())
					return true;
			}
			return false;
		}

		void IRProver::UnfoldTrackedSpecCalls(Facts& facts) const
		{
			if (m_building_summary || m_unfold_depth > 0 || facts.less_than.empty())
				return;
			SmallVector<TermId, 8> candidates;
			auto already_has_equality = [&](TermId t)
			{
				const auto it = std::lower_bound(
					facts.less_equal.begin(),
					facts.less_equal.end(),
					std::pair<TermId, TermId>{t, InvalidTerm}
				);
				for (auto cur = it; cur != facts.less_equal.end() && cur->first == t; ++cur)
					if (cur->second != t
					    && std::binary_search(
							   facts.less_equal.begin(),
							   facts.less_equal.end(),
							   std::pair<TermId, TermId>{cur->second, t}
						   ))
						return true;
				return false;
			};
			auto collect = [&](TermId t)
			{
				const Term* n = m_terms.Get(t);
				if (n && n->operation == TermOperation::SpecCall && candidates.size() < 4
				    && !already_has_equality(t)
				    && std::find(candidates.begin(), candidates.end(), t) == candidates.end())
					candidates.push_back(t);
			};
			for (const auto& rel: facts.less_than)
			{
				collect(rel.first);
				collect(rel.second);
			}
			for (TermId spec_t: candidates)
			{
				const TermId unfolded = UnfoldSpecTerm(spec_t, facts);
				if (unfolded != InvalidTerm && unfolded != spec_t)
				{
					InsertSortedUnique(
						facts.less_equal,
						std::pair<TermId, TermId>{spec_t, unfolded}
					);
					InsertSortedUnique(
						facts.less_equal,
						std::pair<TermId, TermId>{unfolded, spec_t}
					);
				}
			}
		}

		bool IRProver::IsContradictory(const Facts& facts) const
		{
			if (m_checking_contradiction)
				return false;
			m_checking_contradiction = true;
			ProofQueryCache cache    = BeginProofQuery(facts);
			bool            contradictory = false;
			for (const auto& strict: facts.less_than)
			{
				if (strict.first == strict.second
				    || ProvesTermLessEqual(strict.second, strict.first, facts, cache))
				{
					contradictory = true;
					break;
				}
				const Interval l = EvaluateTerm(strict.first, facts, cache);
				const Interval r = EvaluateTerm(strict.second, facts, cache);
				if (l.known && r.known && l.lower >= r.upper)
				{
					contradictory = true;
					break;
				}
			}
			if (!contradictory)
			{
				for (const auto& le: facts.less_equal)
				{
					const Interval* l = facts.intervals.Get(le.first);
					const Interval* r = facts.intervals.Get(le.second);
					if (l && l->known && r && r->known && l->lower > r->upper)
					{
						contradictory = true;
						break;
					}
				}
			}
			if (!contradictory)
			{
				for (TermId nz: facts.nonzero)
				{
					const Interval iv = EvaluateTerm(nz, facts, cache);
					if (iv.known && iv.lower == 0 && iv.upper == 0)
					{
						contradictory = true;
						break;
					}
				}
			}
			if (!contradictory)
			{
				for (const auto& [term, val]: facts.not_equal_const)
				{
					const Interval iv = EvaluateTerm(term, facts, cache);
					if (iv.known && iv.lower == val && iv.upper == val)
					{
						contradictory = true;
						break;
					}
				}
			}
			if (!contradictory)
			{
				facts.float_ranges.ForEach(
					[&](TermId, const FloatRange& fr)
					{
						if (fr.empty)
							contradictory = true;
					}
				);
			}
			m_checking_contradiction = false;
			return contradictory;
		}

		void IRProver::InstantiateForall(
			const Facts::ForallFact& forall_fact,
			TermId                   argument,
			Facts&                   facts
		) const
		{
			Substitution sub;
			sub.Add(PlaceKey{forall_fact.owner, forall_fact.var_place}, argument);
			BoundedTermRewrite rw;
			TermId             instantiated = SubstituteSummaryTerm(
                forall_fact.body,
                forall_fact.owner,
                sub,
                rw,
                true
            );
			if (instantiated == InvalidTerm || rw.exhausted)
				return;
			instantiated = SimplifyAdditiveTerm(instantiated);
			const Term* node = m_terms.Get(instantiated);
			if (node && node->operation == TermOperation::Equal)
			{
				const Term   node_copy = *node;
				const TermId l         = node_copy.left;
				const TermId r         = node_copy.right;
				const TermId sl        = SimplifyTerm(l, facts);
				const TermId sr        = SimplifyTerm(r, facts);
				if (sl != InvalidTerm && sr != InvalidTerm && (sl != l || sr != r))
				{
					const TermId eq_simplified = m_terms.Intern(Term{
						TermOperation::Equal,
						sl,
						sr,
						node_copy.type,
						node_copy.function,
						PlaceId::Invalid(),
						0,
						false,
					});
					RefineTrue(eq_simplified, facts);
				}
			}
			RefineTrue(instantiated, facts);
		}

		void IRProver::TryInstantiateForallsForIndex(
			TermId sequence,
			TermId index,
			TermId result_term,
			Facts& facts
		) const
		{
			if (facts.forall_facts.empty())
				return;
			const TermId seq_canon = CanonicalAlias(sequence, facts);
			const TermId idx_canon = CanonicalAlias(index, facts);
			const auto   snapshot  = facts.forall_facts;
			for (const Facts::ForallFact& ff: snapshot)
			{
				const bool in_lo = ProvesTermLessEqual(ff.lo, idx_canon, facts);
				const bool in_hi = ff.inclusive ? ProvesTermLessEqual(idx_canon, ff.hi, facts)
				                                : ProveStrictLess(idx_canon, ff.hi, facts);
				if (!in_lo || !in_hi)
					continue;
				InstantiateForall(ff, idx_canon, facts);
			}
			// Link any newly-recorded ElementFact at (seq, idx) to result_term.
			const TermId unwrapped_idx = UnwrapValuePreservingConvert(idx_canon, facts);
			for (const Facts::ElementFact& ef: facts.element_facts)
			{
				if (CanonicalAlias(ef.sequence, facts) != seq_canon)
					continue;
				const TermId ef_idx = UnwrapValuePreservingConvert(ef.index, facts);
				const TermId ef_val = CanonicalAlias(ef.value, facts);
				if (ef_val == result_term)
					continue;
				bool idx_eq = (ef_idx == unwrapped_idx);
				if (!idx_eq)
				{
					ProofQueryCache eq_cache = BeginProofQuery(facts);
					const AffineExpression diff =
						NormalizeAffineWithEqualitiesCached(unwrapped_idx, ef_idx, facts, eq_cache);
					idx_eq = (diff.valid && diff.coefficients.empty()
					          && diff.constant.magnitude.IsZero())
					      || (ProvesTermLessEqual(unwrapped_idx, ef_idx, facts, eq_cache)
					          && ProvesTermLessEqual(ef_idx, unwrapped_idx, facts, eq_cache));
				}
				if (idx_eq)
				{
					const TermId simp_val = SimplifyTerm(ef_val, facts);
					const TermId bound_val =
						(simp_val != InvalidTerm && simp_val != ef_val) ? simp_val : ef_val;
					const Interval iv = EvaluateTerm(bound_val, facts);
					if (iv.known)
					{
						const Interval cur = EvaluateTerm(result_term, facts);
						facts.intervals.Set(
							result_term,
							cur.known ? IntersectIntervals(cur, iv) : iv
						);
					}
					InsertSortedUnique(
						facts.less_equal,
						std::pair<TermId, TermId>{result_term, bound_val}
					);
					InsertSortedUnique(
						facts.less_equal,
						std::pair<TermId, TermId>{bound_val, result_term}
					);
					if (bound_val != ef_val)
					{
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{result_term, ef_val}
						);
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{ef_val, result_term}
						);
					}
				}
			}
		}

		bool IRProver::ProveForall(Term forall_term, const Facts& facts) const
		{
			if (m_forall_depth >= 2)
				return false;
			const Term* bounds = m_terms.Get(forall_term.right);
			if (!bounds || bounds->operation != TermOperation::Choice
			    || forall_term.left == InvalidTerm || bounds->left == InvalidTerm
			    || bounds->right == InvalidTerm)
				return false;
			const TermId     lo        = CanonicalAlias(bounds->left, facts);
			const TermId     hi        = CanonicalAlias(bounds->right, facts);
			const TermId     body      = forall_term.left;
			const FunctionId owner     = forall_term.function;
			const PlaceId    var_place = forall_term.place;
			const bool       inclusive = forall_term.value != 0;

			// Empty range is vacuously true.
			if (inclusive ? ProveStrictLess(hi, lo, facts) : ProvesTermLessEqual(hi, lo, facts))
				return true;

			const TermId sk = m_terms.Place(owner, var_place);
			if (sk == InvalidTerm)
				return false;

			auto find_conditional_guard = [&](TermId root) -> TermId
			{
				std::array<TermId, 64> stack{};
				std::size_t            sp = 0;
				stack[sp++]               = root;
				while (sp != 0)
				{
					const Term* t = m_terms.Get(stack[--sp]);
					if (!t)
						continue;
					if (t->operation == TermOperation::Conditional)
						return t->left;
					if (t->left != InvalidTerm && sp < stack.size())
						stack[sp++] = t->left;
					if (t->right != InvalidTerm && sp < stack.size())
						stack[sp++] = t->right;
				}
				return InvalidTerm;
			};

			auto prove_case = [&](Facts case_facts) -> bool
			{
				ReduceFacts(case_facts);
				if (!case_facts.disjunctions.empty())
				{
					DischargeDisjunctions(case_facts);
					ReduceFacts(case_facts);
				}
				if (IsContradictory(case_facts))
					return true;
				const auto existing_foralls = case_facts.forall_facts;
				for (const Facts::ForallFact& ff: existing_foralls)
				{
					const bool in_lo = ProvesTermLessEqual(ff.lo, sk, case_facts);
					const bool in_hi = ff.inclusive ? ProvesTermLessEqual(sk, ff.hi, case_facts)
					                                : ProveStrictLess(sk, ff.hi, case_facts);
					if (in_lo && in_hi)
						InstantiateForall(ff, sk, case_facts);
				}
				const auto existing_elements = case_facts.element_facts;
				for (const Facts::ElementFact& ef: existing_elements)
				{
					const TermId ef_idx = UnwrapValuePreservingConvert(ef.index, case_facts);
					const TermId sk_unw = UnwrapValuePreservingConvert(sk, case_facts);
					bool         idx_eq = (ef_idx == sk_unw);
					if (!idx_eq)
					{
						ProofQueryCache eq_cache = BeginProofQuery(case_facts);
						const AffineExpression diff = NormalizeAffineWithEqualitiesCached(
							sk_unw,
							ef_idx,
							case_facts,
							eq_cache
						);
						idx_eq = (diff.valid && diff.coefficients.empty()
						          && diff.constant.magnitude.IsZero())
						      || (ProvesTermLessEqual(sk_unw, ef_idx, case_facts, eq_cache)
						          && ProvesTermLessEqual(ef_idx, sk_unw, case_facts, eq_cache));
					}
					if (idx_eq)
					{
						const VerificationType* seq_type = Type(ef.sequence);
						const VerificationTypeId elem_type =
							seq_type && seq_type->element ? seq_type->element : Type(ef.value)
							    ? m_terms.Get(ef.value)->type
							    : VerificationTypeId::Invalid();
						if (elem_type)
						{
							const TermId elem_term = m_terms.Intern(Term{
								TermOperation::Element,
								CanonicalAlias(ef.sequence, case_facts),
								sk,
								elem_type,
								owner,
								PlaceId::Invalid(),
								0,
								false,
							});
							const TermId val = CanonicalAlias(ef.value, case_facts);
							InsertSortedUnique(
								case_facts.less_equal,
								std::pair<TermId, TermId>{elem_term, val}
							);
							InsertSortedUnique(
								case_facts.less_equal,
								std::pair<TermId, TermId>{val, elem_term}
							);
						}
					}
				}
				ReduceFacts(case_facts);
				if (IsContradictory(case_facts))
					return true;
				if (ProveCondition(body, case_facts))
					return true;
				const TermId cond_guard = find_conditional_guard(body);
				if (cond_guard != InvalidTerm && !ProveCondition(cond_guard, case_facts)
				    && !ProveConditionFalse(cond_guard, case_facts))
				{
					Facts true_facts = case_facts;
					RefineTrue(cond_guard, true_facts);
					ReduceFacts(true_facts);
					Facts false_facts = case_facts;
					RefineFalse(cond_guard, false_facts);
					ReduceFacts(false_facts);
					if ((IsContradictory(true_facts) || ProveCondition(body, true_facts))
					    && (IsContradictory(false_facts) || ProveCondition(body, false_facts)))
						return true;
				}
				return false;
			};

			++m_forall_depth;
			Facts sk_facts = facts;
			sk_facts.live_places.Set(sk, 1);
			if (const VerificationType* sk_type = Type(sk))
			{
				const Interval dom = DeclaredInterval(*sk_type);
				if (dom.known)
					sk_facts.intervals.Set(sk, dom);
			}
			const Interval lo_iv = EvaluateTerm(lo, sk_facts);
			const Interval hi_iv = EvaluateTerm(hi, sk_facts);
			if (lo_iv.known || hi_iv.known)
			{
				const Interval* cur = sk_facts.intervals.Get(sk);
				Int128          low = cur && cur->known ? cur->lower : kInt128Min;
				Int128          up  = cur && cur->known ? cur->upper : kInt128Max;
				if (lo_iv.known && lo_iv.lower > low)
					low = lo_iv.lower;
				if (hi_iv.known)
				{
					const Int128 hi_bound = inclusive ? hi_iv.upper : hi_iv.upper - 1;
					if (hi_bound < up)
						up = hi_bound;
				}
				if (low > up)
				{
					--m_forall_depth;
					return true;
				}
				sk_facts.intervals.Set(sk, Interval{true, low, up});
			}
			InsertSortedUnique(sk_facts.less_equal, std::pair<TermId, TermId>{lo, sk});
			if (inclusive)
				InsertSortedUnique(sk_facts.less_equal, std::pair<TermId, TermId>{sk, hi});
			else
			{
				InsertSortedUnique(sk_facts.less_than, std::pair<TermId, TermId>{sk, hi});
				InsertSortedUnique(sk_facts.less_equal, std::pair<TermId, TermId>{sk, hi});
			}
			// If lo/hi depends on a Conditional value_source (e.g. `column = min(row+1, selected)`),
			// splitting on its guard can discharge cases like `column == row + 1` vs `column == selected`.
			if (prove_case(sk_facts))
			{
				--m_forall_depth;
				return true;
			}
			// Try splitting on a single conditional value_source attached to lo or hi (e.g. `min`).
			{
				TermId bound_cond = InvalidTerm;
				auto   check_bound_cond = [&](TermId t)
				{
					if (bound_cond != InvalidTerm)
						return;
					if (const TermId* src = sk_facts.value_sources.Get(t))
						bound_cond = find_conditional_guard(*src);
					const Term* tn = m_terms.Get(t);
					if (bound_cond == InvalidTerm && tn
					    && (tn->operation == TermOperation::Add
					        || tn->operation == TermOperation::Subtract))
					{
						if (const TermId* lsrc =
						        sk_facts.value_sources.Get(CanonicalAlias(tn->left, sk_facts)))
							bound_cond = find_conditional_guard(*lsrc);
					}
				};
				check_bound_cond(lo);
				check_bound_cond(hi);
				if (bound_cond != InvalidTerm && !ProveCondition(bound_cond, sk_facts)
				    && !ProveConditionFalse(bound_cond, sk_facts))
				{
					Facts tf = sk_facts;
					RefineTrue(bound_cond, tf);
					Facts ff = sk_facts;
					RefineFalse(bound_cond, ff);
					if (prove_case(std::move(tf)) && prove_case(std::move(ff)))
					{
						--m_forall_depth;
						return true;
					}
				}
			}
			// Boundary & ElementFact point splits: sk == lo vs sk > lo; sk == hi vs sk < hi.
			{
				Facts eq_lo = sk_facts;
				InsertSortedUnique(eq_lo.less_equal, std::pair<TermId, TermId>{sk, lo});
				if (lo_iv.known)
				{
					const Interval* cur = eq_lo.intervals.Get(sk);
					eq_lo.intervals.Set(sk, cur && cur->known ? IntersectIntervals(*cur, lo_iv) : lo_iv);
				}
				Facts gt_lo = sk_facts;
				InsertSortedUnique(gt_lo.less_than, std::pair<TermId, TermId>{lo, sk});
				if (const Term* lo_node = m_terms.Get(lo))
				{
					const VerificationTypeId lo_type = lo_node->type;
					const TermId one = m_terms.Intern(Term{
						TermOperation::Constant,
						InvalidTerm,
						InvalidTerm,
						lo_type,
						owner,
						PlaceId::Invalid(),
						1,
						false,
					});
					const TermId lo_plus_one = SimplifyAdditiveTerm(m_terms.Intern(Term{
						TermOperation::Add,
						lo,
						one,
						lo_type,
						owner,
						PlaceId::Invalid(),
						0,
						false,
					}));
					InsertSortedUnique(gt_lo.less_equal, std::pair<TermId, TermId>{lo_plus_one, sk});
				}
				if (lo_iv.known)
				{
					const Interval* cur = gt_lo.intervals.Get(sk);
					if (cur && cur->known && lo_iv.lower + 1 > cur->lower)
						gt_lo.intervals.Set(sk, Interval{true, lo_iv.lower + 1, cur->upper});
				}
				if (prove_case(std::move(eq_lo)) && prove_case(std::move(gt_lo)))
				{
					--m_forall_depth;
					return true;
				}
			}
			if (inclusive)
			{
				Facts eq_hi = sk_facts;
				InsertSortedUnique(eq_hi.less_equal, std::pair<TermId, TermId>{hi, sk});
				if (hi_iv.known)
				{
					const Interval* cur = eq_hi.intervals.Get(sk);
					eq_hi.intervals.Set(sk, cur && cur->known ? IntersectIntervals(*cur, hi_iv) : hi_iv);
				}
				Facts lt_hi = sk_facts;
				InsertSortedUnique(lt_hi.less_than, std::pair<TermId, TermId>{sk, hi});
				if (prove_case(std::move(eq_hi)) && prove_case(std::move(lt_hi)))
				{
					--m_forall_depth;
					return true;
				}
			}
			// Try splitting at any ElementFact index inside the range.
			std::size_t splits_tried = 0;
			for (const Facts::ElementFact& ef: facts.element_facts)
			{
				if (splits_tried >= 3)
					break;
				const TermId pt = CanonicalAlias(ef.index, sk_facts);
				if (pt == lo || pt == hi)
					continue;
				++splits_tried;
				Facts lt_pt = sk_facts;
				InsertSortedUnique(lt_pt.less_than, std::pair<TermId, TermId>{sk, pt});
				InsertSortedUnique(lt_pt.less_equal, std::pair<TermId, TermId>{sk, pt});
				Facts eq_pt = sk_facts;
				InsertSortedUnique(eq_pt.less_equal, std::pair<TermId, TermId>{sk, pt});
				InsertSortedUnique(eq_pt.less_equal, std::pair<TermId, TermId>{pt, sk});
				Facts gt_pt = sk_facts;
				InsertSortedUnique(gt_pt.less_than, std::pair<TermId, TermId>{pt, sk});
				InsertSortedUnique(gt_pt.less_equal, std::pair<TermId, TermId>{pt, sk});
				if (prove_case(std::move(lt_pt)) && prove_case(std::move(eq_pt))
				    && prove_case(std::move(gt_pt)))
				{
					--m_forall_depth;
					return true;
				}
			}
			--m_forall_depth;
			return false;
		}

		void IRProver::CheckForallBody(
			const VerificationFunction&    function,
			const VerificationInstruction& instruction,
			const Facts&                   facts
		)
		{
			if (!instruction.sub_block || !InRange(instruction.sub_block, function.blocks.size())
			    || instruction.operand_count != 2 || !instruction.place)
				return;
			const TermId lo        = CanonicalAlias(OperandTerm(function, instruction, 0), facts);
			const TermId hi        = CanonicalAlias(OperandTerm(function, instruction, 1), facts);
			const bool   inclusive = instruction.immediate != 0;
			if (inclusive ? ProveStrictLess(hi, lo, facts) : ProvesTermLessEqual(hi, lo, facts))
				return;
			const TermId var_term = m_terms.Place(function.id, instruction.place);
			if (var_term == InvalidTerm)
				return;
			Facts body_facts = facts;
			body_facts.live_places.Set(var_term, 1);
			if (const VerificationType* vt = Type(var_term))
			{
				const Interval dom = DeclaredInterval(*vt);
				if (dom.known)
					body_facts.intervals.Set(var_term, dom);
			}
			InsertSortedUnique(body_facts.less_equal, std::pair<TermId, TermId>{lo, var_term});
			if (inclusive)
				InsertSortedUnique(body_facts.less_equal, std::pair<TermId, TermId>{var_term, hi});
			else
			{
				InsertSortedUnique(body_facts.less_than, std::pair<TermId, TermId>{var_term, hi});
				InsertSortedUnique(body_facts.less_equal, std::pair<TermId, TermId>{var_term, hi});
			}
			ReduceFacts(body_facts);
			if (IsContradictory(body_facts))
				return;

			// Proper forward dataflow with sound fact joining over the `forall`
			// body DAG so every incoming path into a short-circuit/ternary merge
			// block (e.g. `(i == 0 || true) && (1u8 / i == 1)`) is checked!
			std::vector<BlockId> topo_blocks;
			{
				std::vector<BlockId> rpo;
				std::vector<std::uint8_t> color(function.blocks.size(), 0);
				auto dfs = [&](const auto& self, BlockId bid) -> void
				{
					if (!InRange(bid, function.blocks.size()) || color[bid.value] != 0)
						return;
					color[bid.value] = 1;
					const VerificationTerminator& term = function.blocks[bid.value].terminator;
					for (std::uint32_t ei = term.first_edge; ei < term.first_edge + term.edge_count;
					     ++ei)
						if (ei < function.edges.size())
							self(self, function.edges[ei].to);
					color[bid.value] = 2;
					rpo.push_back(bid);
				};
				dfs(dfs, instruction.sub_block);
				std::reverse(rpo.begin(), rpo.end());
				topo_blocks = std::move(rpo);
			}
			std::vector<std::optional<Facts>> in_facts(function.blocks.size());
			in_facts[instruction.sub_block.value] = std::move(body_facts);
			for (BlockId blk: topo_blocks)
			{
				if (!in_facts[blk.value])
					continue;
				TransferResult tr = TransferBlock(function, blk, *in_facts[blk.value], true);
				for (auto& [succ, sf]: tr.successors)
				{
					if (!InRange(succ, in_facts.size()) || IsContradictory(sf))
						continue;
					if (!in_facts[succ.value])
						in_facts[succ.value] = std::move(sf);
					else
					{
						Facts joined = JoinFacts(*in_facts[succ.value], sf);
						in_facts[succ.value] = std::move(joined);
					}
				}
			}
		}

		void IRProver::AddZeroInitForall(
			const VerificationFunction& function,
			PlaceId                     array_place,
			TermId                      extent_term,
			VerificationTypeId          element_type,
			Facts&                      facts
		) const
		{
			if (!m_bool_type || facts.forall_facts.size() >= 8)
				return;
			const VerificationType* elem_t = Type(element_type);
			if (!elem_t
			    || (elem_t->kind != VerificationTypeKind::Integer
			        && elem_t->kind != VerificationTypeKind::Bool))
				return;
			const Term* extent_node = m_terms.Get(extent_term);
			if (!extent_node)
				return;
			const VerificationTypeId idx_type    = extent_node->type;
			const PlaceId            synth_place = PlaceId::FromIndex(0x80000000u | array_place.value);
			const TermId             arr_term    = m_terms.Place(function.id, array_place);
			const TermId             var_term    = m_terms.Intern(Term{
                TermOperation::Place,
                InvalidTerm,
                InvalidTerm,
                idx_type,
                function.id,
                synth_place,
                0,
                false,
            });
			const TermId             zero_idx    = m_terms.Intern(Term{
                TermOperation::Constant,
                InvalidTerm,
                InvalidTerm,
                idx_type,
                function.id,
                PlaceId::Invalid(),
                0,
                false,
            });
			const TermId             zero_val    = m_terms.Intern(Term{
                TermOperation::Constant,
                InvalidTerm,
                InvalidTerm,
                element_type,
                function.id,
                PlaceId::Invalid(),
                0,
                false,
            });
			const TermId             elem_term   = m_terms.Intern(Term{
                TermOperation::Element,
                arr_term,
                var_term,
                element_type,
                function.id,
                PlaceId::Invalid(),
                0,
                false,
            });
			const TermId             body_term   = m_terms.Intern(Term{
                TermOperation::Equal,
                elem_term,
                zero_val,
                m_bool_type,
                function.id,
                PlaceId::Invalid(),
                0,
                false,
            });
			const Facts::ForallFact  ff{
                zero_idx,
                CanonicalAlias(extent_term, facts),
                body_term,
                function.id,
                synth_place,
                false,
            };
			if (std::find(facts.forall_facts.begin(), facts.forall_facts.end(), ff)
			    == facts.forall_facts.end())
				facts.forall_facts.push_back(ff);
		}

		bool IRProver::ForallBodyReadsRegionOnlyAtVar(
			TermId       body,
			FunctionId   owner,
			PlaceId      var_place,
			RegionId     region,
			TermId       written_seq,
			const Facts& facts,
			bool&        reads_region
		) const
		{
			reads_region = false;
			std::array<TermId, 128> stack{};
			std::size_t             sp = 0;
			stack[sp++]                = body;
			while (sp != 0)
			{
				const TermId cur_id = stack[--sp];
				const Term*  t      = m_terms.Get(cur_id);
				if (!t)
					continue;
				if (t->operation == TermOperation::SpecCall)
				{
					SmallVector<TermId, 8> args;
					if (!m_terms.UnpackSpecCall(cur_id, args)
					    || TermReadsRegion(cur_id, region))
					{
						reads_region = true;
						return false;
					}
					for (TermId arg: args)
					{
						if (sp >= stack.size())
						{
							reads_region = true;
							return false;
						}
						stack[sp++] = arg;
					}
					continue;
				}
				if (t->operation == TermOperation::Element)
				{
					const Term* seq = m_terms.Get(t->left);
					RegionId    seq_region;
					if (seq && seq->operation == TermOperation::Place
					    && InRange(seq->function, m_module.functions.size()))
					{
						const VerificationFunction& fn = m_module.functions[seq->function.value];
						if (InRange(seq->place, fn.places.size()))
							seq_region = fn.places[seq->place.value].region;
					}
					if (!seq_region || seq_region == region)
					{
						reads_region = true;
						if (written_seq == InvalidTerm
						    || CanonicalAlias(t->left, facts) != written_seq)
							return false;
						const Term* ix = m_terms.Get(t->right);
						while (ix && ix->operation == TermOperation::Convert && !ix->is_wrapping
						       && InRange(ix->type, m_module.types.size())
						       && m_module.types[ix->type.value].kind
						              != VerificationTypeKind::Bool)
							ix = m_terms.Get(ix->left);
						if (!ix || ix->operation != TermOperation::Place || ix->function != owner
						    || ix->place != var_place)
							return false;
					}
					// Always traverse index and sequence subterms so nested reads like
					// `c[a[i]]` are never skipped when `region(c) != region(a)`.
					if (t->left != InvalidTerm)
					{
						if (sp >= stack.size())
						{
							reads_region = true;
							return false;
						}
						stack[sp++] = t->left;
					}
					if (t->right != InvalidTerm)
					{
						if (sp >= stack.size())
						{
							reads_region = true;
							return false;
						}
						stack[sp++] = t->right;
					}
					continue;
				}
				if (t->left != InvalidTerm)
				{
					if (sp >= stack.size())
					{
						reads_region = true;
						return false;
					}
					stack[sp++] = t->left;
				}
				if (t->right != InvalidTerm)
				{
					if (sp >= stack.size())
					{
						reads_region = true;
						return false;
					}
					stack[sp++] = t->right;
				}
			}
			return true;
		}

		void IRProver::UpdateForallsOnElementStore(
			const VerificationFunction& function,
			RegionId                    written_region,
			TermId                      written_seq,
			TermId                      written_index,
			Facts&                      facts
		) const
		{
			if (facts.forall_facts.empty())
				return;
			SmallVector<Facts::ForallFact, 8> updated;
			for (const Facts::ForallFact& ff: facts.forall_facts)
			{
				bool       reads_region = false;
				const bool only_at_var  = ForallBodyReadsRegionOnlyAtVar(
                    ff.body,
                    ff.owner,
                    ff.var_place,
                    written_region,
                    written_seq,
                    facts,
                    reads_region
                );
				if (!reads_region)
				{
					if (updated.size() < 8)
						updated.push_back(ff);
					continue;
				}
				if (!only_at_var || written_index == InvalidTerm)
					continue;
				// Case 1: written_index is completely outside [lo, hi] / [lo, hi).
				const bool below_lo = ProveStrictLess(written_index, ff.lo, facts);
				const bool above_hi = ff.inclusive ? ProveStrictLess(ff.hi, written_index, facts)
				                                   : ProvesTermLessEqual(ff.hi, written_index, facts);
				if (below_lo || above_hi)
				{
					if (updated.size() < 8)
						updated.push_back(ff);
					continue;
				}
				// Case 2: written_index == ff.lo -> shrink to [lo + 1 .. hi] / [lo + 1 .. hi).
				const bool eq_lo = ProvesTermLessEqual(written_index, ff.lo, facts)
				                && ProvesTermLessEqual(ff.lo, written_index, facts);
				if (eq_lo)
				{
					if (const Term* lo_node = m_terms.Get(ff.lo))
					{
						const VerificationTypeId lo_type = lo_node->type;
						const TermId one = m_terms.Intern(Term{
							TermOperation::Constant,
							InvalidTerm,
							InvalidTerm,
							lo_type,
							function.id,
							PlaceId::Invalid(),
							1,
							false,
						});
						const TermId next_lo = SimplifyAdditiveTerm(m_terms.Intern(Term{
							TermOperation::Add,
							ff.lo,
							one,
							lo_type,
							function.id,
							PlaceId::Invalid(),
							0,
							false,
						}));
						Facts::ForallFact shrunk = ff;
						shrunk.lo                = next_lo;
						if (updated.size() < 8)
							updated.push_back(shrunk);
					}
					continue;
				}
				// Case 3: written_index == ff.hi (inclusive) -> shrink to [lo .. written_index) exclusive!
				if (ff.inclusive && ProvesTermLessEqual(written_index, ff.hi, facts)
				    && ProvesTermLessEqual(ff.hi, written_index, facts))
				{
					Facts::ForallFact shrunk = ff;
					shrunk.hi                = written_index;
					shrunk.inclusive         = false;
					if (updated.size() < 8)
						updated.push_back(shrunk);
					continue;
				}
				// Case 4: interior write (lo < written_index < hi) -> split into [lo..k) and [k+1..hi].
				if (ProveStrictLess(ff.lo, written_index, facts)
				    && (ff.inclusive ? ProveStrictLess(written_index, ff.hi, facts)
				                     : ProveStrictLess(written_index, ff.hi, facts)))
				{
					Facts::ForallFact left_part = ff;
					left_part.hi                = written_index;
					left_part.inclusive         = false;
					if (updated.size() < 8)
						updated.push_back(left_part);
					if (const Term* k_node = m_terms.Get(written_index))
					{
						const VerificationTypeId k_type = k_node->type;
						const TermId one = m_terms.Intern(Term{
							TermOperation::Constant,
							InvalidTerm,
							InvalidTerm,
							k_type,
							function.id,
							PlaceId::Invalid(),
							1,
							false,
						});
						const TermId next_lo = SimplifyAdditiveTerm(m_terms.Intern(Term{
							TermOperation::Add,
							written_index,
							one,
							k_type,
							function.id,
							PlaceId::Invalid(),
							0,
							false,
						}));
						Facts::ForallFact right_part = ff;
						right_part.lo                = next_lo;
						if (updated.size() < 8)
							updated.push_back(right_part);
					}
				}
			}
			facts.forall_facts.ReplaceWith(std::move(updated));
		}

		void IRProver::ProcessInstruction(
			const VerificationFunction&    function,
			const VerificationInstruction& instruction,
			Facts&                         facts,
			bool                           emit
		)
		{
			auto operation_name = [&]() -> const char*
			{
				switch (instruction.operation)
				{
					case VerificationOperation::CheckedAdd: return "+";
					case VerificationOperation::CheckedSubtract: return "-";
					case VerificationOperation::CheckedMultiply: return "*";
					case VerificationOperation::CheckedShiftLeft: return "<<";
					default: return "operation";
				}
			};
			auto augmented_operation_name = [&]() -> const char*
			{
				switch (instruction.operation)
				{
					case VerificationOperation::CheckedAdd:
					case VerificationOperation::WrappingAdd: return "+=";
					case VerificationOperation::CheckedSubtract:
					case VerificationOperation::WrappingSubtract: return "-=";
					case VerificationOperation::CheckedMultiply:
					case VerificationOperation::WrappingMultiply: return "*=";
					case VerificationOperation::Divide: return "/=";
					case VerificationOperation::Remainder: return "%=";
					case VerificationOperation::CheckedShiftLeft:
					case VerificationOperation::WrappingShiftLeft: return "<<=";
					case VerificationOperation::ShiftRight: return ">>=";
					default: return "assignment";
				}
			};
			if (instruction.operation == VerificationOperation::Load && instruction.place)
			{
				facts.live_places.Set(m_terms.Place(function.id, instruction.place), 1);
				return;
			}
			// Vector lane-interval propagation and element-wise safety obligations.
			{
				auto vector_lane_interval = [&](TermId term, const VerificationType* vt) -> Interval
				{
					Interval iv = EvaluateTerm(term, facts);
					if (!iv.known && vt)
					{
						if (vt->kind == VerificationTypeKind::Vector && vt->element)
						{
							if (const VerificationType* elem = Type(vt->element))
								iv = DeclaredInterval(*elem);
						}
						else if (vt->kind == VerificationTypeKind::VectorMask)
						{
							iv = Interval{true, 0, 1};
						}
					}
					return iv;
				};
				if (instruction.operation == VerificationOperation::VectorSplat)
				{
					if (instruction.result && instruction.operand_count >= 1)
					{
						const Interval iv = EvaluateTerm(OperandTerm(function, instruction, 0), facts);
						if (iv.known)
							facts.intervals.Set(m_terms.ForValue(function.id, instruction.result), iv);
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorConstruct)
				{
					if (instruction.result && instruction.operand_count > 0)
					{
						Interval joined = EvaluateTerm(OperandTerm(function, instruction, 0), facts);
						for (std::uint32_t oi = 1; oi < instruction.operand_count && joined.known; ++oi)
							joined = JoinIntervals(
								joined,
								EvaluateTerm(OperandTerm(function, instruction, oi), facts)
							);
						if (joined.known)
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								joined
							);
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorLoad)
				{
					if (instruction.result)
					{
						const VerificationType* vt   = Type(instruction.type);
						const VerificationType* elem =
							(vt && vt->kind == VerificationTypeKind::Vector && vt->element)
								? Type(vt->element)
								: nullptr;
						Interval lane_iv = elem ? DeclaredInterval(*elem) : Interval::Unknown();
						if (instruction.immediate == 0 && instruction.region
						    && InRange(instruction.region, function.regions.size()))
						{
							const VerificationRegion& reg =
								function.regions[instruction.region.value];
							if (reg.has_const_element_range)
							{
								const Int128 rlo = reg.const_element_min_neg
								                     ? -static_cast<Int128>(reg.const_element_min_mag)
								                     : static_cast<Int128>(reg.const_element_min_mag);
								const Int128 rhi = reg.const_element_max_neg
								                     ? -static_cast<Int128>(reg.const_element_max_mag)
								                     : static_cast<Int128>(reg.const_element_max_mag);
								lane_iv = Interval{true, rlo, rhi};
							}
						}
						if (lane_iv.known)
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								lane_iv
							);
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorSaturatingAdd
				    || instruction.operation == VerificationOperation::VectorSaturatingSub
				    || instruction.operation == VerificationOperation::VectorMin
				    || instruction.operation == VerificationOperation::VectorMax
				    || instruction.operation == VerificationOperation::VectorAbsDiff
				    || instruction.operation == VerificationOperation::VectorAvg
				    || instruction.operation == VerificationOperation::VectorZipLo
				    || instruction.operation == VerificationOperation::VectorZipHi
				    || instruction.operation == VerificationOperation::VectorUnzipLo
				    || instruction.operation == VerificationOperation::VectorUnzipHi
				    || instruction.operation == VerificationOperation::VectorShuffle
				    || instruction.operation == VerificationOperation::VectorTableLookup)
				{
					if (instruction.result && instruction.operand_count >= 2)
					{
						const VerificationType* vt   = Type(instruction.type);
						const VerificationType* elem =
							(vt && vt->kind == VerificationTypeKind::Vector && vt->element)
								? Type(vt->element)
								: nullptr;
						if (elem && HasCompactDomain(*elem))
						{
							const TermId   lt = OperandTerm(function, instruction, 0);
							const TermId   rt = OperandTerm(function, instruction, 1);
							const Interval li = vector_lane_interval(lt, Type(lt));
							const Interval ri = vector_lane_interval(rt, Type(rt));
							const Int128   tmin = TypeMinimum(*elem);
							const Int128   tmax = TypeMaximum(*elem);
							auto           clamp = [&](Int128 v)
							{ return std::max(tmin, std::min(tmax, v)); };
							Interval out = DeclaredInterval(*elem);
							if (li.known && ri.known)
							{
								if (instruction.operation == VerificationOperation::VectorSaturatingAdd)
								{
									const auto lo = Add128(li.lower, ri.lower);
									const auto hi = Add128(li.upper, ri.upper);
									if (lo && hi)
										out = Interval{true, clamp(*lo), clamp(*hi)};
								}
								else if (instruction.operation
								         == VerificationOperation::VectorSaturatingSub)
								{
									const auto lo = Sub128(li.lower, ri.upper);
									const auto hi = Sub128(li.upper, ri.lower);
									if (lo && hi)
										out = Interval{true, clamp(*lo), clamp(*hi)};
								}
								else if (instruction.operation == VerificationOperation::VectorMin)
								{
									out = Interval{
										true,
										std::min(li.lower, ri.lower),
										std::min(li.upper, ri.upper),
									};
								}
								else if (instruction.operation == VerificationOperation::VectorMax)
								{
									out = Interval{
										true,
										std::max(li.lower, ri.lower),
										std::max(li.upper, ri.upper),
									};
								}
								else if (instruction.operation
								         == VerificationOperation::VectorAbsDiff)
								{
									const Int128 d1 = li.upper >= ri.lower ? li.upper - ri.lower : 0;
									const Int128 d2 = ri.upper >= li.lower ? ri.upper - li.lower : 0;
									out = Interval{true, 0, clamp(std::max(d1, d2))};
								}
								else if (instruction.operation == VerificationOperation::VectorAvg)
								{
									const Int128 round_add = instruction.immediate ? 1 : 0;
									const auto   lo = Add128(li.lower, ri.lower);
									const auto   hi = Add128(li.upper, ri.upper);
									if (lo && hi)
										out = Interval{
											true,
											clamp((*lo + round_add) / 2),
											clamp((*hi + round_add) / 2),
										};
								}
								else if (instruction.operation
								         == VerificationOperation::VectorTableLookup)
								{
									out = JoinIntervals(li, Interval::Exact(0));
								}
								else
								{
									out = JoinIntervals(li, ri);
								}
							}
							if (out.known)
								facts.intervals.Set(
									m_terms.ForValue(function.id, instruction.result),
									out
								);
						}
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorAbs
				    || instruction.operation == VerificationOperation::VectorWidenLo
				    || instruction.operation == VerificationOperation::VectorWidenHi
				    || instruction.operation == VerificationOperation::VectorShiftLanesLeft
				    || instruction.operation == VerificationOperation::VectorShiftLanesRight)
				{
					if (instruction.result && instruction.operand_count >= 1)
					{
						const VerificationType* vt   = Type(instruction.type);
						const VerificationType* elem =
							(vt && vt->kind == VerificationTypeKind::Vector && vt->element)
								? Type(vt->element)
								: nullptr;
						if (elem && HasCompactDomain(*elem))
						{
							const TermId   st = OperandTerm(function, instruction, 0);
							const Interval si = vector_lane_interval(st, Type(st));
							Interval       out = DeclaredInterval(*elem);
							if (si.known)
							{
								if (instruction.operation == VerificationOperation::VectorWidenLo
								    || instruction.operation
								           == VerificationOperation::VectorWidenHi)
								{
									out = si;
								}
								else if (instruction.operation == VerificationOperation::VectorAbs)
								{
									const Int128 tmin = TypeMinimum(*elem);
									if (si.lower > tmin)
									{
										const Int128 a1 = si.lower < 0 ? -si.lower : si.lower;
										const Int128 a2 = si.upper < 0 ? -si.upper : si.upper;
										const Int128 lo =
											(si.lower <= 0 && si.upper >= 0) ? 0 : std::min(a1, a2);
										out = Interval{true, lo, std::max(a1, a2)};
									}
								}
								else
								{
									out = JoinIntervals(si, Interval::Exact(0));
								}
							}
							if (out.known)
								facts.intervals.Set(
									m_terms.ForValue(function.id, instruction.result),
									out
								);
						}
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorCast)
				{
					const VerificationType* dst_vt = Type(instruction.type);
					const VerificationType* dst_el =
						(dst_vt && dst_vt->kind == VerificationTypeKind::Vector && dst_vt->element)
							? Type(dst_vt->element)
							: nullptr;
					if (dst_el && HasCompactDomain(*dst_el) && instruction.operand_count >= 1)
					{
						const TermId            src_t  = OperandTerm(function, instruction, 0);
						const VerificationType* src_vt = Type(src_t);
						const Interval          src_iv = vector_lane_interval(src_t, src_vt);
						const bool              src_is_int =
							src_vt && src_vt->kind == VerificationTypeKind::Vector && src_vt->element
							&& Type(src_vt->element) && HasCompactDomain(*Type(src_vt->element));
						const bool              src_is_float =
							src_vt && src_vt->kind == VerificationTypeKind::Vector && src_vt->element
							&& Type(src_vt->element)
							&& Type(src_vt->element)->kind == VerificationTypeKind::Float;
						if (src_is_float)
						{
							if (emit)
							{
								ProofWitness pw;
								pw.rule_name = "vector_float_to_int";
								Obligation(
									VerificationObligationKind::FloatToIntFits,
									instruction.origin,
									false,
									"cannot establish that float-to-integer `vcast` fits destination "
									"lanes without poison",
									"float-to-integer vector casts require proved finite in-range "
									"lane bounds even inside `wrapping { ... }`",
									{},
									std::move(pw)
								);
							}
						}
						else if (src_is_int && !instruction.in_wrapping)
						{
							const bool fits = src_iv.known && FitsType(src_iv.lower, *dst_el)
							               && FitsType(src_iv.upper, *dst_el);
							if (emit)
							{
								ProofWitness pw;
								if (fits)
								{
									pw.kind             = ProofWitnessKind::IntervalArithmetic;
									pw.operation        = VerificationOperation::Convert;
									pw.lhs              = KernelInterval{src_iv.lower, src_iv.upper};
									pw.target_bit_width = dst_el->bit_width;
									pw.target_is_signed = dst_el->is_signed;
								}
								else
								{
									pw.rule_name = "vector_cast";
								}
								Obligation(
									VerificationObligationKind::ConversionPreservesValue,
									instruction.origin,
									fits,
									"cannot establish that `vcast` preserves every lane value",
									"widen first, establish tighter lane bounds, or use `wrapping { "
									"... }`",
									{},
									std::move(pw)
								);
							}
						}
						if (instruction.result)
						{
							Interval out = DeclaredInterval(*dst_el);
							if (src_is_int && src_iv.known && FitsType(src_iv.lower, *dst_el)
							    && FitsType(src_iv.upper, *dst_el))
								out = src_iv;
							if (out.known)
								facts.intervals.Set(
									m_terms.ForValue(function.id, instruction.result),
									out
								);
						}
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorNarrowSat
				    || instruction.operation == VerificationOperation::VectorNarrowTrunc
				    || instruction.operation == VerificationOperation::VectorBitcast)
				{
					if (instruction.result)
					{
						const VerificationType* dst_vt = Type(instruction.type);
						const VerificationType* dst_el =
							(dst_vt && dst_vt->kind == VerificationTypeKind::Vector
							 && dst_vt->element)
								? Type(dst_vt->element)
								: nullptr;
						if (dst_el && HasCompactDomain(*dst_el))
						{
							Interval out = DeclaredInterval(*dst_el);
							if (instruction.operation == VerificationOperation::VectorNarrowSat
							    && instruction.operand_count >= 2)
							{
								const Interval a = vector_lane_interval(
									OperandTerm(function, instruction, 0),
									Type(OperandTerm(function, instruction, 0))
								);
								const Interval b = vector_lane_interval(
									OperandTerm(function, instruction, 1),
									Type(OperandTerm(function, instruction, 1))
								);
								const Interval j = JoinIntervals(a, b);
								if (j.known)
								{
									const Int128 tmin = TypeMinimum(*dst_el);
									const Int128 tmax = TypeMaximum(*dst_el);
									out = Interval{
										true,
										std::max(tmin, std::min(tmax, j.lower)),
										std::max(tmin, std::min(tmax, j.upper)),
									};
								}
							}
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								out
							);
						}
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorSelect)
				{
					if (instruction.result && instruction.operand_count >= 3)
					{
						const TermId   at = OperandTerm(function, instruction, 1);
						const TermId   bt = OperandTerm(function, instruction, 2);
						const Interval j =
							JoinIntervals(vector_lane_interval(at, Type(at)), vector_lane_interval(bt, Type(bt)));
						if (j.known)
							facts.intervals.Set(m_terms.ForValue(function.id, instruction.result), j);
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorMoveMask)
				{
					if (instruction.result && instruction.operand_count >= 1)
					{
						const VerificationType* mt    = Type(OperandTerm(function, instruction, 0));
						const std::uint64_t     lanes = mt ? mt->array_length : 64;
						const Int128            hi =
							lanes >= 64 ? static_cast<Int128>(std::numeric_limits<std::uint64_t>::max())
							            : static_cast<Int128>((std::uint64_t{1} << lanes) - 1);
						facts.intervals.Set(
							m_terms.ForValue(function.id, instruction.result),
							Interval{true, 0, hi}
						);
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorAny
				    || instruction.operation == VerificationOperation::VectorAll)
				{
					if (instruction.result)
						facts.intervals.Set(
							m_terms.ForValue(function.id, instruction.result),
							Interval{true, 0, 1}
						);
					return;
				}
				if (instruction.operation == VerificationOperation::VectorHorizontalSumWide)
				{
					if (instruction.result && instruction.operand_count >= 1)
					{
						const TermId            vt_term = OperandTerm(function, instruction, 0);
						const VerificationType* vt      = Type(vt_term);
						const Interval          lane_iv = vector_lane_interval(vt_term, vt);
						if (vt && lane_iv.known)
						{
							const auto lo = Mul128(lane_iv.lower, static_cast<Int128>(vt->array_length));
							const auto hi = Mul128(lane_iv.upper, static_cast<Int128>(vt->array_length));
							const VerificationType* rt = Type(instruction.type);
							if (lo && hi && rt && FitsType(*lo, *rt) && FitsType(*hi, *rt))
								facts.intervals.Set(
									m_terms.ForValue(function.id, instruction.result),
									Interval{true, *lo, *hi}
								);
						}
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorHorizontalMin
				    || instruction.operation == VerificationOperation::VectorHorizontalMax
				    || instruction.operation == VerificationOperation::VectorHorizontalSum)
				{
					if (instruction.result && instruction.operand_count >= 1)
					{
						const TermId            vt_term = OperandTerm(function, instruction, 0);
						const VerificationType* vt      = Type(vt_term);
						const VerificationType* rt      = Type(instruction.type);
						if (rt && HasCompactDomain(*rt))
						{
							Interval out = DeclaredInterval(*rt);
							if (instruction.operation != VerificationOperation::VectorHorizontalSum)
							{
								const Interval li = vector_lane_interval(vt_term, vt);
								if (li.known)
									out = li;
							}
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								out
							);
						}
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorSad)
				{
					if (instruction.result && instruction.operand_count >= 2)
					{
						const TermId            at = OperandTerm(function, instruction, 0);
						const TermId            bt = OperandTerm(function, instruction, 1);
						const VerificationType* vt = Type(at);
						const std::uint64_t     lanes = vt ? vt->array_length : 64;
						const Interval          ai    = vector_lane_interval(at, vt);
						const Interval          bi    = vector_lane_interval(bt, Type(bt));
						Int128                  max_d = 255;
						if (ai.known && bi.known)
						{
							const Int128 d1 = ai.upper >= bi.lower ? ai.upper - bi.lower : 0;
							const Int128 d2 = bi.upper >= ai.lower ? bi.upper - ai.lower : 0;
							max_d           = std::min<Int128>(255, std::max(d1, d2));
						}
						facts.intervals.Set(
							m_terms.ForValue(function.id, instruction.result),
							Interval{true, 0, static_cast<Int128>(lanes) * max_d}
						);
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorDot)
				{
					if (instruction.result)
					{
						const VerificationType* dst_vt = Type(instruction.type);
						const VerificationType* dst_el =
							(dst_vt && dst_vt->kind == VerificationTypeKind::Vector
							 && dst_vt->element)
								? Type(dst_vt->element)
								: nullptr;
						if (dst_el && HasCompactDomain(*dst_el))
						{
							Interval out = DeclaredInterval(*dst_el);
							if (instruction.immediate == 2)
							{
								// vdot_u8_u8: 4 * 255 * 255 = 260100
								out = Interval{true, 0, 260100};
							}
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								out
							);
						}
					}
					return;
				}
				if (instruction.operation == VerificationOperation::VectorExtract
				    || instruction.operation == VerificationOperation::VectorInsert)
				{
					const TermId            vec_term = OperandTerm(function, instruction, 0);
					const TermId            idx_term = OperandTerm(function, instruction, 1);
					const VerificationType* vec_type = Type(vec_term);
					const Interval          idx_iv   = EvaluateTerm(idx_term, facts);
					const std::uint64_t     lanes    = vec_type ? vec_type->array_length : 0;
					bool proved = lanes > 0 && idx_iv.known && idx_iv.lower >= 0
					           && idx_iv.upper < static_cast<Int128>(lanes);
					if (emit)
					{
						SmtFallbackOutcome smt_out;
						if (!proved && lanes > 0)
							smt_out = RunSmtFallback(
								VerificationObligationKind::IndexInBounds,
								facts,
								[&](SmtQuery&                               q,
								    const std::function<SmtExprId(TermId)>& tr_val,
								    const std::function<SmtExprId(TermId)>&) -> SmtExprId
								{
									const SmtExprId idx = tr_val(idx_term);
									if (idx == kInvalidSmtExpr)
										return kInvalidSmtExpr;
									return q.Binary(
										SmtExprKind::And,
										q.Binary(SmtExprKind::Ge, idx, q.IntConst(0)),
										q.Binary(
											SmtExprKind::Lt,
											idx,
											q.IntConst(static_cast<SmtInt128>(lanes))
										)
									);
								}
							);
						proved = proved || smt_out.proved;
						ProofWitness pw;
						if (AttachSmtProof(pw, smt_out))
						{
						}
						else if (lanes > 0 && idx_iv.known && idx_iv.lower >= 0
						         && idx_iv.upper < static_cast<Int128>(lanes))
						{
							pw.kind    = ProofWitnessKind::IntervalArithmetic;
							pw.lhs     = KernelInterval{idx_iv.lower, idx_iv.upper};
							pw.has_rhs = true;
							pw.rhs     = KernelInterval{
                                static_cast<Int128>(lanes),
                                static_cast<Int128>(lanes)
                            };
						}
						else
						{
							pw.rule_name = "vector_lane_bounds";
						}
						Obligation(
							VerificationObligationKind::IndexInBounds,
							instruction.origin,
							proved,
							"cannot establish that vector lane index is within bounds",
							"lane index must satisfy `0 <= index < " + std::to_string(lanes) + "`",
							std::move(smt_out.counterexample),
							std::move(pw)
						);
					}
					if (instruction.result)
					{
						Interval lane_iv = vector_lane_interval(vec_term, vec_type);
						if (instruction.operation == VerificationOperation::VectorInsert
						    && instruction.operand_count >= 3)
							lane_iv = JoinIntervals(
								lane_iv,
								EvaluateTerm(OperandTerm(function, instruction, 2), facts)
							);
						if (lane_iv.known)
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								lane_iv
							);
					}
					return;
				}
				const VerificationType* inst_type = Type(instruction.type);
				if (inst_type && inst_type->kind == VerificationTypeKind::Vector && inst_type->element)
				{
					const VerificationType* elem_type = Type(inst_type->element);
					const bool is_vec_arith =
						instruction.operation == VerificationOperation::CheckedAdd
						|| instruction.operation == VerificationOperation::CheckedSubtract
						|| instruction.operation == VerificationOperation::CheckedMultiply
						|| instruction.operation == VerificationOperation::CheckedShiftLeft
						|| instruction.operation == VerificationOperation::WrappingAdd
						|| instruction.operation == VerificationOperation::WrappingSubtract
						|| instruction.operation == VerificationOperation::WrappingMultiply
						|| instruction.operation == VerificationOperation::WrappingShiftLeft
						|| instruction.operation == VerificationOperation::ShiftRight
						|| instruction.operation == VerificationOperation::BitAnd
						|| instruction.operation == VerificationOperation::BitOr
						|| instruction.operation == VerificationOperation::BitXor;
					if (elem_type && is_vec_arith)
					{
						const TermId   lt    = OperandTerm(function, instruction, 0);
						const TermId   rt    = OperandTerm(function, instruction, 1);
						const Interval l_iv  = vector_lane_interval(lt, Type(lt));
						const Interval r_iv  = vector_lane_interval(rt, Type(rt));
						const bool     is_shift =
							instruction.operation == VerificationOperation::CheckedShiftLeft
							|| instruction.operation == VerificationOperation::WrappingShiftLeft
							|| instruction.operation == VerificationOperation::ShiftRight;
						bool shift_ok = !is_shift;
						if (is_shift)
						{
							shift_ok = r_iv.known && r_iv.lower >= 0
							        && r_iv.upper < static_cast<Int128>(elem_type->bit_width);
							if (emit)
							{
								ProofWitness pw;
								if (shift_ok && r_iv.known)
								{
									pw.kind = ProofWitnessKind::IntervalArithmetic;
									pw.lhs  = KernelInterval{r_iv.lower, r_iv.upper};
									pw.target_bit_width = elem_type->bit_width;
								}
								else
								{
									pw.rule_name = "vector_shift_count";
								}
								Obligation(
									VerificationObligationKind::ShiftCountInRange,
									instruction.origin,
									shift_ok,
									"cannot establish that vector shift count is smaller than lane "
									"width",
									"shift count must satisfy `0 <= count < "
										+ std::to_string(elem_type->bit_width) + "`",
									{},
									std::move(pw)
								);
							}
						}
						const bool is_checked =
							instruction.operation == VerificationOperation::CheckedAdd
							|| instruction.operation == VerificationOperation::CheckedSubtract
							|| instruction.operation == VerificationOperation::CheckedMultiply
							|| instruction.operation == VerificationOperation::CheckedShiftLeft;
						if (is_checked)
						{
							const bool fits = !shift_ok
							               || BinaryResultFits(
												  instruction.operation,
												  *elem_type,
												  l_iv,
												  r_iv
											  );
							if (emit)
							{
								ProofWitness pw;
								if (fits && shift_ok && l_iv.known && r_iv.known)
								{
									pw.kind             = ProofWitnessKind::IntervalArithmetic;
									pw.operation        = instruction.operation;
									pw.lhs              = KernelInterval{l_iv.lower, l_iv.upper};
									pw.rhs              = KernelInterval{r_iv.lower, r_iv.upper};
									pw.has_rhs          = true;
									pw.target_bit_width = elem_type->bit_width;
									pw.target_is_signed = elem_type->is_signed;
								}
								else
								{
									pw.rule_name = "vector_lane_arithmetic";
								}
								Obligation(
									VerificationObligationKind::ArithmeticFits,
									instruction.origin,
									fits,
									"cannot establish that vector `"
										+ std::string(operation_name()) + "` does not overflow",
									"establish lane bounds, use saturating `vadd_sat`/`vsub_sat`, "
									"or wrap in `wrapping { ... }`",
									{},
									std::move(pw)
								);
							}
						}
						// Propagate tight lane bounds when computable.
						Interval out_iv = DeclaredInterval(*elem_type);
						if (l_iv.known && r_iv.known)
						{
							if (instruction.operation == VerificationOperation::CheckedAdd)
							{
								const auto lo = Add128(l_iv.lower, r_iv.lower);
								const auto hi = Add128(l_iv.upper, r_iv.upper);
								if (lo && hi && FitsType(*lo, *elem_type) && FitsType(*hi, *elem_type))
									out_iv = Interval{true, *lo, *hi};
							}
							else if (instruction.operation == VerificationOperation::CheckedSubtract)
							{
								const auto lo = Sub128(l_iv.lower, r_iv.upper);
								const auto hi = Sub128(l_iv.upper, r_iv.lower);
								if (lo && hi && FitsType(*lo, *elem_type) && FitsType(*hi, *elem_type))
									out_iv = Interval{true, *lo, *hi};
							}
							else if (instruction.operation == VerificationOperation::CheckedMultiply)
							{
								const Int128 a[2] = {l_iv.lower, l_iv.upper};
								const Int128 b[2] = {r_iv.lower, r_iv.upper};
								bool         ok   = true;
								Int128       lo   = 0;
								Int128       hi   = 0;
								for (int i = 0; i < 2 && ok; ++i)
									for (int j = 0; j < 2 && ok; ++j)
									{
										const auto p = Mul128(a[i], b[j]);
										if (!p || !FitsType(*p, *elem_type))
											ok = false;
										else if (i == 0 && j == 0)
											lo = hi = *p;
										else
										{
											lo = std::min(lo, *p);
											hi = std::max(hi, *p);
										}
									}
								if (ok)
									out_iv = Interval{true, lo, hi};
							}
							else if (instruction.operation == VerificationOperation::BitAnd
							         && !elem_type->is_signed && l_iv.lower >= 0
							         && r_iv.lower >= 0)
							{
								out_iv = Interval{true, 0, std::min(l_iv.upper, r_iv.upper)};
							}
							else if (instruction.operation == VerificationOperation::ShiftRight
							         && !elem_type->is_signed && l_iv.lower >= 0
							         && r_iv.lower >= 0
							         && r_iv.upper < static_cast<Int128>(elem_type->bit_width)
							         && r_iv.upper < 128)
							{
								const unsigned lo_s = static_cast<unsigned>(r_iv.lower);
								const unsigned hi_s = static_cast<unsigned>(r_iv.upper);
								out_iv = Interval{
									true,
									static_cast<Int128>(static_cast<UInt128>(l_iv.lower) >> hi_s),
									static_cast<Int128>(static_cast<UInt128>(l_iv.upper) >> lo_s),
								};
							}
							else if (instruction.operation == VerificationOperation::CheckedShiftLeft
							         && !elem_type->is_signed && l_iv.lower >= 0
							         && r_iv.lower >= 0
							         && r_iv.upper < static_cast<Int128>(elem_type->bit_width)
							         && r_iv.upper < 127)
							{
								const unsigned lo_s = static_cast<unsigned>(r_iv.lower);
								const unsigned hi_s = static_cast<unsigned>(r_iv.upper);
								const auto hi = Mul128(
									l_iv.upper,
									static_cast<Int128>(UInt128{1} << hi_s)
								);
								if (hi && FitsType(*hi, *elem_type))
									out_iv = Interval{
										true,
										static_cast<Int128>(
											static_cast<UInt128>(l_iv.lower) << lo_s
										),
										*hi,
									};
							}
						}
						if (instruction.result && out_iv.known)
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								out_iv
							);
						return;
					}
					if (elem_type
					    && (instruction.operation == VerificationOperation::CheckedNegate
					        || instruction.operation == VerificationOperation::WrappingNegate
					        || instruction.operation == VerificationOperation::BitNot))
					{
						const TermId   op_t  = OperandTerm(function, instruction, 0);
						const Interval op_iv = vector_lane_interval(op_t, Type(op_t));
						Interval       out_iv = DeclaredInterval(*elem_type);
						if (instruction.operation == VerificationOperation::CheckedNegate)
						{
							bool fits = false;
							if (op_iv.known)
							{
								const auto lo = Neg128(op_iv.upper);
								const auto hi = Neg128(op_iv.lower);
								if (lo && hi && FitsType(*lo, *elem_type)
								    && FitsType(*hi, *elem_type))
								{
									fits   = true;
									out_iv = Interval{true, *lo, *hi};
								}
							}
							if (emit)
							{
								ProofWitness pw;
								if (fits && op_iv.known)
								{
									pw.kind             = ProofWitnessKind::IntervalArithmetic;
									pw.operation        = VerificationOperation::CheckedNegate;
									pw.lhs              = KernelInterval{op_iv.lower, op_iv.upper};
									pw.target_bit_width = elem_type->bit_width;
									pw.target_is_signed = elem_type->is_signed;
								}
								else
								{
									pw.rule_name = "vector_lane_negate";
								}
								Obligation(
									VerificationObligationKind::ArithmeticFits,
									instruction.origin,
									fits,
									"cannot establish that vector unary `-` does not overflow",
									"exclude signed minimum value or wrap in `wrapping { ... }`",
									{},
									std::move(pw)
								);
							}
						}
						if (instruction.result && out_iv.known)
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								out_iv
							);
						return;
					}
				}
			}
			if (instruction.operation == VerificationOperation::CheckedAdd
			    || instruction.operation == VerificationOperation::CheckedSubtract
			    || instruction.operation == VerificationOperation::CheckedMultiply
			    || instruction.operation == VerificationOperation::CheckedShiftLeft)
			{
				const TermId            left_term  = OperandTerm(function, instruction, 0);
				const TermId            right_term = OperandTerm(function, instruction, 1);
				const VerificationType* type       = Type(instruction.type);
				const Interval          left_iv    = EvaluateTerm(left_term, facts);
				const Interval          amount     = EvaluateTerm(right_term, facts);
				bool                    shift_count_proved = true;
				if (instruction.operation == VerificationOperation::CheckedShiftLeft)
				{
					shift_count_proved = type && amount.known && amount.lower >= 0
					                  && amount.upper < static_cast<Int128>(type->bit_width);
					if (emit)
					{
						SmtFallbackOutcome shift_smt;
						if (!shift_count_proved && type)
						{
							const Int128 bw = static_cast<Int128>(type->bit_width);
							shift_smt       = RunSmtFallback(
                                VerificationObligationKind::ShiftCountInRange,
                                facts,
                                [&](SmtQuery&                               q,
                                    const std::function<SmtExprId(TermId)>& tr_val,
                                    const std::function<SmtExprId(TermId)>&) -> SmtExprId
                                {
                                    const SmtExprId s = tr_val(right_term);
                                    if (s == kInvalidSmtExpr)
                                        return kInvalidSmtExpr;
                                    return q.Binary(
                                        SmtExprKind::And,
                                        q.Binary(SmtExprKind::Ge, s, q.IntConst(0)),
                                        q.Binary(SmtExprKind::Lt, s, q.IntConst(bw))
                                    );
                                }
                            );
						}
						shift_count_proved = shift_count_proved || shift_smt.proved;
						ProofWitness spw;
						if (AttachSmtProof(spw, shift_smt))
						{
						}
						else if (type && amount.known && amount.lower >= 0
						         && amount.upper < static_cast<Int128>(type->bit_width))
						{
							spw.kind             = ProofWitnessKind::IntervalArithmetic;
							spw.lhs              = KernelInterval{amount.lower, amount.upper};
							spw.target_bit_width = type->bit_width;
						}
						else
						{
							spw.rule_name = "shift_domain";
						}
						Obligation(
							VerificationObligationKind::ShiftCountInRange,
							ValueOrigin(
								function,
								function.operands[instruction.first_operand + 1]
							),
							shift_count_proved,
							instruction.is_augmented_assignment
								? "cannot establish that augmented-assignment shift count is "
								  "below the target width"
								: "cannot establish that shift count is below the left operand "
								  "width",
							{},
							std::move(shift_smt.counterexample),
							std::move(spw)
						);
						if (!shift_count_proved)
						{
							// Shift count already failed; skip emitting a cascading overflow
							// diagnostic (and do NOT record a bogus proved ArithmeticFits cert!).
							return;
						}
					}
				}
				const bool shift_defined = shift_count_proved;
				bool relational_subtraction = false;
				if (instruction.operation == VerificationOperation::CheckedSubtract && type)
				{
					if (!type->is_signed)
						relational_subtraction = ProvesTermLessEqual(right_term, left_term, facts);
					else if (left_iv.known && amount.known)
					{
						if (ProvesTermLessEqual(right_term, left_term, facts))
						{
							const auto hi = Sub128(left_iv.upper, amount.lower);
							relational_subtraction = hi && FitsType(*hi, *type);
						}
						else if (ProvesTermLessEqual(left_term, right_term, facts))
						{
							const auto lo = Sub128(left_iv.lower, amount.upper);
							relational_subtraction = lo && FitsType(*lo, *type);
						}
					}
				}
				bool   relational_successor    = false;
				TermId relational_upper        = InvalidTerm;
				TermId relational_strict_upper = InvalidTerm;
				Int128 relational_upper_value  = kInt128Max;
				SmallVector<TermId, 8> relational_bounds;
				SmallVector<TermId, 8> relational_strict_bounds;
				if (instruction.operation == VerificationOperation::CheckedAdd && type)
				{
					const auto min_sum = (left_iv.known && amount.known)
					                       ? Add128(left_iv.lower, amount.lower)
					                       : std::nullopt;
					const bool lower_fits = !type->is_signed
					                     || (min_sum && FitsType(*min_sum, *type));
					if (lower_fits)
					{
					auto reachable_upper_bounds = [&](TermId operand)
					{
						SmallVector<TermId, 64> pending;
						SmallVector<TermId, 64> reachable;
						pending.push_back(CanonicalAlias(operand, facts));
						while (!pending.empty() && reachable.size() < 64)
						{
							const TermId current = CanonicalAlias(pending.back(), facts);
							pending.pop_back();
							if (std::find(reachable.begin(), reachable.end(), current)
							    != reachable.end())
								continue;
							reachable.push_back(current);
							for (auto it = std::lower_bound(
									 facts.less_equal.begin(),
									 facts.less_equal.end(),
									 std::pair<TermId, TermId>{current, InvalidTerm}
								 );
							     it != facts.less_equal.end() && it->first == current;
							     ++it)
								pending.push_back(CanonicalAlias(it->second, facts));
							for (auto it = std::lower_bound(
									 facts.less_than.begin(),
									 facts.less_than.end(),
									 std::pair<TermId, TermId>{current, InvalidTerm}
								 );
							     it != facts.less_than.end() && it->first == current;
							     ++it)
								pending.push_back(CanonicalAlias(it->second, facts));
						}
						return reachable;
					};
					const SmallVector<TermId, 64> left_reachable =
						reachable_upper_bounds(left_term);
					const SmallVector<TermId, 64> right_reachable =
						reachable_upper_bounds(right_term);
					ProofQueryCache try_cache    = BeginProofQuery(facts);
					const TermId    canon_left   = CanonicalAlias(left_term, facts);
					const TermId    canon_right  = CanonicalAlias(right_term, facts);
					const bool      left_atomic  = m_terms.IsAtomicForAffine(canon_left);
					const bool      right_atomic = m_terms.IsAtomicForAffine(canon_right);
					auto try_bound = [&](TermId                         operand,
					                     TermId                         canon_op,
					                     bool                           op_atomic,
					                     TermId                         other,
					                     const SmallVector<TermId, 64>& reachable,
					                     const auto&                    relation,
					                     bool                           strict)
					{
						const TermId canon_rf = CanonicalAlias(relation.first, facts);
						if (std::find(reachable.begin(), reachable.end(), canon_rf)
						    == reachable.end())
						{
							if (op_atomic && m_terms.IsAtomicForAffine(canon_rf))
								return;
							const auto& af_op = GetTermAffine(canon_op, facts, try_cache);
							const auto& af_rf = GetTermAffine(canon_rf, facts, try_cache);
							if (!af_op.expr.valid || !af_rf.expr.valid
							    || af_op.coeff_hash != af_rf.coeff_hash
							    || af_op.expr.coefficients.size() != af_rf.expr.coefficients.size()
							    || !std::equal(
									   af_op.expr.coefficients.begin(),
									   af_op.expr.coefficients.end(),
									   af_rf.expr.coefficients.begin()
								   )
							    || !WideSignedLessEqual(af_op.expr.constant, af_rf.expr.constant))
								return;
						}
						TermId selected_bound = InvalidTerm;
						Int128 selected_upper = kInt128Max;
						auto   consider_bound = [&](TermId bound)
						{
							AffineExpression inclusive;
							if (!AddAffineTermCached(inclusive, other, 1, facts, try_cache)
							    || !AddAffineTermCached(inclusive, bound, 1, facts, try_cache))
								return;
							if (strict
							    && !AddWideSigned(
									inclusive.constant,
									WideSigned{WideUnsigned::From(1), true}
								))
								return;
							const Interval upper =
								EvaluateAffineExpression(inclusive, facts, try_cache);
							if (!upper.known || !FitsType(upper.upper, *type)
							    || (selected_bound != InvalidTerm && upper.upper >= selected_upper))
								return;
							selected_bound = bound;
							selected_upper = upper.upper;
						};
						consider_bound(relation.second);
						const auto first_equality = std::lower_bound(
							facts.less_equal.begin(),
							facts.less_equal.end(),
							std::pair<TermId, TermId>{relation.second, InvalidTerm}
						);
						for (auto equality = first_equality; equality != facts.less_equal.end()
						                                     && equality->first == relation.second;
						     ++equality)
						{
							const std::pair<TermId, TermId> reverse{
								equality->second,
								equality->first,
							};
							if (std::binary_search(
									facts.less_equal.begin(),
									facts.less_equal.end(),
									reverse
								))
								consider_bound(equality->second);
						}
						if (selected_bound == InvalidTerm)
							return;
						TermId sum = m_terms.Intern(
							Term{
								TermOperation::Add,
								other,
								selected_bound,
								instruction.type,
								function.id,
								PlaceId::Invalid(),
								0,
								false,
							}
						);
						{
							AffineExpression simplified;
							if (AddAffineTermCached(simplified, sum, 1, facts, try_cache)
							    && simplified.valid
							    && simplified.constant.magnitude.IsZero()
							    && simplified.coefficients.size() == 1
							    && simplified.coefficients[0].coefficient == 1)
								sum = CanonicalAlias(simplified.coefficients[0].term, facts);
						}
						relational_upper        = sum;
						relational_strict_upper = InvalidTerm;
						if (strict)
						{
							const TermId one = m_terms.Intern(
								Term{
									TermOperation::Constant,
									InvalidTerm,
									InvalidTerm,
									instruction.type,
									function.id,
									PlaceId::Invalid(),
									1,
									false,
								}
							);
							relational_strict_upper = sum;
							relational_upper        = m_terms.Intern(
                                Term{
                                    TermOperation::Subtract,
                                    sum,
                                    one,
                                    instruction.type,
                                    function.id,
                                    PlaceId::Invalid(),
                                    0,
                                    false,
                                }
                            );
						}
						if (relational_bounds.size() < 8
						    || std::binary_search(
								relational_bounds.begin(),
								relational_bounds.end(),
								relational_upper
							))
							InsertSortedUnique(relational_bounds, relational_upper);
						if (relational_strict_upper != InvalidTerm
						    && (relational_strict_bounds.size() < 8
						        || std::binary_search(
									relational_strict_bounds.begin(),
									relational_strict_bounds.end(),
									relational_strict_upper
								)))
							InsertSortedUnique(relational_strict_bounds, relational_strict_upper);
						if (!relational_successor || selected_upper < relational_upper_value)
							relational_upper_value = selected_upper;
						relational_successor = relational_upper != InvalidTerm;
						(void)operand;
					};
					for (const auto& relation: facts.less_than)
					{
						try_bound(left_term, canon_left, left_atomic, right_term, left_reachable, relation, true);
						try_bound(right_term, canon_right, right_atomic, left_term, right_reachable, relation, true);
					}
					for (const auto& relation: facts.less_equal)
					{
						try_bound(left_term, canon_left, left_atomic, right_term, left_reachable, relation, false);
						try_bound(right_term, canon_right, right_atomic, left_term, right_reachable, relation, false);
					}
					}
				}
				bool proved =
					shift_defined && type
					&& (relational_subtraction || relational_successor
					    || BinaryResultFits(instruction.operation, *type, left_iv, amount));
				TermId exact_sum_eq = InvalidTerm;
				if (!proved && type && instruction.operation == VerificationOperation::CheckedAdd)
				{
					const TermId sum_term = m_terms.Intern(Term{
						TermOperation::Add,
						CanonicalAlias(left_term, facts),
						CanonicalAlias(right_term, facts),
						instruction.type,
						function.id,
						PlaceId::Invalid(),
						0,
						false,
					});
					ProofQueryCache sum_cache = BeginProofQuery(facts);
					for (const auto& rel: facts.less_equal)
					{
						const AffineExpression diff = NormalizeAffineWithEqualitiesCached(
							sum_term,
							rel.first,
							facts,
							sum_cache
						);
						if (!diff.valid || !diff.coefficients.empty()
						    || (!diff.constant.negative && !diff.constant.magnitude.IsZero()))
							continue;
						const Interval rhs_iv = EvaluateTerm(rel.second, facts, sum_cache);
						bool           rhs_fits =
							rhs_iv.known && FitsType(rhs_iv.lower, *type)
							&& FitsType(rhs_iv.upper, *type);
						if (!rhs_fits && HasCompactDomain(*type))
						{
							const Term* rhs_node = m_terms.Get(rel.second);
							if (rhs_node)
							{
								const Int128 type_max = TypeMaximum(*type);
								const bool   min_ok =
									!type->is_signed
									|| (rhs_iv.known && rhs_iv.lower >= TypeMinimum(*type));
								if (min_ok && type_max >= 0 && FitsNonnegativeU64(type_max))
								{
									const TermId max_term = m_terms.Intern(Term{
										TermOperation::Constant,
										InvalidTerm,
										InvalidTerm,
										rhs_node->type,
										function.id,
										PlaceId::Invalid(),
										static_cast<std::uint64_t>(type_max),
										false,
									});
									if (ProvesTermLessEqual(rel.second, max_term, facts, sum_cache))
										rhs_fits = true;
								}
							}
						}
						if (rhs_fits)
						{
							const bool symmetric_eq =
								diff.constant.magnitude.IsZero()
								&& std::binary_search(
									   facts.less_equal.begin(),
									   facts.less_equal.end(),
									   std::pair<TermId, TermId>{rel.second, rel.first}
								   );
							bool lower_ok = !type->is_signed;
							if (!lower_ok)
							{
								if (left_iv.known && amount.known)
								{
									const auto min_sum = Add128(left_iv.lower, amount.lower);
									if (min_sum && *min_sum >= TypeMinimum(*type))
										lower_ok = true;
								}
								if (!lower_ok && symmetric_eq && rhs_iv.known
								    && rhs_iv.lower >= TypeMinimum(*type))
									lower_ok = true;
							}
							if (!lower_ok)
								continue;
							proved = true;
							if (diff.constant.magnitude.IsZero())
							{
								if (symmetric_eq && m_terms.IsStableExpression(rel.second))
									exact_sum_eq = rel.second;
								else if (m_terms.IsStableExpression(rel.first))
									exact_sum_eq = rel.first;
							}
							if (instruction.result)
							{
								const TermId res = m_terms.ForValue(function.id, instruction.result);
								InsertSortedUnique(
									facts.less_equal,
									std::pair<TermId, TermId>{res, rel.second}
								);
								if (exact_sum_eq != InvalidTerm)
								{
									InsertSortedUnique(
										facts.less_equal,
										std::pair<TermId, TermId>{res, exact_sum_eq}
									);
									InsertSortedUnique(
										facts.less_equal,
										std::pair<TermId, TermId>{exact_sum_eq, res}
									);
								}
								if (rhs_iv.known)
								{
									Int128 lo = TypeMinimum(*type);
									if (symmetric_eq && rhs_iv.lower > lo)
										lo = rhs_iv.lower;
									else if (left_iv.known && amount.known)
									{
										if (const auto min_sum = Add128(left_iv.lower, amount.lower);
										    min_sum && *min_sum > lo)
											lo = *min_sum;
									}
									const Int128 hi = std::min(TypeMaximum(*type), rhs_iv.upper);
									if (lo <= hi)
									{
										Interval bound{true, lo, hi};
										if (const Interval* prev = facts.intervals.Get(res);
										    prev && prev->known)
											bound = IntersectIntervals(*prev, bound);
										if (bound.known)
											facts.intervals.Set(res, bound);
									}
								}
							}
							break;
						}
					}
				}
				if (!proved && IsContradictory(facts))
					proved = true;
				if (proved && instruction.result && type
				    && instruction.operation == VerificationOperation::CheckedSubtract
				    && ProveStrictLess(right_term, left_term, facts))
				{
					const TermId result = m_terms.ForValue(function.id, instruction.result);
					InsertSortedUnique(facts.nonzero, result);
					if (HasCompactDomain(*type))
					{
						const Interval positive{true, 1, TypeMaximum(*type)};
						const Interval current = EvaluateTerm(result, facts);
						facts.intervals.Set(
							result,
							current.known ? IntersectIntervals(current, positive) : positive
						);
					}
				}
				if (!proved && IsContradictory(facts))
					proved = true;
				if (proved && instruction.result && type
				    && instruction.operation == VerificationOperation::CheckedAdd)
				{
					const TermId result = m_terms.ForValue(function.id, instruction.result);
					if (amount.known && amount.lower >= 0)
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{CanonicalAlias(left_term, facts), result}
						);
					if (left_iv.known && left_iv.lower >= 0)
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{CanonicalAlias(right_term, facts), result}
						);
				}
				if (proved && relational_successor && instruction.result)
				{
					const TermId result = m_terms.ForValue(function.id, instruction.result);
					for (TermId bound: relational_bounds)
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{result, bound}
						);
					for (TermId bound: relational_strict_bounds)
						InsertSortedUnique(
							facts.less_than,
							std::pair<TermId, TermId>{result, bound}
						);
					ReduceFacts(facts);
				}
				if (emit)
				{
					bool raw_fits = false;
					if (proved && type && HasCompactDomain(*type) && left_iv.known && amount.known)
					{
						if (instruction.operation == VerificationOperation::CheckedAdd)
						{
							const auto lo = Add128(left_iv.lower, amount.lower);
							const auto hi = Add128(left_iv.upper, amount.upper);
							raw_fits = lo && hi && FitsType(*lo, *type) && FitsType(*hi, *type);
						}
						else if (instruction.operation == VerificationOperation::CheckedSubtract)
						{
							const auto lo = Sub128(left_iv.lower, amount.upper);
							const auto hi = Sub128(left_iv.upper, amount.lower);
							raw_fits = lo && hi && FitsType(*lo, *type) && FitsType(*hi, *type);
						}
						else if (instruction.operation == VerificationOperation::CheckedMultiply)
						{
							const Int128 a[2] = {left_iv.lower, left_iv.upper};
							const Int128 b[2] = {amount.lower, amount.upper};
							raw_fits          = true;
							for (int i = 0; i < 2 && raw_fits; ++i)
								for (int j = 0; j < 2 && raw_fits; ++j)
								{
									const auto p = Mul128(a[i], b[j]);
									if (!p || !FitsType(*p, *type))
										raw_fits = false;
								}
						}
						else if (instruction.operation == VerificationOperation::CheckedShiftLeft
						         && amount.lower >= 0
						         && amount.upper < static_cast<Int128>(type->bit_width)
						         && amount.upper < 127)
						{
							const Int128 a[2] = {left_iv.lower, left_iv.upper};
							const Int128 s[2] = {amount.lower, amount.upper};
							raw_fits          = true;
							for (int i = 0; i < 2 && raw_fits; ++i)
								for (int j = 0; j < 2 && raw_fits; ++j)
								{
									const Int128 factor =
										static_cast<Int128>(UInt128{1} << static_cast<unsigned>(s[j]));
									const auto p = Mul128(a[i], factor);
									if (!p || !FitsType(*p, *type))
										raw_fits = false;
								}
						}
					}
					SmtFallbackOutcome smt_out;
					if ((!proved || (m_options.strict_kernel && !raw_fits)) && type)
						smt_out = TrySmtArithmeticFallback(
							instruction.operation,
							left_term,
							right_term,
							*type,
							facts
						);
					proved = proved || smt_out.proved;
					std::string message;
					std::string detail;
					if (!proved)
					{
						auto describe = [](const Interval& interval)
						{
							if (!interval.known)
								return std::string("unknown");
							if (interval.lower == interval.upper)
								return FormatInt128(interval.lower);
							return FormatInt128(interval.lower) + ".." + FormatInt128(interval.upper);
						};
						message = "cannot establish that `"
						        + std::string(
									  instruction.is_augmented_assignment
										  ? augmented_operation_name()
										  : operation_name()
								  )
						        + "` does not overflow";
						detail = instruction.is_augmented_assignment
						           ? "ordinary augmented arithmetic must fit its declared type; "
						             "establish a bound or use `wrapping { ... }`; inferred operand "
						             "ranges are " + describe(left_iv) + " and "
						                 + describe(amount)
						           : "ordinary arithmetic must fit its declared type; establish a "
						             "bound with `requires` or a terminating `if`, or use `wrapping { "
						             "... }` for intentional modulo arithmetic; inferred operand ranges "
						             "are " + describe(left_iv) + " and " + describe(amount);
					}
					ProofWitness pw;
					if (AttachSmtProof(pw, smt_out))
					{
					}
					else if (raw_fits)
					{
						pw.kind             = ProofWitnessKind::IntervalArithmetic;
						pw.operation        = instruction.operation;
						pw.lhs              = KernelInterval{left_iv.lower, left_iv.upper};
						pw.rhs              = KernelInterval{amount.lower, amount.upper};
						pw.has_rhs          = true;
						pw.target_bit_width = type->bit_width;
						pw.target_is_signed = type->is_signed;
					}
					else
					{
						pw.rule_name = "relational_arithmetic";
					}
					Obligation(
						VerificationObligationKind::ArithmeticFits,
						instruction.origin,
						proved,
						std::move(message),
						std::move(detail),
						std::move(smt_out.counterexample),
						std::move(pw)
					);
				}
			}
			if (instruction.operation == VerificationOperation::CheckedNegate)
			{
				const VerificationType* type     = Type(instruction.type);
				const TermId            op_term  = OperandTerm(function, instruction, 0);
				const Interval          operand  = EvaluateTerm(op_term, facts);
				bool                    proved   = false;
				if (type && operand.known)
				{
					const auto neg_lo = Neg128(operand.upper);
					const auto neg_hi = Neg128(operand.lower);
					proved = neg_lo && neg_hi && FitsType(*neg_lo, *type)
					      && FitsType(*neg_hi, *type);
				}
				if (emit)
				{
					SmtFallbackOutcome smt_out;
					if (!proved && type && HasCompactDomain(*type))
					{
						const Int128 lo = TypeMinimum(*type);
						const Int128 hi = TypeMaximum(*type);
						smt_out         = RunSmtFallback(
                            VerificationObligationKind::ArithmeticFits,
                            facts,
                            [&](SmtQuery&                               q,
                                const std::function<SmtExprId(TermId)>& tr_val,
                                const std::function<SmtExprId(TermId)>&) -> SmtExprId
                            {
                                const SmtExprId x = tr_val(op_term);
                                if (x == kInvalidSmtExpr)
                                    return kInvalidSmtExpr;
                                const SmtExprId neg = q.Unary(SmtExprKind::Neg, x);
                                return q.Binary(
                                    SmtExprKind::And,
                                    q.Binary(SmtExprKind::Ge, neg, q.IntConst(lo)),
                                    q.Binary(SmtExprKind::Le, neg, q.IntConst(hi))
                                );
                            }
                        );
					}
					proved = proved || smt_out.proved;
					ProofWitness pw;
					if (AttachSmtProof(pw, smt_out))
					{
					}
					else if (proved && type && HasCompactDomain(*type) && operand.known)
					{
						pw.kind             = ProofWitnessKind::IntervalArithmetic;
						pw.operation        = VerificationOperation::CheckedNegate;
						pw.lhs              = KernelInterval{operand.lower, operand.upper};
						pw.target_bit_width = type->bit_width;
						pw.target_is_signed = type->is_signed;
					}
					else
					{
						pw.rule_name = "negate_domain";
					}
					Obligation(
						VerificationObligationKind::ArithmeticFits,
						instruction.origin,
						proved,
						"cannot establish that unary `-` does not overflow",
						"unsigned negation requires zero and signed negation must exclude the minimum "
						"value; use `wrapping { ... }` for intentional two's-complement negation",
						std::move(smt_out.counterexample),
						std::move(pw)
					);
				}
			}
			if (instruction.operation == VerificationOperation::Divide
			    || instruction.operation == VerificationOperation::Remainder)
			{
				const TermId divisor = OperandTerm(function, instruction, 1);
				const TermId dividend = OperandTerm(function, instruction, 0);
				if (emit)
				{
					bool               nz_proved = IsKnownNonzero(divisor, facts);
					SmtFallbackOutcome nz_smt;
					if (!nz_proved)
						nz_smt = RunSmtFallback(
							VerificationObligationKind::DivisorNonzero,
							facts,
							[&](SmtQuery&                               q,
							    const std::function<SmtExprId(TermId)>& tr_val,
							    const std::function<SmtExprId(TermId)>&) -> SmtExprId
							{
								const SmtExprId d = tr_val(divisor);
								return d == kInvalidSmtExpr
								         ? kInvalidSmtExpr
								         : q.Binary(SmtExprKind::Ne, d, q.IntConst(0));
							}
						);
					nz_proved = nz_proved || nz_smt.proved;
					ProofWitness pw;
					if (AttachSmtProof(pw, nz_smt))
					{
					}
					else if (nz_proved)
					{
						const Interval div_iv = EvaluateTerm(divisor, facts);
						if (div_iv.known && (div_iv.upper < 0 || div_iv.lower > 0))
						{
							pw.kind = ProofWitnessKind::IntervalArithmetic;
							pw.lhs  = KernelInterval{div_iv.lower, div_iv.upper};
						}
						else
							pw.rule_name = "nonzero_fact";
					}
					Obligation(
						VerificationObligationKind::DivisorNonzero,
						ValueOrigin(
							function,
							function.operands[instruction.first_operand + 1]
						),
						nz_proved,
						instruction.is_augmented_assignment
							? "cannot establish that augmented-assignment divisor is nonzero"
							: "cannot establish that divisor is nonzero",
						{},
						std::move(nz_smt.counterexample),
						std::move(pw)
					);
				}
				const VerificationType* type = Type(instruction.type);
				if (emit && instruction.operation == VerificationOperation::Divide && type
				    && type->is_signed && !instruction.in_wrapping)
				{
					const Interval dividend_value = EvaluateTerm(dividend, facts);
					const Interval divisor_value  = EvaluateTerm(divisor, facts);
					const bool dividend_not_min =
						HasCompactDomain(*type)
						&& ((dividend_value.known && dividend_value.lower > TypeMinimum(*type))
						    || IsKnownNotEqualConst(dividend, TypeMinimum(*type), facts));
					const bool divisor_not_neg_one =
						(divisor_value.known && (divisor_value.lower > -1 || divisor_value.upper < -1))
						|| IsKnownNotEqualConst(divisor, -1, facts);
					bool               sdiv_proved = dividend_not_min || divisor_not_neg_one;
					SmtFallbackOutcome sdiv_smt;
					if (!sdiv_proved && HasCompactDomain(*type))
					{
						const Int128 tmin = TypeMinimum(*type);
						sdiv_smt          = RunSmtFallback(
                            VerificationObligationKind::SignedDivisionFits,
                            facts,
                            [&](SmtQuery&                               q,
                                const std::function<SmtExprId(TermId)>& tr_val,
                                const std::function<SmtExprId(TermId)>&) -> SmtExprId
                            {
                                const SmtExprId a = tr_val(dividend);
                                const SmtExprId b = tr_val(divisor);
                                if (a == kInvalidSmtExpr || b == kInvalidSmtExpr)
                                    return kInvalidSmtExpr;
                                return q.Unary(
                                    SmtExprKind::Not,
                                    q.Binary(
                                        SmtExprKind::And,
                                        q.Binary(SmtExprKind::Eq, a, q.IntConst(tmin)),
                                        q.Binary(SmtExprKind::Eq, b, q.IntConst(-1))
                                    )
                                );
                            }
                        );
					}
					sdiv_proved = sdiv_proved || sdiv_smt.proved;
					ProofWitness pw;
					if (AttachSmtProof(pw, sdiv_smt))
					{
					}
					else if (sdiv_proved && HasCompactDomain(*type)
					         && ((dividend_value.known
					              && dividend_value.lower > TypeMinimum(*type))
					             || (divisor_value.known
					                 && (divisor_value.lower > -1 || divisor_value.upper < -1))))
					{
						const Interval decl = DeclaredInterval(*type);
						const Interval a_iv = dividend_value.known ? dividend_value : decl;
						const Interval b_iv = divisor_value.known ? divisor_value : decl;
						pw.kind             = ProofWitnessKind::IntervalArithmetic;
						pw.lhs              = KernelInterval{a_iv.lower, a_iv.upper};
						pw.rhs              = KernelInterval{b_iv.lower, b_iv.upper};
						pw.has_rhs          = true;
						pw.target_bit_width = type->bit_width;
						pw.target_is_signed = true;
					}
					else
					{
						pw.rule_name = "not_equal_const";
					}
					Obligation(
						VerificationObligationKind::SignedDivisionFits,
						instruction.origin,
						sdiv_proved,
						instruction.is_augmented_assignment
							? "cannot establish that `/=` does not overflow"
							: "cannot establish that signed division does not overflow",
						"exclude the minimum-value divided by -1 case, or use `wrapping { ... }`",
						std::move(sdiv_smt.counterexample),
						std::move(pw)
					);
				}
				if (instruction.result && type && !type->is_signed && IsKnownNonzero(divisor, facts))
				{
					const TermId result = m_terms.ForValue(function.id, instruction.result);
					if (instruction.operation == VerificationOperation::Divide)
					{
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{result, CanonicalAlias(dividend, facts)}
						);
						const Interval divisor_value = EvaluateTerm(divisor, facts);
						if (divisor_value.known && divisor_value.lower >= 2
						    && IsKnownNonzero(dividend, facts))
							InsertSortedUnique(
								facts.less_than,
								std::pair<TermId, TermId>{result, CanonicalAlias(dividend, facts)}
							);
					}
					else
						InsertSortedUnique(
							facts.less_than,
							std::pair<TermId, TermId>{result, CanonicalAlias(divisor, facts)}
						);
					ReduceFacts(facts);
				}
			}
			if (instruction.operation == VerificationOperation::WrappingShiftLeft
			    || instruction.operation == VerificationOperation::ShiftRight)
			{
				const VerificationType* left_type  = Type(OperandTerm(function, instruction, 0));
				const TermId            shift_term = OperandTerm(function, instruction, 1);
				const Interval          amount     = EvaluateTerm(shift_term, facts);
				if (emit)
				{
					bool shift_proved = left_type && amount.known && amount.lower >= 0
					                 && amount.upper < static_cast<Int128>(left_type->bit_width);
					SmtFallbackOutcome shift_smt;
					if (!shift_proved && left_type)
					{
						const Int128 bw = static_cast<Int128>(left_type->bit_width);
						shift_smt       = RunSmtFallback(
                            VerificationObligationKind::ShiftCountInRange,
                            facts,
                            [&](SmtQuery&                               q,
                                const std::function<SmtExprId(TermId)>& tr_val,
                                const std::function<SmtExprId(TermId)>&) -> SmtExprId
                            {
                                const SmtExprId s = tr_val(shift_term);
                                if (s == kInvalidSmtExpr)
                                    return kInvalidSmtExpr;
                                return q.Binary(
                                    SmtExprKind::And,
                                    q.Binary(SmtExprKind::Ge, s, q.IntConst(0)),
                                    q.Binary(SmtExprKind::Lt, s, q.IntConst(bw))
                                );
                            }
                        );
					}
					shift_proved = shift_proved || shift_smt.proved;
					ProofWitness pw;
					if (AttachSmtProof(pw, shift_smt))
					{
					}
					else if (left_type && amount.known && amount.lower >= 0
					         && amount.upper < static_cast<Int128>(left_type->bit_width))
					{
						pw.kind             = ProofWitnessKind::IntervalArithmetic;
						pw.lhs              = KernelInterval{amount.lower, amount.upper};
						pw.target_bit_width = left_type->bit_width;
					}
					else
					{
						pw.rule_name = "shift_domain";
					}
					Obligation(
						VerificationObligationKind::ShiftCountInRange,
						ValueOrigin(
							function,
							function.operands[instruction.first_operand + 1]
						),
						shift_proved,
						instruction.is_augmented_assignment
							? "cannot establish that augmented-assignment shift count is below the "
							  "target width"
							: "cannot establish that shift count is below the left operand width",
						{},
						std::move(shift_smt.counterexample),
						std::move(pw)
					);
				}
			}
			if (instruction.operation == VerificationOperation::Convert && !instruction.in_wrapping
			    && Type(instruction.type)
			    && Type(instruction.type)->kind != VerificationTypeKind::Bool)
			{
				const TermId source_term = OperandTerm(function, instruction, 0);
				const VerificationType* source = Type(source_term);
				const VerificationType* target = Type(instruction.type);
				bool proved = source && target;
				if (proved && source->kind == target->kind && source->bit_width == target->bit_width
				    && source->is_signed == target->is_signed)
					proved = true;
				else if (proved && target->kind == VerificationTypeKind::Bool)
				{
					const Interval value = EvaluateTerm(source_term, facts);
					proved = source->kind == VerificationTypeKind::Bool
					      || (value.known && value.lower >= 0 && value.upper <= 1);
				}
				else if (proved && target->kind != VerificationTypeKind::Integer
				         && target->kind != VerificationTypeKind::Enum)
					proved = false;
				else if (proved && source->kind == VerificationTypeKind::Bool)
					proved = PositiveValueBits(*target) >= 1;
				else if (proved
				         && (source->kind == VerificationTypeKind::Integer
				             || source->kind == VerificationTypeKind::Enum)
				         && source->is_signed == target->is_signed
				         && target->bit_width >= source->bit_width)
					proved = true;
				else if (proved
				         && (source->kind == VerificationTypeKind::Integer
				             || source->kind == VerificationTypeKind::Enum)
				         && !source->is_signed && target->is_signed
				         && target->bit_width > source->bit_width)
					proved = true;
				else if (proved)
				{
					const Interval value = EvaluateTerm(source_term, facts);
					proved = value.known && FitsType(value.lower, *target)
					      && FitsType(value.upper, *target);
				}
				if (emit)
				{
					SmtFallbackOutcome conv_smt;
					if (!proved && source && target
					    && (source->kind == VerificationTypeKind::Integer
					        || source->kind == VerificationTypeKind::Enum)
					    && (target->kind == VerificationTypeKind::Integer
					        || target->kind == VerificationTypeKind::Enum)
					    && HasCompactDomain(*target))
					{
						const Int128 lo = TypeMinimum(*target);
						const Int128 hi = TypeMaximum(*target);
						conv_smt        = RunSmtFallback(
                            VerificationObligationKind::ConversionPreservesValue,
                            facts,
                            [&](SmtQuery&                               q,
                                const std::function<SmtExprId(TermId)>& tr_val,
                                const std::function<SmtExprId(TermId)>&) -> SmtExprId
                            {
                                const SmtExprId s = tr_val(source_term);
                                if (s == kInvalidSmtExpr)
                                    return kInvalidSmtExpr;
                                return q.Binary(
                                    SmtExprKind::And,
                                    q.Binary(SmtExprKind::Ge, s, q.IntConst(lo)),
                                    q.Binary(SmtExprKind::Le, s, q.IntConst(hi))
                                );
                            }
                        );
					}
					proved = proved || conv_smt.proved;
					ProofWitness pw;
					if (AttachSmtProof(pw, conv_smt))
					{
					}
					else if (proved && source && target && HasCompactDomain(*target))
					{
						Interval src_iv = EvaluateTerm(source_term, facts);
						if (!src_iv.known && source->kind == VerificationTypeKind::Bool)
							src_iv = Interval{true, 0, 1};
						else if (!src_iv.known && HasCompactDomain(*source))
							src_iv = DeclaredInterval(*source);
						if (src_iv.known && FitsType(src_iv.lower, *target)
						    && FitsType(src_iv.upper, *target))
						{
							pw.kind             = ProofWitnessKind::IntervalArithmetic;
							pw.lhs              = KernelInterval{src_iv.lower, src_iv.upper};
							pw.target_bit_width = target->bit_width;
							pw.target_is_signed = target->is_signed;
						}
						else
							pw.rule_name = "type_widening";
					}
					else
					{
						pw.rule_name = "type_widening";
					}
					std::string conv_msg;
					std::string conv_detail;
					if (!proved)
					{
						const std::string name = target && target->name
						                           ? std::string(m_module.String(target->name))
						                           : "destination type";
						conv_msg    = "cannot establish that conversion to `" + name
						           + "` preserves the value";
						conv_detail = "ordinary conversions may not truncate or change signedness "
						              "outside `wrapping { ... }`";
					}
					Obligation(
						VerificationObligationKind::ConversionPreservesValue,
						instruction.origin,
						proved,
						std::move(conv_msg),
						std::move(conv_detail),
						std::move(conv_smt.counterexample),
						std::move(pw)
					);
				}
				if (proved && instruction.result)
				{
					const TermId converted = m_terms.ForValue(function.id, instruction.result);
					const TermId canonical_source = CanonicalAlias(source_term, facts);
					if (converted != InvalidTerm && canonical_source != InvalidTerm)
					{
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{converted, canonical_source}
						);
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{canonical_source, converted}
						);
					}
				}
			}
			if (instruction.operation == VerificationOperation::Convert)
			{
				const TermId source_term = OperandTerm(function, instruction, 0);
				const VerificationType* source = Type(source_term);
				const VerificationType* target = Type(instruction.type);
				if (target && target->kind == VerificationTypeKind::Enum)
				{
					const bool same_enum = source && source->kind == VerificationTypeKind::Enum
					                    && source->name == target->name;
					bool     proved = same_enum;
					Interval value  = EvaluateTerm(source_term, facts);
					std::vector<std::uint64_t> cases;
					for (const VerificationEnum& enumeration: m_module.enums)
					{
						if (enumeration.type != instruction.type)
							continue;
						for (std::uint32_t index = enumeration.first_case;
						     index < enumeration.first_case + enumeration.case_count;
						     ++index)
							cases.push_back(m_module.enum_case_values[index]);
					}
					if (!proved && value.known && value.lower == value.upper)
					{
						proved = EnumValueMatchesCases(
							value.lower,
							target->bit_width,
							target->is_signed,
							instruction.in_wrapping,
							cases
						);
					}
					if (emit)
					{
						ProofWitness pw;
						if (same_enum)
						{
							pw.kind           = ProofWitnessKind::ConstantEval;
							pw.constant_holds = true;
						}
						else if (proved && value.known && !cases.empty())
						{
							pw.kind             = ProofWitnessKind::EnumMembership;
							pw.enum_type        = instruction.type;
							pw.enum_interval    = KernelInterval{value.lower, value.upper};
							pw.enum_cases       = std::move(cases);
							pw.target_bit_width = target->bit_width;
							pw.target_is_signed = target->is_signed;
							pw.enum_wrapping    = instruction.in_wrapping;
						}
						else
							pw.rule_name = "enum_closed";
						const std::string name = target->name
						                           ? std::string(m_module.String(target->name))
						                           : std::string("<enum>");
						Obligation(
							VerificationObligationKind::ConversionProducesValidEnum,
							instruction.origin,
							proved,
							"cannot establish that conversion to enum `" + name
								+ "` produces a declared case",
							"enum values are closed; prove one case value even inside `wrapping { ... }`",
							{},
							std::move(pw)
						);
					}
				}
			}
			if (instruction.operation == VerificationOperation::FloatToInt)
			{
				const TermId            source_term = OperandTerm(function, instruction, 0);
				const VerificationType* target      = Type(instruction.type);
				const FloatRange        fr          = EvaluateFloatTerm(source_term, facts);
				bool                    proved      = false;
				std::string             detail;
				const std::string       name        = target && target->name
				                                        ? std::string(m_module.String(target->name))
				                                        : "destination integer type";
				if (fr.empty || IsContradictory(facts))
				{
					proved = true;
				}
				else if (target && target->kind == VerificationTypeKind::Integer
				         && target->bit_width >= 1 && target->bit_width <= 64)
				{
					const double min_ok = FloatToIntMinBound(*target);
					const double max_ok = FloatToIntMaxBound(*target);
					proved              = fr.finite && fr.has_lower && fr.has_upper
					        && fr.lower >= min_ok && fr.upper <= max_ok;
					if (!proved && emit)
					{
						if (!fr.finite)
							detail = "source float is not proved finite (may be NaN or +/-inf); "
							         "guard with `finite(...)` and range bounds";
						else if (!fr.has_lower || !fr.has_upper)
							detail = "source float is finite, but does not have both lower and "
							         "upper bounds within `"
							       + name + "` range [" + FormatFloatBound(min_ok) + ", "
							       + FormatFloatBound(max_ok) + "]";
						else
							detail = "proved float range [" + FormatFloatBound(fr.lower) + ", "
							       + FormatFloatBound(fr.upper) + "] exceeds `" + name
							       + "` representable range [" + FormatFloatBound(min_ok) + ", "
							       + FormatFloatBound(max_ok) + "]";
					}
				}
				else if (emit)
				{
					detail = "float-to-integer target must be a 1..64-bit integer type";
				}
				if (emit)
				{
					ProofWitness pw;
					if (proved && !fr.empty && fr.finite && fr.has_lower && fr.has_upper && target
					    && target->kind == VerificationTypeKind::Integer && target->bit_width >= 1
					    && target->bit_width <= 64)
					{
						pw.kind             = ProofWitnessKind::FloatInterval;
						pw.float_lo         = fr.lower;
						pw.float_hi         = fr.upper;
						pw.float_is_finite  = true;
						const VerificationType* src_ty = Type(source_term);
						pw.float_bit_width  = src_ty && src_ty->bit_width ? src_ty->bit_width : 64;
						pw.float_round_mode = KernelFloatRoundMode::Trunc;
						pw.target_bit_width = target->bit_width;
						pw.target_is_signed = target->is_signed;
					}
					else
					{
						pw.rule_name = "unreachable_float";
					}
					Obligation(
						VerificationObligationKind::FloatToIntFits,
						instruction.origin,
						proved,
						"cannot establish that float-to-integer conversion to `" + name
							+ "` is finite and in range",
						std::move(detail),
						{},
						std::move(pw)
					);
				}
				if (proved && instruction.result && target && !fr.empty
				    && fr.has_lower && fr.has_upper)
				{
					const Int128 lo = DoubleToInt128Trunc(fr.lower);
					const Int128 hi = DoubleToInt128Trunc(fr.upper);
					if (lo <= hi && FitsType(lo, *target) && FitsType(hi, *target))
						facts.intervals.Set(
							m_terms.ForValue(function.id, instruction.result),
							Interval{true, lo, hi}
						);
				}
			}
			if (instruction.operation == VerificationOperation::RawPointer && !instruction.in_unsafe
			    && emit)
				Obligation(
					VerificationObligationKind::RawPointerSafety,
					instruction.origin,
					false,
					"raw pointer operation requires an `unsafe { ... }` block",
					"wrap raw pointer dereference, address-of, or `raw_ptr` in an explicit "
					"`unsafe { ... }` block"
				);
			if (instruction.operation == VerificationOperation::CountTrailingZeros
			    || instruction.operation == VerificationOperation::CountLeadingZeros)
			{
				if (instruction.result && instruction.operand_count == 1)
				{
					const TermId arg = OperandTerm(function, instruction, 0);
					const VerificationType* arg_ty = Type(arg);
					const std::uint32_t     bits   = (arg_ty && arg_ty->bit_width > 0)
					                                   ? arg_ty->bit_width
					                                   : 64;
					const Interval          iv     = EvaluateTerm(arg, facts);
					Interval                res    = Interval{true, 0, static_cast<Int128>(bits)};
					if (iv.known && iv.lower == iv.upper && iv.lower >= 0)
					{
						const std::uint64_t v = static_cast<std::uint64_t>(iv.lower);
						std::uint32_t       c = bits;
						if (instruction.operation == VerificationOperation::CountTrailingZeros)
						{
							if (v != 0)
								c = static_cast<std::uint32_t>(__builtin_ctzll(v));
						}
						else
						{
							if (v != 0)
								c = bits == 32
								      ? static_cast<std::uint32_t>(
											__builtin_clz(static_cast<std::uint32_t>(v))
										)
								      : static_cast<std::uint32_t>(__builtin_clzll(v));
						}
						res = Interval::Exact(static_cast<Int128>(c));
					}
					else if (iv.known && iv.lower >= 1)
					{
						res = Interval{true, 0, static_cast<Int128>(bits - 1)};
					}
					facts.intervals.Set(m_terms.ForValue(function.id, instruction.result), res);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::PopCount)
			{
				if (instruction.result && instruction.operand_count >= 1)
				{
					const TermId            arg    = OperandTerm(function, instruction, 0);
					const VerificationType* arg_ty = Type(arg);
					const std::uint32_t     bits   = (arg_ty && arg_ty->bit_width > 0)
					                                   ? arg_ty->bit_width
					                                   : 64;
					const Interval          iv     = EvaluateTerm(arg, facts);
					Interval                res    = Interval{true, 0, static_cast<Int128>(bits)};
					if (iv.known && iv.lower == iv.upper && iv.lower >= 0)
						res = Interval::Exact(
							static_cast<Int128>(__builtin_popcountll(static_cast<std::uint64_t>(iv.lower)))
						);
					facts.intervals.Set(m_terms.ForValue(function.id, instruction.result), res);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::AddWithCarry
			    || instruction.operation == VerificationOperation::SubWithBorrow)
			{
				if (instruction.result)
				{
					if (instruction.immediate == 1)
					{
						// Carry-out / borrow-out is always strictly 0 or 1.
						facts.intervals.Set(
							m_terms.ForValue(function.id, instruction.result),
							Interval{true, 0, 1}
						);
					}
					else if (const VerificationType* rt = Type(instruction.type))
					{
						const Interval d = DeclaredInterval(*rt);
						if (d.known)
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								d
							);
					}
				}
				return;
			}
			if (instruction.operation == VerificationOperation::Declassify)
				return;
			if (instruction.operation == VerificationOperation::CpuHas)
			{
				if (instruction.result)
					facts.intervals.Set(
						m_terms.ForValue(function.id, instruction.result),
						Interval{true, 0, 1}
					);
				return;
			}
			if (instruction.operation == VerificationOperation::ConstantTimeSelect)
			{
				if (instruction.result && instruction.operand_count >= 3)
				{
					const TermId   ct = OperandTerm(function, instruction, 0);
					const TermId   at = OperandTerm(function, instruction, 1);
					const TermId   bt = OperandTerm(function, instruction, 2);
					const Interval ci = EvaluateTerm(ct, facts);
					const Interval ai = EvaluateTerm(at, facts);
					const Interval bi = EvaluateTerm(bt, facts);
					Interval       out = Interval::Unknown();
					if (ci.known && ci.lower == 1 && ci.upper == 1)
						out = ai;
					else if (ci.known && ci.lower == 0 && ci.upper == 0)
						out = bi;
					else
						out = JoinIntervals(ai, bi);
					if (out.known)
						facts.intervals.Set(m_terms.ForValue(function.id, instruction.result), out);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::RotateLeft
			    || instruction.operation == VerificationOperation::RotateRight)
			{
				const VerificationType* rt = Type(instruction.type);
				if (emit && !instruction.in_wrapping && rt && instruction.operand_count >= 2)
				{
					const TermId   ct     = OperandTerm(function, instruction, 1);
					const Interval ci     = EvaluateTerm(ct, facts);
					const bool     proved = ci.known && ci.lower >= 0
					                     && ci.upper < static_cast<Int128>(rt->bit_width);
					ProofWitness pw;
					if (proved)
					{
						pw.kind             = ProofWitnessKind::IntervalArithmetic;
						pw.lhs              = KernelInterval{ci.lower, ci.upper};
						pw.target_bit_width = rt->bit_width;
					}
					else
						pw.rule_name = "rotate_domain";
					Obligation(
						VerificationObligationKind::ShiftCountInRange,
						instruction.origin,
						proved,
						"cannot establish that rotate count is less than the operand bit width",
						"rotate count must satisfy `0 <= count < " + std::to_string(rt->bit_width)
							+ "`",
						{},
						std::move(pw)
					);
				}
				if (instruction.result && rt && HasCompactDomain(*rt))
					facts.intervals.Set(
						m_terms.ForValue(function.id, instruction.result),
						DeclaredInterval(*rt)
					);
				return;
			}
			if (instruction.operation == VerificationOperation::MulWide
			    || instruction.operation == VerificationOperation::MulHigh
			    || instruction.operation == VerificationOperation::BitExtractBits
			    || instruction.operation == VerificationOperation::BitDeposit
			    || instruction.operation == VerificationOperation::CarrylessMul)
			{
				if (instruction.result)
				{
					const VerificationType* rt = Type(instruction.type);
					if (rt && HasCompactDomain(*rt))
						facts.intervals.Set(
							m_terms.ForValue(function.id, instruction.result),
							DeclaredInterval(*rt)
						);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::SimdMismatch16
			    || instruction.operation == VerificationOperation::SimdMismatch32)
			{
				if (instruction.result)
					facts.intervals.Set(
						m_terms.ForValue(function.id, instruction.result),
						Interval{
							true,
							0,
							instruction.operation == VerificationOperation::SimdMismatch32 ? 32 : 16
						}
					);
				return;
			}
			if (instruction.operation == VerificationOperation::WideLoad
			    || instruction.operation == VerificationOperation::ByteSwap
			    || instruction.operation == VerificationOperation::BitReverse)
			{
				if (instruction.result)
				{
					const VerificationType* res_ty = Type(instruction.type);
					if (res_ty)
					{
						Interval res = DeclaredInterval(*res_ty);
						if ((instruction.operation == VerificationOperation::ByteSwap
						     || instruction.operation == VerificationOperation::BitReverse)
						    && instruction.operand_count == 1)
						{
							const Interval iv = EvaluateTerm(
								OperandTerm(function, instruction, 0), facts
							);
							if (iv.known && iv.lower == iv.upper && iv.lower >= 0)
							{
								const std::uint64_t v = static_cast<std::uint64_t>(iv.lower);
								if (instruction.operation == VerificationOperation::ByteSwap)
								{
									if (res_ty->bit_width == 16)
									{
										const std::uint64_t sw = static_cast<std::uint64_t>(
											__builtin_bswap16(static_cast<std::uint16_t>(v))
										);
										res = Interval::Exact(static_cast<Int128>(sw));
									}
									else if (res_ty->bit_width == 32)
									{
										const std::uint64_t sw = static_cast<std::uint64_t>(
											__builtin_bswap32(static_cast<std::uint32_t>(v))
										);
										res = Interval::Exact(static_cast<Int128>(sw));
									}
									else if (res_ty->bit_width == 64)
									{
										res = Interval::Exact(
											static_cast<Int128>(__builtin_bswap64(v))
										);
									}
								}
								else if (res_ty->bit_width >= 1 && res_ty->bit_width <= 64)
								{
									std::uint64_t x = v;
									std::uint64_t r = 0;
									for (unsigned bit = 0; bit < res_ty->bit_width; ++bit)
									{
										r = (r << 1u) | (x & 1u);
										x >>= 1u;
									}
									res = Interval::Exact(static_cast<Int128>(r));
								}
							}
						}
						if (res.known && (!FitsType(res.lower, *res_ty) || !FitsType(res.upper, *res_ty)))
							res = DeclaredInterval(*res_ty);
						if (res.known)
							facts.intervals.Set(
								m_terms.ForValue(function.id, instruction.result),
								res
							);
					}
				}
				return;
			}
			if (instruction.operation == VerificationOperation::Index)
			{
				const TermId sequence = CanonicalAlias(OperandTerm(function, instruction, 0), facts);
				const TermId index    = CanonicalAlias(OperandTerm(function, instruction, 1), facts);
				const VerificationType* sequence_type = Type(sequence);
				if (instruction.in_unsafe && sequence_type
				    && sequence_type->kind == VerificationTypeKind::Pointer)
					return;
				const Interval index_value = EvaluateTerm(index, facts);
				const Term* index_term = m_terms.Get(index);
				const bool proved = sequence_type
				                  && (sequence_type->kind == VerificationTypeKind::Array
				                        ? index_value.known && index_value.lower >= 0
				                            && index_value.upper
				                                   < static_cast<Int128>(sequence_type->array_length)
						                        : ProvesTermBelowLength(index, sequence, facts));
				if (proved && sequence_type && sequence_type->kind != VerificationTypeKind::Array
				    && index_term
				    && (index_term->operation == TermOperation::Place
				        || index_term->operation == TermOperation::Opaque
				        || index_term->operation == TermOperation::Convert))
				{
					facts.at_most_length.Set(index, sequence);
					facts.less_than_length.Set(index, sequence);
					const TermId length = m_terms.Intern(
							Term{
								TermOperation::Length,
								sequence,
								InvalidTerm,
								index_term->type,
								function.id,
								PlaceId::Invalid(),
								0,
								false,
							}
						);
					InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{index, length}
						);
					InsertSortedUnique(
							facts.less_than,
							std::pair<TermId, TermId>{index, length}
						);
				}
				if (emit)
				{
					bool               idx_proved = proved;
					SmtFallbackOutcome idx_smt;
					const Interval     len_iv_check =
						sequence_type
							? (sequence_type->kind == VerificationTypeKind::Array
								   ? Interval::Exact(
										 static_cast<Int128>(sequence_type->array_length)
									 )
								   : EvaluateLength(sequence, facts))
							: Interval::Unknown();
					const bool raw_idx_interval =
						sequence_type && index_value.known && index_value.lower >= 0
						&& len_iv_check.known && index_value.upper < len_iv_check.lower;
					if ((!idx_proved || (m_options.strict_kernel && !raw_idx_interval))
					    && sequence_type)
						idx_smt = TrySmtBoundsFallback(sequence, index, *sequence_type, facts);
					idx_proved = idx_proved || idx_smt.proved;
					ProofWitness pw;
					if (AttachSmtProof(pw, idx_smt))
					{
					}
					else if (idx_proved && sequence_type && index_value.known
					         && index_value.lower >= 0)
					{
						const Interval len_iv =
							sequence_type->kind == VerificationTypeKind::Array
								? Interval::Exact(static_cast<Int128>(sequence_type->array_length))
								: EvaluateLength(sequence, facts);
						if (len_iv.known && index_value.upper < len_iv.lower)
						{
							pw.kind    = ProofWitnessKind::IntervalArithmetic;
							pw.lhs     = KernelInterval{index_value.lower, index_value.upper};
							pw.rhs     = KernelInterval{len_iv.lower, len_iv.upper};
							pw.has_rhs = true;
						}
						else
							pw.rule_name = "relational_bounds";
					}
					else
						pw.rule_name = "relational_bounds";
					Obligation(
						VerificationObligationKind::IndexInBounds,
						instruction.origin,
						idx_proved,
						"cannot establish that this index is in bounds",
						"add a `requires` clause, a terminating branch, or a loop invariant that proves "
						"the index is below `.len`",
						std::move(idx_smt.counterexample),
						std::move(pw)
					);
				}
				if (instruction.result)
				{
					const TermId result_term = m_terms.ForValue(function.id, instruction.result);
					if (instruction.region)
					{
						const VerificationType* element_type = Type(instruction.type);
						if (element_type && DeclaredInterval(*element_type).known)
						{
							Interval merged_region = Interval::Unknown();
							if (const Interval* region_value =
							        facts.region_intervals.Get(instruction.region.value);
							    region_value && region_value->known)
								merged_region = *region_value;
							if (InRange(instruction.region, function.regions.size()))
							{
								const Interval const_iv = ConstElementRangeInterval(
									function.regions[instruction.region.value]
								);
								if (const_iv.known)
									merged_region = merged_region.known
									                  ? IntersectIntervals(merged_region, const_iv)
									                  : const_iv;
							}
							if (merged_region.known)
								facts.intervals.Set(result_term, merged_region);
						}
					}
					if (proved)
					{
						const TermId unwrapped_index = UnwrapValuePreservingConvert(index, facts);
						TermId       matched_value   = InvalidTerm;
						for (const Facts::ElementFact& ef: facts.element_facts)
						{
							if (CanonicalAlias(ef.sequence, facts) != sequence)
								continue;
							const TermId ef_idx = UnwrapValuePreservingConvert(ef.index, facts);
							if (ef_idx == unwrapped_index)
							{
								matched_value = CanonicalAlias(ef.value, facts);
								break;
							}
							ProofQueryCache eq_cache = BeginProofQuery(facts);
							const AffineExpression diff = NormalizeAffineWithEqualitiesCached(
								unwrapped_index,
								ef_idx,
								facts,
								eq_cache
							);
							if ((diff.valid && diff.coefficients.empty()
							     && diff.constant.magnitude.IsZero())
							    || (ProvesTermLessEqual(unwrapped_index, ef_idx, facts, eq_cache)
							        && ProvesTermLessEqual(ef_idx, unwrapped_index, facts, eq_cache)))
							{
								matched_value = CanonicalAlias(ef.value, facts);
								break;
							}
						}
						if (matched_value != InvalidTerm && matched_value != result_term)
						{
							const Interval prev_iv = EvaluateTerm(matched_value, facts);
							if (prev_iv.known)
								facts.intervals.Set(result_term, prev_iv);
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{result_term, matched_value}
							);
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{matched_value, result_term}
							);
						}
						else if (facts.element_facts.size() < 16)
						{
							facts.element_facts.push_back(
								Facts::ElementFact{sequence, index, result_term, instruction.region}
							);
						}
						TryInstantiateForallsForIndex(sequence, index, result_term, facts);
					}
				}
			}
			if (instruction.operation == VerificationOperation::SubSlice
			    && instruction.operand_count == 3)
			{
				const TermId sequence = CanonicalAlias(OperandTerm(function, instruction, 0), facts);
				const TermId start    = CanonicalAlias(OperandTerm(function, instruction, 1), facts);
				const TermId end      = CanonicalAlias(OperandTerm(function, instruction, 2), facts);
				const VerificationType* sequence_type = Type(sequence);
				const Interval start_iv = EvaluateTerm(start, facts);
				const Interval end_iv   = EvaluateTerm(end, facts);

				VerificationTypeId usize_type = VerificationTypeId::Invalid();
				for (std::size_t idx = 0; idx < m_module.types.size(); ++idx)
				{
					const VerificationType& t = m_module.types[idx];
					if (t.kind == VerificationTypeKind::Integer && !t.is_signed
					    && t.bit_width == 64 && m_module.String(t.name) == "usize")
					{
						usize_type = VerificationTypeId::FromIndex(static_cast<std::uint32_t>(idx));
						break;
					}
				}
				const Term* start_node = m_terms.Get(start);
				const Term* end_node   = m_terms.Get(end);
				if (!usize_type)
					usize_type = end_node ? end_node->type : VerificationTypeId::Invalid();

				auto as_usize = [&](TermId t, const Term* node) -> TermId
				{
					if (!node || !usize_type || node->type == usize_type)
						return t;
					if (node->operation == TermOperation::Constant && !node->is_negative)
						return m_terms.Intern(Term{
							TermOperation::Constant,
							InvalidTerm,
							InvalidTerm,
							usize_type,
							function.id,
							PlaceId::Invalid(),
							node->value,
							false,
						});
					return m_terms.Intern(Term{
						TermOperation::Convert,
						t,
						InvalidTerm,
						usize_type,
						function.id,
						PlaceId::Invalid(),
						0,
						false,
					});
				};
				const TermId start_usize = as_usize(start, start_node);
				const TermId end_usize   = as_usize(end, end_node);
				const TermId seq_len     = usize_type ? m_terms.Intern(Term{
                                                        TermOperation::Length,
                                                        sequence,
                                                        InvalidTerm,
                                                        usize_type,
                                                        function.id,
                                                        PlaceId::Invalid(),
                                                        0,
                                                        false,
                                                    })
				                                      : InvalidTerm;

				const bool start_le_end =
					ProvesTermLessEqual(start, end, facts)
					|| (start_usize != start || end_usize != end
					        ? ProvesTermLessEqual(start_usize, end_usize, facts)
					        : false)
					|| (start_iv.known && end_iv.known && start_iv.upper <= end_iv.lower);
				const Interval seq_len_iv = EvaluateLength(sequence, facts);
				bool           end_le_len = false;
				if (sequence_type)
				{
					if (sequence_type->kind == VerificationTypeKind::Array)
						end_le_len = end_iv.known && end_iv.lower >= 0
						          && end_iv.upper
						                 <= static_cast<Int128>(sequence_type->array_length);
					else
						end_le_len =
							ProvesTermAtMostLength(end, sequence, facts)
							|| (seq_len != InvalidTerm && ProvesTermLessEqual(end, seq_len, facts))
							|| (end_usize != end
							    && (ProvesTermAtMostLength(end_usize, sequence, facts)
							        || (seq_len != InvalidTerm
							            && ProvesTermLessEqual(end_usize, seq_len, facts))))
							|| (end_iv.known && end_iv.lower >= 0 && seq_len_iv.known
							    && end_iv.upper <= seq_len_iv.lower);
				}
				const bool proved = start_le_end && end_le_len;
				if (emit)
				{
					bool               sub_proved = proved;
					SmtFallbackOutcome sub_smt;
					const Interval     sub_len_check =
						sequence_type
							? (sequence_type->kind == VerificationTypeKind::Array
								   ? Interval::Exact(
										 static_cast<Int128>(sequence_type->array_length)
									 )
								   : seq_len_iv)
							: Interval::Unknown();
					const bool raw_sub_interval =
						sequence_type && start_iv.known && end_iv.known && sub_len_check.known
						&& start_iv.lower >= 0 && start_iv.upper <= end_iv.lower
						&& end_iv.upper <= sub_len_check.lower;
					if ((!sub_proved || (m_options.strict_kernel && !raw_sub_interval))
					    && sequence_type)
						sub_smt =
							TrySmtSubSliceFallback(sequence, start, end, *sequence_type, facts);
					sub_proved = sub_proved || sub_smt.proved;
					ProofWitness pw;
					if (AttachSmtProof(pw, sub_smt))
					{
					}
					else if (sub_proved && sequence_type && start_iv.known && end_iv.known)
					{
						const Interval len_iv =
							sequence_type->kind == VerificationTypeKind::Array
								? Interval::Exact(static_cast<Int128>(sequence_type->array_length))
								: seq_len_iv;
						if (len_iv.known && start_iv.lower >= 0 && start_iv.upper <= end_iv.lower
						    && end_iv.upper <= len_iv.lower)
						{
							pw.kind      = ProofWitnessKind::IntervalArithmetic;
							pw.lhs       = KernelInterval{start_iv.lower, start_iv.upper};
							pw.rhs       = KernelInterval{end_iv.lower, end_iv.upper};
							pw.third     = KernelInterval{len_iv.lower, len_iv.upper};
							pw.has_rhs   = true;
							pw.has_third = true;
						}
						else
							pw.rule_name = "relational_subslice";
					}
					else
						pw.rule_name = "relational_subslice";
					const char* detail =
						!start_le_end
							? "add a `requires` clause, branch, or invariant proving `start <= end`"
							: "add a `requires` clause, branch, or invariant proving `end <= .len`";
					Obligation(
						VerificationObligationKind::SubSliceInBounds,
						instruction.origin,
						sub_proved,
						"cannot establish that this sub-slice range is in bounds",
						detail,
						std::move(sub_smt.counterexample),
						std::move(pw)
					);
				}
				if (instruction.result)
				{
					const TermId result_term = m_terms.ForValue(function.id, instruction.result);
					const bool   end_is_seq_len =
						end_node && end_node->operation == TermOperation::Length
						&& CanonicalAlias(end_node->left, facts) == sequence;
					bool start_lt_end =
						(start_iv.known && end_iv.known && start_iv.upper < end_iv.lower)
						|| (end_is_seq_len && ProvesTermBelowLength(start, sequence, facts));
					if (!start_lt_end)
					{
						for (const auto& lt: facts.less_than)
						{
							if ((ProvesTermLessEqual(start, lt.first, facts)
							     && ProvesTermLessEqual(lt.second, end, facts))
							    || (ProvesTermLessEqual(start_usize, lt.first, facts)
							        && ProvesTermLessEqual(lt.second, end_usize, facts)))
							{
								start_lt_end = true;
								break;
							}
						}
					}

					TermId           diff_term = InvalidTerm;
					Interval         len_iv    = Interval::Unknown();
					AffineExpression diff_affine;
					{
						ProofQueryCache diff_cache = BeginProofQuery(facts);
						diff_affine = NormalizeAffineWithEqualitiesCached(
							end_usize,
							start_usize,
							facts,
							diff_cache
						);
					}
					if (diff_affine.valid && diff_affine.coefficients.empty()
					    && !diff_affine.constant.negative
					    && diff_affine.constant.magnitude.high == 0)
					{
						const std::uint64_t exact = diff_affine.constant.magnitude.low;
						if (usize_type)
							diff_term = m_terms.Intern(Term{
								TermOperation::Constant,
								InvalidTerm,
								InvalidTerm,
								usize_type,
								function.id,
								PlaceId::Invalid(),
								exact,
								false,
							});
						len_iv = Interval::Exact(static_cast<Int128>(exact));
					}
					else if (diff_affine.valid && diff_affine.coefficients.size() == 1
					         && diff_affine.coefficients[0].coefficient == 1
					         && diff_affine.constant.magnitude.IsZero())
					{
						diff_term = CanonicalAlias(diff_affine.coefficients[0].term, facts);
						len_iv    = EvaluateTerm(diff_term, facts);
					}
					else
					{
						if (start_iv.known && start_iv.lower == 0 && start_iv.upper == 0)
							diff_term = end_usize;
						else if (usize_type)
							diff_term = m_terms.Intern(Term{
								TermOperation::Subtract,
								end_usize,
								start_usize,
								usize_type,
								function.id,
								PlaceId::Invalid(),
								0,
								false,
							});
						if (end_iv.known && start_iv.known)
						{
							const auto lo = Sub128(end_iv.lower, start_iv.upper);
							const auto hi = Sub128(end_iv.upper, start_iv.lower);
							if (lo && hi)
								len_iv = Interval{
									true,
									std::max<Int128>(0, *lo),
									std::max<Int128>(0, *hi),
								};
						}
					}

					if (!len_iv.known && start_le_end)
						len_iv = Interval{
							true,
							0,
							static_cast<Int128>(std::numeric_limits<std::uint64_t>::max()),
						};
					if (len_iv.known)
					{
						if (len_iv.lower < 0)
							len_iv.lower = 0;
						if (start_lt_end && len_iv.lower < 1)
							len_iv.lower = 1;
						if (sequence_type && sequence_type->kind == VerificationTypeKind::Array)
							len_iv = IntersectIntervals(
								len_iv,
								Interval{
									true,
									0,
									static_cast<Int128>(sequence_type->array_length),
								}
							);
						else if (seq_len_iv.known && seq_len_iv.upper >= 0)
							len_iv = IntersectIntervals(
								len_iv,
								Interval{true, 0, seq_len_iv.upper}
							);
						if (len_iv.known)
							facts.length_intervals.Set(result_term, len_iv);
					}
					if (start_lt_end)
						facts.minimum_lengths.Set(result_term, 1);
					if (diff_term != InvalidTerm)
						facts.length_sources.Set(result_term, diff_term);
					if (usize_type)
					{
						const TermId result_len = m_terms.Intern(Term{
							TermOperation::Length,
							result_term,
							InvalidTerm,
							usize_type,
							function.id,
							PlaceId::Invalid(),
							0,
							false,
						});
						if (diff_term != InvalidTerm && diff_term != result_len)
						{
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{result_len, diff_term}
							);
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{diff_term, result_len}
							);
						}
						if (seq_len != InvalidTerm && seq_len != result_len)
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{result_len, seq_len}
							);
					}
				}
			}
			if (instruction.operation == VerificationOperation::Phi && instruction.result)
			{
				const TermId phi_term = m_terms.ForValue(function.id, instruction.result);
				Interval     joined   = Interval::Unknown();
				bool         first    = true;
				for (std::uint32_t index = instruction.first_phi_input;
				     index < instruction.first_phi_input + instruction.phi_input_count;
				     ++index)
				{
					const TermId   input = m_terms.ForValue(function.id, function.phi_inputs[index].value);
					const Interval value = EvaluateTerm(input, facts);
					joined               = first ? value : JoinIntervals(joined, value);
					first                = false;
				}
				if (const Interval* pre = facts.intervals.Get(phi_term); pre && pre->known)
					joined = joined.known ? IntersectIntervals(*pre, joined) : *pre;
				if (joined.known)
					facts.intervals.Set(phi_term, joined);
			}
			if (instruction.operation == VerificationOperation::AllocateAutomatic)
			{
				const TermId extent = CanonicalAlias(OperandTerm(function, instruction, 0), facts);
				const TermId place  = m_terms.Place(function.id, instruction.place);
				facts.live_places.Set(place, 1);
				const Interval value = EvaluateTerm(extent, facts);
				if (value.known)
					facts.length_intervals.Set(place, value);
				facts.length_sources.Set(place, extent);
				if (instruction.region)
				{
					facts.region_intervals.Set(instruction.region.value, Interval::Exact(0));
					++m_result.statistics.region_range_updates;
				}
				const Term* extent_term = m_terms.Get(extent);
				if (extent_term && extent_term->operation == TermOperation::Add
				    && !extent_term->is_wrapping)
				{
					const Interval addition = EvaluateTerm(extent_term->right, facts);
					if (addition.known && addition.lower > 0)
						facts.less_than_length.Set(CanonicalAlias(extent_term->left, facts), place);
				}
				const VerificationType* array_type = Type(instruction.type);
				if (array_type && array_type->element)
					AddZeroInitForall(
						function,
						instruction.place,
						extent,
						array_type->element,
						facts
					);
				std::optional<std::uint64_t> element_size;
				if (array_type)
					element_size = AutomaticElementSizeUpperBound(array_type->element, m_module);
				// Arithmetic inside the extent has its own checked-arithmetic
				// obligations.  The byte-size obligation asks a different question:
				// whether every value representable by the already-typed extent can be
				// multiplied by the element storage size in usize.  Falling back to the
				// declared domain avoids a second, cascading diagnostic when (for
				// example) a u32 `count + 1` has not yet been proved, while remaining
				// conservative for usize-sized extents and narrower targets.
				Interval allocation_extent = value;
				if (!allocation_extent.known)
					if (const VerificationType* extent_type = Type(extent))
						allocation_extent = DeclaredInterval(*extent_type);
				const bool allocation_fits =
					allocation_extent.known && allocation_extent.lower >= 0
					&& FitsNonnegativeU64(allocation_extent.upper) && element_size
					&& (*element_size == 0
					    || static_cast<std::uint64_t>(allocation_extent.upper)
					           <= std::numeric_limits<std::uint64_t>::max() / *element_size);
				if (emit)
				{
					ProofWitness pw;
					if (allocation_fits && allocation_extent.known && allocation_extent.lower >= 0
					    && element_size)
					{
						pw.kind         = ProofWitnessKind::IntervalArithmetic;
						pw.lhs          = KernelInterval{allocation_extent.lower, allocation_extent.upper};
						pw.element_size = *element_size;
					}
					else
						pw.rule_name = "allocation_size";
					Obligation(
						VerificationObligationKind::AutomaticAllocationFits,
						ValueOrigin(
							function,
							function.operands[instruction.first_operand]
						),
						allocation_fits,
						"cannot establish that runtime array allocation size fits usize",
						"bound the extent so extent * element storage size is at most usize.max",
						{},
						std::move(pw)
					);
				}
			}
			if (instruction.operation == VerificationOperation::Store && instruction.region)
			{
				const TermId region = instruction.region.value;
				if (instruction.operand_count == 2)
				{
					const ValueId target_val = function.operands[instruction.first_operand];
					TermId        written_seq   = InvalidTerm;
					TermId        written_index = InvalidTerm;
					if (InRange(target_val, function.values.size())
					    && InRange(
							function.values[target_val.value].definition,
							function.instructions.size()
						))
					{
						const VerificationInstruction& def =
							function.instructions[function.values[target_val.value].definition.value];
						if (def.operation == VerificationOperation::Index && def.operand_count == 2)
						{
							// Only preserve sibling-index element facts on `instruction.region`
							// when the indexed base is a direct unshifted view of the region
							// (not an offset `SubSlice`, `Phi`, `Call`, etc., whose index `0`
							// may alias a nonzero index of `instruction.region`).
							auto is_direct_unshifted_base = [&](const auto& self, ValueId v, int depth) -> bool
							{
								if (depth > 8 || !InRange(v, function.values.size()))
									return false;
								const InstructionId did = function.values[v.value].definition;
								if (!InRange(did, function.instructions.size()))
									return false;
								const VerificationInstruction& base_def =
									function.instructions[did.value];
								if (base_def.operation == VerificationOperation::Load
								    || base_def.operation == VerificationOperation::Parameter
								    || base_def.operation == VerificationOperation::AllocateAutomatic)
									return true;
								if (base_def.operation == VerificationOperation::Member
								    && base_def.operand_count == 1)
									return self(
										self,
										function.operands[base_def.first_operand],
										depth + 1
									);
								return false;
							};
							if (is_direct_unshifted_base(
									is_direct_unshifted_base,
									function.operands[def.first_operand],
									0
								))
							{
								written_seq = CanonicalAlias(OperandTerm(function, def, 0), facts);
								written_index =
									CanonicalAlias(OperandTerm(function, def, 1), facts);
							}
						}
					}
					if (!facts.element_facts.empty())
					{
						SmallVector<Facts::ElementFact, 16> kept_elements;
						bool                                removed_any = false;
						for (const Facts::ElementFact& ef: facts.element_facts)
						{
							if (ef.region != instruction.region)
							{
								kept_elements.push_back(ef);
								continue;
							}
							const bool provably_distinct =
								written_seq != InvalidTerm && written_index != InvalidTerm
								&& ef.sequence == written_seq
								&& (ProveStrictLess(ef.index, written_index, facts)
								    || ProveStrictLess(written_index, ef.index, facts));
							if (provably_distinct)
								kept_elements.push_back(ef);
							else
								removed_any = true;
						}
						if (removed_any)
							facts.element_facts.ReplaceWith(std::move(kept_elements));
					}
					UpdateForallsOnElementStore(
						function,
						instruction.region,
						written_seq,
						written_index,
						facts
					);
					{
						const auto& aliases = MayAliasRegions(function, instruction.region);
						if (aliases.empty())
							InvalidateMemoryFactsForRegion(instruction.region, facts);
						else
							for (RegionId alias_reg: aliases)
								InvalidateMemoryFactsForRegion(alias_reg, facts);
					}
					const TermId source = CanonicalAlias(OperandTerm(function, instruction, 1), facts);
					if (written_seq != InvalidTerm && written_index != InvalidTerm
					    && facts.element_facts.size() < 16)
					{
						TermId stored_val = source;
						if (!m_terms.IsStableExpression(stored_val))
						{
							for (auto it = std::lower_bound(
									 facts.less_equal.begin(),
									 facts.less_equal.end(),
									 std::pair<TermId, TermId>{source, InvalidTerm}
								 );
							     it != facts.less_equal.end() && it->first == source;
							     ++it)
							{
								if (m_terms.IsStableExpression(it->second)
								    && std::binary_search(
										   facts.less_equal.begin(),
										   facts.less_equal.end(),
										   std::pair<TermId, TermId>{it->second, source}
									   ))
								{
									stored_val = it->second;
									break;
								}
							}
						}
						facts.element_facts.push_back(Facts::ElementFact{
							written_seq,
							written_index,
							stored_val,
							instruction.region,
						});
					}
					const Interval value = EvaluateTerm(source, facts);
					const Interval* previous = facts.region_intervals.Get(region);
					if (previous && previous->known && value.known)
					{
						facts.region_intervals.Set(region, JoinIntervals(*previous, value));
						++m_result.statistics.region_range_updates;
					}
					else
						facts.region_intervals.Erase(region);
					// Also invalidate any OTHER region that may alias `instruction.region`
					// (e.g. non-`noalias` slice params or local sub-slices aliasing a local array).
					for (RegionId alias_reg: MayAliasRegions(function, instruction.region))
					{
						if (alias_reg == instruction.region)
							continue;
						InvalidateSingleRegion(alias_reg, facts);
					}
					if (!function.unknown_alias_regions.empty()
					    && InRange(instruction.region, function.regions.size())
					    && function.regions[instruction.region.value].kind
					           != VerificationRegionKind::Global)
						InvalidateAddressTakenPlaces(function, facts);
				}
				else if (instruction.operand_count == 1
				         && InRange(instruction.place, function.places.size())
				         && (function.places[instruction.place.value].kind
				                 == VerificationPlaceKind::Aggregate
				             || function.places[instruction.place.value].kind
				                    == VerificationPlaceKind::Slice))
				{
					InvalidateRegionAndAliases(function, instruction.region, facts);
				}
			}
			if ((instruction.operation == VerificationOperation::Discard
			     || instruction.operation == VerificationOperation::VectorStore
			     || instruction.operation == VerificationOperation::WideStore)
			    && instruction.effect_count > 0)
			{
				for (std::uint32_t effect_index = instruction.first_effect;
				     effect_index < instruction.first_effect + instruction.effect_count;
				     ++effect_index)
				{
					const VerificationEffect& effect = function.effects[effect_index];
					if (effect.kind == VerificationEffectKind::WriteRegion && effect.region)
						InvalidateRegionAndAliases(function, effect.region, facts);
					else if (effect.kind == VerificationEffectKind::WritePlace && effect.place)
					{
						const TermId target = m_terms.Place(function.id, effect.place);
						ReparentAliases(facts, target);
						ForgetPlace(facts, m_terms.BeginDependencyQuery(function.id, effect.place));
						if (effect.region)
							InvalidateRegionAndAliases(function, effect.region, facts);
					}
					else if (effect.kind == VerificationEffectKind::UnknownWrite)
					{
						for (TermId r: facts.region_intervals.Keys())
							facts.region_intervals.Erase(r);
						facts.element_facts.clear();
						facts.forall_facts.clear();
						facts.disjunctions.clear();
						InvalidateAddressTakenPlaces(function, facts);
						if (!instruction.in_unsafe)
							m_result.supported = false;
					}
				}
			}
			if (instruction.operation == VerificationOperation::Store
			    && (!instruction.place || instruction.effect_count > 0))
			{
				for (std::uint32_t effect_index = instruction.first_effect;
				     effect_index < instruction.first_effect + instruction.effect_count;
				     ++effect_index)
				{
					const VerificationEffect& effect = function.effects[effect_index];
					if (effect.kind == VerificationEffectKind::WritePlace && effect.place
					    && effect.place != instruction.place)
					{
						const TermId target = m_terms.Place(function.id, effect.place);
						ReparentAliases(facts, target);
						ForgetPlace(facts, m_terms.BeginDependencyQuery(function.id, effect.place));
					}
					else if (effect.kind == VerificationEffectKind::UnknownWrite)
					{
						for (TermId region: facts.region_intervals.Keys())
							facts.region_intervals.Erase(region);
						facts.element_facts.clear();
						facts.forall_facts.clear();
						facts.disjunctions.clear();
						InvalidateAddressTakenPlaces(function, facts);
						if (!instruction.in_unsafe)
							m_result.supported = false;
					}
				}
			}
			if (instruction.operation == VerificationOperation::Store && instruction.place
			    && instruction.operand_count == 1)
			{
				const ValueId source_value =
					function.operands[instruction.first_operand + instruction.operand_count - 1];
				const TermId source = m_terms.ForValue(function.id, source_value);
				const TermId target = m_terms.Place(function.id, instruction.place);
				// Parameter materialization is an IR construction detail.  The entry
				// facts already describe the formal place; treating this as a source
				// assignment would erase bound length and relation facts at calls.
				if (OriginIs(instruction.origin, OriginKind::Synthesized) && source == target)
					return;

				const bool  target_is_live = facts.live_places.Get(target) != nullptr;
				const Term* source_node    = m_terms.Get(source);
				const Term* target_node    = m_terms.Get(target);

				// O(1) equivalence-class fast path for pure Place-to-Place alias stores
				// (`const T v_k = v_{k-1};` or `var T y = x;`). Avoids duplicating
				// pairwise `less_equal` edges and full `ReduceFacts` scans.
				if (source_node && target_node
				    && source_node->operation == TermOperation::Place
				    && source_node->type == target_node->type && source != target)
				{
					const TermId source_root = CanonicalAlias(source, facts);
					if (source_root != target && !facts.value_sources.Get(source_root))
					{
						if (target_is_live)
						{
							auto recurrence_position = std::lower_bound(
								facts.recurrence_updates.begin(),
								facts.recurrence_updates.end(),
								target,
								[](const Facts::RecurrenceUpdate& update, TermId term)
								{ return update.term < term; }
							);
							Facts::RecurrenceUpdate recurrence{target, 0, false};
							if (recurrence_position != facts.recurrence_updates.end()
							    && recurrence_position->term == target)
								*recurrence_position = recurrence;
							else
								facts.recurrence_updates.insert(recurrence_position, recurrence);

							const TermArena::DependencyQuery dependency =
								m_terms.BeginDependencyQuery(function.id, instruction.place);
							ReparentAliases(facts, target);
							ForgetPlace(facts, dependency);
						}
						const TermId root = CanonicalAlias(source, facts);
						if (root != target)
							facts.aliases.Set(target, root);
						facts.live_places.Set(target, 1);
						facts.live_places.Set(root, 1);
						return;
					}
				}

				TermId symbolic_source = source;
				if (!m_terms.IsStableExpression(source))
				{
					BoundedTermRewrite source_rewrite;
					symbolic_source = ResolveValueSources(source, facts, source_rewrite);
					if (symbolic_source == InvalidTerm)
						symbolic_source = source;
				}
				const TermId     canonical_source = CanonicalAlias(source, facts);
				const VerificationType* stored_target_type = Type(target);
				const bool       target_is_float  = stored_target_type
				                                 && stored_target_type->kind == VerificationTypeKind::Float;
				const Interval   value            = EvaluateTerm(source, facts);
				const FloatRange float_range      = target_is_float
				                                      ? EvaluateFloatTerm(source, facts)
				                                      : FloatRange::Unknown();
				const bool       nonzero          = IsKnownNonzero(source, facts);
				const Congruence congruence       = EvaluateCongruence(source, facts);
				SmallVector<Int128, 8> preserved_not_equal;
				for (const auto& entry: facts.not_equal_const)
					if (entry.first == canonical_source)
						preserved_not_equal.push_back(entry.second);
				std::optional<std::int64_t> live_assignment_delta;
				if (target_is_live)
				{
					auto recurrence_position = std::lower_bound(
						facts.recurrence_updates.begin(),
						facts.recurrence_updates.end(),
						target,
						[](const Facts::RecurrenceUpdate& update, TermId term)
						{ return update.term < term; }
					);
					Facts::RecurrenceUpdate recurrence{target, 0, true};
					if (recurrence_position != facts.recurrence_updates.end()
					    && recurrence_position->term == target)
						recurrence = *recurrence_position;
					auto constant_delta = [&](TermId term, std::int64_t sign)
						-> std::optional<std::int64_t>
					{
						const Term* node = m_terms.Get(term);
						if (!node || node->operation != TermOperation::Constant)
							return std::nullopt;
						const Int128 raw = ConstantTermValue(*node);
						const Int128 signed_delta = sign < 0 ? -raw : raw;
						if (signed_delta < std::numeric_limits<std::int64_t>::min()
						    || signed_delta > std::numeric_limits<std::int64_t>::max())
							return std::nullopt;
						return static_cast<std::int64_t>(signed_delta);
					};
					std::optional<std::int64_t> assignment_delta;
					if (canonical_source == target)
						assignment_delta = 0;
					else if (source_node && !source_node->is_wrapping)
					{
						if (source_node->operation == TermOperation::Add)
						{
							if (CanonicalAlias(source_node->left, facts) == target)
								assignment_delta = constant_delta(source_node->right, 1);
							else if (CanonicalAlias(source_node->right, facts) == target)
								assignment_delta = constant_delta(source_node->left, 1);
						}
						else if (source_node->operation == TermOperation::Subtract
						         && CanonicalAlias(source_node->left, facts) == target)
							assignment_delta = constant_delta(source_node->right, -1);
					}
					live_assignment_delta = assignment_delta;
					if (!assignment_delta || !recurrence.valid
					    || (*assignment_delta > 0
					        && recurrence.delta
					               > std::numeric_limits<std::int64_t>::max() - *assignment_delta)
					    || (*assignment_delta < 0
					        && recurrence.delta
					               < std::numeric_limits<std::int64_t>::min() - *assignment_delta))
						recurrence.valid = false;
					else
						recurrence.delta += *assignment_delta;
					if (recurrence_position != facts.recurrence_updates.end()
					    && recurrence_position->term == target)
						*recurrence_position = recurrence;
					else
						facts.recurrence_updates.insert(recurrence_position, recurrence);
				}
				const TermArena::DependencyQuery dependency =
					m_terms.BeginDependencyQuery(function.id, instruction.place);
				// If a live place is updated from an expression mentioning itself
				// (e.g. `x = x + 1`), rewrite self-references through an existing alias
				// (such as `old(x)` or a saved local copy) BEFORE `ReparentAliases` +
				// `ForgetPlace` erase the place, so `x == old(x) + 1` is preserved.
				TermId rewritten_canonical_source = canonical_source;
				TermId saved_alias                = InvalidTerm;
				if (target_is_live)
				{
					const TermId canonical_target = CanonicalAlias(target, facts);
					if (canonical_target != target)
						saved_alias = canonical_target;
					else
					{
						for (TermId alias: facts.aliases.Keys())
							if (const TermId* root = facts.aliases.Get(alias);
							    root && *root == target && alias != target)
							{
								saved_alias = alias;
								break;
							}
					}
					if (saved_alias == InvalidTerm)
					{
						for (const auto& [lhs, rhs]: facts.less_equal)
						{
							if (lhs != target || rhs == target)
								continue;
							if (!m_terms.IsStableExpression(rhs)
							    || m_terms.DependsOn(rhs, dependency))
								continue;
							if (std::binary_search(
									facts.less_equal.begin(),
									facts.less_equal.end(),
									std::pair<TermId, TermId>{rhs, target}
								))
							{
								saved_alias = rhs;
								break;
							}
						}
					}
				}
				if (target_is_live && saved_alias != InvalidTerm
				    && m_terms.DependsOn(canonical_source, dependency))
				{
					Substitution sub;
					sub.Add(PlaceKey{function.id, instruction.place}, saved_alias);
					BoundedTermRewrite self_rewrite;
					const TermId       rewritten = SubstituteSummaryTerm(
                        canonical_source,
                        function.id,
                        sub,
                        self_rewrite,
                        true
                    );
					if (rewritten != InvalidTerm && !m_terms.DependsOn(rewritten, dependency))
						rewritten_canonical_source = rewritten;
				}
				SmallVector<TermId, 16> preserved_upper_bounds;
				SmallVector<TermId, 8>  preserved_lower_bounds;
				SmallVector<TermId, 8>  preserved_strict_upper_bounds;
				SmallVector<TermId, 8>  preserved_strict_lower_bounds;
				{
					auto resolve_bound = [&](TermId term) -> TermId
					{
						term = CanonicalAlias(term, facts);
						if (m_terms.DependsOn(term, dependency) && saved_alias != InvalidTerm)
						{
							if (term == target)
								return saved_alias;
							Substitution sub;
							sub.Add(PlaceKey{function.id, instruction.place}, saved_alias);
							BoundedTermRewrite rw;
							const TermId       rewritten =
								SubstituteSummaryTerm(term, function.id, sub, rw, true);
							if (rewritten != InvalidTerm && !m_terms.DependsOn(rewritten, dependency))
								return rewritten;
						}
						return term;
					};
					for (const auto& rel: facts.less_equal)
						if (CanonicalAlias(rel.second, facts) == canonical_source)
						{
							const TermId lb = resolve_bound(rel.first);
							if (m_terms.IsStableExpression(lb)
							    && !m_terms.DependsOn(lb, dependency)
							    && preserved_lower_bounds.size() < 8)
								InsertSortedUnique(preserved_lower_bounds, lb);
						}
					for (const auto& rel: facts.less_than)
						if (CanonicalAlias(rel.first, facts) == canonical_source)
						{
							const TermId ub = resolve_bound(rel.second);
							if (m_terms.IsStableExpression(ub)
							    && !m_terms.DependsOn(ub, dependency)
							    && preserved_strict_upper_bounds.size() < 8)
								InsertSortedUnique(preserved_strict_upper_bounds, ub);
						}
					SmallVector<TermId, 32> pending;
					SmallVector<TermId, 32> visited;
					pending.push_back(canonical_source);
					source_node = m_terms.Get(source);
					if (source_node && !source_node->is_wrapping
					    && source_node->operation == TermOperation::Add)
					{
						const Term add_copy = *source_node;
						// Monotone additive self-update (`target = target + rhs`):
						// if `target <= ub` and `rhs <= U` (U >= 0), then `target_new <= ub + U`.
						// If `lb <= target` and `rhs >= 0`, then `lb <= target_new`.
						if (target_is_live)
						{
							TermId delta_term = InvalidTerm;
							if (CanonicalAlias(add_copy.left, facts) == target)
								delta_term = add_copy.right;
							else if (CanonicalAlias(add_copy.right, facts) == target)
								delta_term = add_copy.left;
							if (delta_term != InvalidTerm
							    && !m_terms.DependsOn(delta_term, dependency))
							{
								const Interval delta_iv = EvaluateTerm(delta_term, facts);
								const Term*    target_t = m_terms.Get(target);
								if (target_t && delta_iv.known && delta_iv.upper >= 0
								    && delta_iv.upper
								           <= static_cast<Int128>(
											   std::numeric_limits<std::uint64_t>::max()
										   ))
								{
									const VerificationTypeId target_tid = target_t->type;
									const std::uint64_t      delta_hi =
										static_cast<std::uint64_t>(delta_iv.upper);
									for (const auto& rel: facts.less_equal)
									{
										if (preserved_upper_bounds.size() >= 16)
											break;
										if (CanonicalAlias(rel.first, facts) != target)
											continue;
										const TermId ub = CanonicalAlias(rel.second, facts);
										const Term*  ub_node = m_terms.Get(ub);
										if (!ub_node || ub == target
										    || ub_node->operation == TermOperation::Constant
										    || !m_terms.IsStableExpression(ub)
										    || m_terms.DependsOn(ub, dependency))
											continue;
										TermId shifted_ub = ub;
										if (delta_hi > 0)
										{
											const TermId k_const = m_terms.Intern(Term{
												TermOperation::Constant,
												InvalidTerm,
												InvalidTerm,
												target_tid,
												function.id,
												PlaceId::Invalid(),
												delta_hi,
												false,
											});
											shifted_ub = SimplifyAdditiveTerm(m_terms.Intern(Term{
												TermOperation::Add,
												ub,
												k_const,
												target_tid,
												function.id,
												PlaceId::Invalid(),
												0,
												false,
											}));
										}
										if (shifted_ub != InvalidTerm
										    && m_terms.IsStableExpression(shifted_ub)
										    && !m_terms.DependsOn(shifted_ub, dependency))
											InsertSortedUnique(preserved_upper_bounds, shifted_ub);
									}
								}
								if (delta_iv.known && delta_iv.lower >= 0)
								{
									for (const auto& rel: facts.less_equal)
									{
										if (preserved_lower_bounds.size() >= 8)
											break;
										if (CanonicalAlias(rel.second, facts) != target)
											continue;
										const TermId lb      = CanonicalAlias(rel.first, facts);
										const Term*  lb_node = m_terms.Get(lb);
										if (!lb_node || lb == target
										    || lb_node->operation == TermOperation::Constant
										    || !m_terms.IsStableExpression(lb)
										    || m_terms.DependsOn(lb, dependency))
											continue;
										InsertSortedUnique(preserved_lower_bounds, lb);
									}
								}
							}
						}
						const Term* l_const = m_terms.Get(add_copy.left);
						const Term* r_const = m_terms.Get(add_copy.right);
						const bool  r_pos_const =
							r_const && r_const->operation == TermOperation::Constant
							&& !r_const->is_negative && r_const->value >= 1;
						const bool l_pos_const =
							l_const && l_const->operation == TermOperation::Constant
							&& !l_const->is_negative && l_const->value >= 1;
						const bool r_is_one = r_pos_const && r_const->value == 1;
						const bool l_is_one = l_pos_const && l_const->value == 1;
						TermId     base     = InvalidTerm;
						if (r_pos_const)
							base = CanonicalAlias(add_copy.left, facts);
						else if (l_pos_const)
							base = CanonicalAlias(add_copy.right, facts);
						if (base != InvalidTerm)
						{
							const TermId base_resolved = resolve_bound(base);
							if (m_terms.IsStableExpression(base_resolved)
							    && !m_terms.DependsOn(base_resolved, dependency)
							    && preserved_strict_lower_bounds.size() < 8)
								InsertSortedUnique(preserved_strict_lower_bounds, base_resolved);
							for (const auto& rel: facts.less_equal)
								if (CanonicalAlias(rel.second, facts) == base)
								{
									const TermId lb = resolve_bound(rel.first);
									if (m_terms.IsStableExpression(lb)
									    && !m_terms.DependsOn(lb, dependency)
									    && preserved_strict_lower_bounds.size() < 8)
										InsertSortedUnique(preserved_strict_lower_bounds, lb);
								}
						}
						if (r_is_one || l_is_one)
							for (const auto& rel: facts.less_than)
								if (CanonicalAlias(rel.first, facts) == base)
								{
									TermId ub = resolve_bound(rel.second);
									if (m_terms.DependsOn(ub, dependency))
									{
										ProofQueryCache  ub_cache = BeginProofQuery(facts);
										const auto&      af_ub = GetTermAffine(ub, facts, ub_cache);
										if (af_ub.expr.valid
										    && af_ub.expr.constant.magnitude.IsZero()
										    && af_ub.expr.coefficients.size() == 1
										    && af_ub.expr.coefficients[0].coefficient == 1)
											ub = resolve_bound(af_ub.expr.coefficients[0].term);
									}
									if (m_terms.IsStableExpression(ub)
									    && !m_terms.DependsOn(ub, dependency)
									    && preserved_upper_bounds.size() < 16)
										InsertSortedUnique(preserved_upper_bounds, ub);
								}
					}
					source_node = m_terms.Get(source);
					if (source_node && !source_node->is_wrapping
					    && source_node->operation == TermOperation::Subtract)
					{
						const Term     sub_copy = *source_node;
						const Interval rhs_iv   = EvaluateTerm(sub_copy.right, facts);
						if (rhs_iv.known && rhs_iv.lower >= 0)
						{
							const TermId lhs_base = CanonicalAlias(sub_copy.left, facts);
							pending.push_back(lhs_base);
							if (m_terms.IsStableExpression(lhs_base)
							    && !m_terms.DependsOn(lhs_base, dependency))
								InsertSortedUnique(preserved_upper_bounds, lhs_base);
							if (rhs_iv.lower >= 1)
							{
								const TermId base_resolved = resolve_bound(lhs_base);
								if (m_terms.IsStableExpression(base_resolved)
								    && !m_terms.DependsOn(base_resolved, dependency)
								    && preserved_strict_upper_bounds.size() < 8)
									InsertSortedUnique(
										preserved_strict_upper_bounds,
										base_resolved
									);
								for (const auto& rel: facts.less_equal)
									if (CanonicalAlias(rel.first, facts) == lhs_base)
									{
										const TermId ub = resolve_bound(rel.second);
										if (m_terms.IsStableExpression(ub)
										    && !m_terms.DependsOn(ub, dependency)
										    && preserved_strict_upper_bounds.size() < 8)
											InsertSortedUnique(
												preserved_strict_upper_bounds,
												ub
											);
									}
							}
						}
					}
					while (!pending.empty() && visited.size() < 64
					       && preserved_upper_bounds.size() < 16)
					{
						const TermId current = CanonicalAlias(pending.back(), facts);
						pending.pop_back();
						if (std::find(visited.begin(), visited.end(), current) != visited.end())
							continue;
						visited.push_back(current);
						auto visit_edges = [&](const auto& edges)
						{
							for (auto it = std::lower_bound(
									 edges.begin(),
									 edges.end(),
									 std::pair<TermId, TermId>{current, InvalidTerm}
								 );
							     it != edges.end() && it->first == current;
							     ++it)
							{
								const TermId next = CanonicalAlias(it->second, facts);
								pending.push_back(next);
								if (m_terms.IsStableExpression(next)
								    && !m_terms.DependsOn(next, dependency)
								    && preserved_upper_bounds.size() < 16)
									InsertSortedUnique(preserved_upper_bounds, next);
							}
						};
						visit_edges(facts.less_equal);
						visit_edges(facts.less_than);
					}
				}
				std::optional<TermId> preserved_length;
				std::optional<TermId> preserved_at_most_length;
				source_node = m_terms.Get(source);
				if (source_node && source_node->operation == TermOperation::Length
				    && !m_terms.DependsOn(source_node->left, dependency))
					preserved_at_most_length = CanonicalAlias(source_node->left, facts);
				if (!facts.at_most_length.Empty())
				{
					facts.at_most_length.ForEach(
						[&](TermId bounded, TermId sequence)
						{
							if (!m_terms.DependsOn(sequence, dependency)
							    && ProvesTermLessEqualWithoutEvaluation(source, bounded, facts))
								preserved_at_most_length = CanonicalAlias(sequence, facts);
						}
					);
				}
				if (!facts.less_than_length.Empty())
				{
					facts.less_than_length.ForEach(
						[&](TermId bounded, TermId sequence)
						{
							if (!m_terms.DependsOn(sequence, dependency)
							    && ProvesTermLessEqualWithoutEvaluation(source, bounded, facts))
							{
								const TermId canon_seq   = CanonicalAlias(sequence, facts);
								preserved_length         = canon_seq;
								preserved_at_most_length = canon_seq;
							}
						}
					);
				}
				const VerificationType* target_type = Type(target);
				const bool              is_slice_store =
					target_type && target_type->kind == VerificationTypeKind::Slice;
				Interval                     preserved_slice_len = Interval::Unknown();
				std::optional<std::uint64_t> preserved_slice_min_len;
				std::optional<TermId>        preserved_slice_len_source;
				VerificationTypeId           slice_usize_type = VerificationTypeId::Invalid();
				if (is_slice_store)
				{
					for (std::size_t idx = 0; idx < m_module.types.size(); ++idx)
					{
						const VerificationType& t = m_module.types[idx];
						if (t.kind == VerificationTypeKind::Integer && !t.is_signed
						    && t.bit_width == 64 && m_module.String(t.name) == "usize")
						{
							slice_usize_type =
								VerificationTypeId::FromIndex(static_cast<std::uint32_t>(idx));
							break;
						}
					}
					preserved_slice_len = EvaluateLength(canonical_source, facts);
					if (const std::uint64_t* min_len =
					        facts.minimum_lengths.Get(canonical_source))
						preserved_slice_min_len = *min_len;
					if (const TermId* len_src = facts.length_sources.Get(canonical_source))
					{
						TermId canonical_len_src = CanonicalAlias(*len_src, facts);
						if (m_terms.DependsOn(canonical_len_src, dependency)
						    && saved_alias != InvalidTerm)
						{
							Substitution sub;
							sub.Add(PlaceKey{function.id, instruction.place}, saved_alias);
							BoundedTermRewrite rw;
							const TermId       rewritten =
								SubstituteSummaryTerm(canonical_len_src, function.id, sub, rw, true);
							if (rewritten != InvalidTerm
							    && !m_terms.DependsOn(rewritten, dependency))
								canonical_len_src = rewritten;
						}
						if (!m_terms.DependsOn(canonical_len_src, dependency))
							preserved_slice_len_source = canonical_len_src;
					}
					else if (const VerificationType* src_type = Type(canonical_source))
					{
						if ((src_type->kind == VerificationTypeKind::Slice
						     || src_type->kind == VerificationTypeKind::DynamicArray)
						    && slice_usize_type
						    && !m_terms.DependsOn(canonical_source, dependency))
						{
							preserved_slice_len_source = m_terms.Intern(Term{
								TermOperation::Length,
								canonical_source,
								InvalidTerm,
								slice_usize_type,
								function.id,
								PlaceId::Invalid(),
								0,
								false,
							});
						}
					}
				}
				SmallVector<Facts::ElementFact, 8> preserved_element_facts;
				for (const Facts::ElementFact& ef: facts.element_facts)
					if (CanonicalAlias(ef.value, facts) == canonical_source
					    && !m_terms.DependsOn(ef.sequence, dependency)
					    && !m_terms.DependsOn(ef.index, dependency)
					    && preserved_element_facts.size() < 8)
						preserved_element_facts.push_back(
							Facts::ElementFact{ef.sequence, ef.index, target, ef.region}
						);
				SmallVector<Facts::ForallFact, 8>            rewritten_foralls;
				SmallVector<std::pair<TermId, TermId>, 16>   rewritten_less_equal;
				SmallVector<std::pair<TermId, TermId>, 8>    rewritten_less_than;
				if (target_is_live && live_assignment_delta && *live_assignment_delta != 0
				    && *live_assignment_delta != std::numeric_limits<std::int64_t>::min()
				    && target_type && target_type->kind == VerificationTypeKind::Integer)
				{
					const bool          neg_delta = *live_assignment_delta < 0;
					const std::uint64_t abs_delta = static_cast<std::uint64_t>(
						neg_delta ? -*live_assignment_delta : *live_assignment_delta
					);
					if (const Term* target_t = m_terms.Get(target))
					{
						const VerificationTypeId target_type_id = target_t->type;
						const TermId delta_const = m_terms.Intern(Term{
							TermOperation::Constant,
							InvalidTerm,
							InvalidTerm,
							target_type_id,
							function.id,
							PlaceId::Invalid(),
							abs_delta,
							false,
						});
						const TermId inverse_term = m_terms.Intern(Term{
							neg_delta ? TermOperation::Add : TermOperation::Subtract,
							target,
							delta_const,
							target_type_id,
							function.id,
							PlaceId::Invalid(),
							0,
							false,
						});
						Substitution inv_sub;
						inv_sub.Add(PlaceKey{function.id, instruction.place}, inverse_term);
						for (const Facts::ForallFact& ff: facts.forall_facts)
						{
							const bool shadowed =
								ff.owner == function.id && ff.var_place == instruction.place;
							if (!m_terms.DependsOn(ff.lo, dependency)
							    && !m_terms.DependsOn(ff.hi, dependency)
							    && (shadowed || !m_terms.DependsOn(ff.body, dependency)))
								continue;
							BoundedTermRewrite rw;
							const TermId       new_lo =
								SimplifyAdditiveTerm(SubstituteSummaryTerm(
									ff.lo,
									function.id,
									inv_sub,
									rw,
									true
								));
							const TermId new_hi = SimplifyAdditiveTerm(SubstituteSummaryTerm(
								ff.hi,
								function.id,
								inv_sub,
								rw,
								true
							));
							const TermId new_body = shadowed
							                          ? ff.body
							                          : SimplifyAdditiveTerm(SubstituteSummaryTerm(
															ff.body,
															function.id,
															inv_sub,
															rw,
															true
														));
							if (!rw.exhausted && new_lo != InvalidTerm && new_hi != InvalidTerm
							    && new_body != InvalidTerm && rewritten_foralls.size() < 8)
								rewritten_foralls.push_back(Facts::ForallFact{
									new_lo,
									new_hi,
									new_body,
									ff.owner,
									ff.var_place,
									ff.inclusive,
								});
						}
						for (const auto& [le_lhs, le_rhs]: facts.less_equal)
						{
							if (rewritten_less_equal.size() >= 16)
								break;
							if (!m_terms.DependsOn(le_lhs, dependency)
							    && !m_terms.DependsOn(le_rhs, dependency))
								continue;
							if (CanonicalAlias(le_lhs, facts) == target
							    || CanonicalAlias(le_rhs, facts) == target)
								continue;
							BoundedTermRewrite rw;
							const TermId       new_l = SimplifyAdditiveTerm(
								SubstituteSummaryTerm(le_lhs, function.id, inv_sub, rw, true)
							);
							const TermId new_r = SimplifyAdditiveTerm(
								SubstituteSummaryTerm(le_rhs, function.id, inv_sub, rw, true)
							);
							if (!rw.exhausted && new_l != InvalidTerm && new_r != InvalidTerm
							    && new_l != new_r && m_terms.IsStableExpression(new_l)
							    && m_terms.IsStableExpression(new_r))
								rewritten_less_equal.emplace_back(new_l, new_r);
						}
						for (const auto& [lt_lhs, lt_rhs]: facts.less_than)
						{
							if (rewritten_less_than.size() >= 8)
								break;
							if (!m_terms.DependsOn(lt_lhs, dependency)
							    && !m_terms.DependsOn(lt_rhs, dependency))
								continue;
							if (CanonicalAlias(lt_lhs, facts) == target
							    || CanonicalAlias(lt_rhs, facts) == target)
								continue;
							BoundedTermRewrite rw;
							const TermId       new_l = SimplifyAdditiveTerm(
								SubstituteSummaryTerm(lt_lhs, function.id, inv_sub, rw, true)
							);
							const TermId new_r = SimplifyAdditiveTerm(
								SubstituteSummaryTerm(lt_rhs, function.id, inv_sub, rw, true)
							);
							if (!rw.exhausted && new_l != InvalidTerm && new_r != InvalidTerm
							    && new_l != new_r && m_terms.IsStableExpression(new_l)
							    && m_terms.IsStableExpression(new_r))
								rewritten_less_than.emplace_back(new_l, new_r);
						}
						for (const Facts::ElementFact& ef: facts.element_facts)
						{
							if (!m_terms.DependsOn(ef.index, dependency)
							    && !m_terms.DependsOn(ef.value, dependency))
								continue;
							if (m_terms.DependsOn(ef.sequence, dependency))
								continue;
							BoundedTermRewrite rw;
							const TermId       new_idx =
								SimplifyAdditiveTerm(SubstituteSummaryTerm(
									ef.index,
									function.id,
									inv_sub,
									rw,
									true
								));
							const TermId new_val = SimplifyAdditiveTerm(SubstituteSummaryTerm(
								ef.value,
								function.id,
								inv_sub,
								rw,
								true
							));
							if (!rw.exhausted && new_idx != InvalidTerm && new_val != InvalidTerm
							    && preserved_element_facts.size() < 8)
								preserved_element_facts.push_back(Facts::ElementFact{
									ef.sequence,
									new_idx,
									new_val,
									ef.region,
								});
						}
					}
				}
				SmallVector<std::pair<TermId, TermId>, 4> preserved_disjunctions;
				if (!facts.disjunctions.empty() && canonical_source != target)
				{
					auto replace_term = [&](const auto& self, TermId id) -> TermId
					{
						if (id == InvalidTerm)
							return InvalidTerm;
						if (CanonicalAlias(id, facts) == canonical_source)
							return target;
						const Term* tn = m_terms.Get(id);
						if (!tn)
							return id;
						const Term copy = *tn;
						const TermId l  = self(self, copy.left);
						const TermId r  = self(self, copy.right);
						if (l == copy.left && r == copy.right)
							return id;
						Term rebuilt  = copy;
						rebuilt.left  = l;
						rebuilt.right = r;
						return m_terms.Intern(rebuilt);
					};
					for (const auto& dj: facts.disjunctions)
					{
						if (preserved_disjunctions.size() >= 4)
							break;
						if (m_terms.DependsOn(dj.first, dependency)
						    || m_terms.DependsOn(dj.second, dependency))
							continue;
						const TermId nl = replace_term(replace_term, dj.first);
						const TermId nr = replace_term(replace_term, dj.second);
						if (nl != dj.first || nr != dj.second)
							preserved_disjunctions.emplace_back(nl, nr);
					}
				}
				if (target_is_live)
				{
					ReparentAliases(facts, target);
					ForgetPlace(facts, dependency);
				}
				facts.live_places.Set(target, 1);
				for (const auto& dj: preserved_disjunctions)
					if (facts.disjunctions.size() < 8)
						InsertSortedUnique(facts.disjunctions, dj);
				for (const Facts::ElementFact& ef: preserved_element_facts)
					if (facts.element_facts.size() < 16
					    && std::find(facts.element_facts.begin(), facts.element_facts.end(), ef)
					           == facts.element_facts.end())
						facts.element_facts.push_back(ef);
				for (const Facts::ForallFact& ff: rewritten_foralls)
					if (facts.forall_facts.size() < 8
					    && std::find(facts.forall_facts.begin(), facts.forall_facts.end(), ff)
					           == facts.forall_facts.end())
						facts.forall_facts.push_back(ff);
				for (const auto& [le_l, le_r]: rewritten_less_equal)
					InsertSortedUnique(facts.less_equal, std::pair<TermId, TermId>{le_l, le_r});
				for (const auto& [lt_l, lt_r]: rewritten_less_than)
				{
					InsertSortedUnique(facts.less_than, std::pair<TermId, TermId>{lt_l, lt_r});
					InsertSortedUnique(facts.less_equal, std::pair<TermId, TermId>{lt_l, lt_r});
				}
				if (is_slice_store)
				{
					if (preserved_slice_len.known)
						facts.length_intervals.Set(target, preserved_slice_len);
					if (preserved_slice_min_len)
						facts.minimum_lengths.Set(target, *preserved_slice_min_len);
					if (preserved_slice_len_source)
					{
						facts.length_sources.Set(target, *preserved_slice_len_source);
						if (slice_usize_type)
						{
							const TermId target_len = m_terms.Intern(Term{
								TermOperation::Length,
								target,
								InvalidTerm,
								slice_usize_type,
								function.id,
								PlaceId::Invalid(),
								0,
								false,
							});
							if (target_len != *preserved_slice_len_source)
							{
								InsertSortedUnique(
									facts.less_equal,
									std::pair<TermId, TermId>{
										target_len,
										*preserved_slice_len_source,
									}
								);
								InsertSortedUnique(
									facts.less_equal,
									std::pair<TermId, TermId>{
										*preserved_slice_len_source,
										target_len,
									}
								);
							}
						}
					}
				}
				if (value.known)
					facts.intervals.Set(target, value);
				if (target_is_float && float_range.Known())
					facts.float_ranges.Set(target, float_range);
				if (congruence.known)
					facts.congruences.Set(target, congruence);
				if (nonzero)
					InsertSortedUnique(facts.nonzero, target);
				for (Int128 excluded: preserved_not_equal)
					InsertSortedUnique(
						facts.not_equal_const,
						std::pair<TermId, Int128>{target, excluded}
					);
				const bool contains_conditional = m_terms.ContainsConditional(symbolic_source);
				const TermId equality_source =
					contains_conditional ? symbolic_source : rewritten_canonical_source;
				const Term* eq_source_node = m_terms.Get(equality_source);
				const bool  can_record_equality =
					equality_source != InvalidTerm
					&& (m_terms.IsStableExpression(equality_source)
					    || (eq_source_node && eq_source_node->operation == TermOperation::Opaque))
					&& !m_terms.DependsOn(equality_source, dependency);
				if (can_record_equality)
				{
					if (contains_conditional)
						facts.value_sources.Set(target, equality_source);
					if (equality_source != target && !target_is_float)
					{
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{target, equality_source}
						);
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{equality_source, target}
						);
					}
				}
				for (TermId upper: preserved_upper_bounds)
					if (upper != target)
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{target, upper}
						);
				for (TermId lower: preserved_lower_bounds)
					if (lower != target)
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{lower, target}
						);
				for (TermId strict_upper: preserved_strict_upper_bounds)
					if (strict_upper != target)
					{
						InsertSortedUnique(
							facts.less_than,
							std::pair<TermId, TermId>{target, strict_upper}
						);
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{target, strict_upper}
						);
					}
				for (TermId strict_lower: preserved_strict_lower_bounds)
					if (strict_lower != target)
					{
						InsertSortedUnique(
							facts.less_than,
							std::pair<TermId, TermId>{strict_lower, target}
						);
						InsertSortedUnique(
							facts.less_equal,
							std::pair<TermId, TermId>{strict_lower, target}
						);
					}
				if (preserved_length)
					facts.less_than_length.Set(target, *preserved_length);
				if (preserved_at_most_length)
					facts.at_most_length.Set(target, *preserved_at_most_length);
				ReduceFacts(facts);
			}
			if (instruction.operation == VerificationOperation::Assume && instruction.operand_count == 1)
			{
				const TermId condition = OperandTerm(function, instruction, 0);
				if (emit)
				{
					const Interval value = EvaluateTerm(condition, facts);
					if (value.known && value.upper == 0)
						Obligation(
							VerificationObligationKind::PossibleCondition,
							instruction.origin,
							false,
							"condition term is provably always false",
							ImpossibleConditionDetail(condition, facts)
						);
					Obligation(
						VerificationObligationKind::NonredundantRequires,
						instruction.origin,
						!ProveCondition(condition, facts),
						"redundant `requires` clause",
						"this condition already follows from the parameter types and preceding "
						"`requires` clauses"
					);
				}
				RefineTrue(condition, facts);
			}
			if (instruction.operation == VerificationOperation::Assert
			    && instruction.operand_count == 1)
			{
				const TermId condition = OperandTerm(function, instruction, 0);
				if (emit)
				{
					bool               assert_proved = ProveCondition(condition, facts);
					SmtFallbackOutcome smt_out;
					if (!assert_proved || m_options.strict_kernel)
						smt_out = TrySmtConditionFallback(
							VerificationObligationKind::Assert,
							condition,
							facts
						);
					assert_proved = assert_proved || smt_out.proved;
					ProofWitness pw;
					if (!AttachSmtProof(pw, smt_out))
						pw.rule_name = "assert_condition";
					Obligation(
						VerificationObligationKind::Assert,
						instruction.origin,
						assert_proved,
						"cannot establish `assert` condition",
						"add a `requires` clause, branch, or preceding `assert`/invariant",
						std::move(smt_out.counterexample),
						std::move(pw)
					);
				}
				RefineTrue(condition, facts);
			}
			if (instruction.operation == VerificationOperation::EnsuresCheck
			    && instruction.operand_count == 1)
			{
				const TermId condition = OperandTerm(function, instruction, 0);
				if (emit)
				{
					bool               ensures_proved = ProveCondition(condition, facts);
					SmtFallbackOutcome smt_out;
					if (!ensures_proved || m_options.strict_kernel)
						smt_out = TrySmtConditionFallback(
							VerificationObligationKind::EnsuresClause,
							condition,
							facts
						);
					ensures_proved = ensures_proved || smt_out.proved;
					ProofWitness pw;
					if (!AttachSmtProof(pw, smt_out))
						pw.rule_name = "ensures_condition";
					Obligation(
						VerificationObligationKind::EnsuresClause,
						instruction.origin,
						ensures_proved,
						ensures_proved
							? std::string()
							: std::string("cannot establish `ensures` postcondition on this return path"),
						ensures_proved
							? std::string()
							: ("postcondition declared at line "
							   + std::to_string(Span(instruction.origin).begin.line)),
						std::move(smt_out.counterexample),
						std::move(pw)
					);
				}
			}
			if (instruction.operation == VerificationOperation::TerminationCheck)
			{
				if (instruction.immediate == 0 && instruction.operand_count == 1)
				{
					const TermId   measure = OperandTerm(function, instruction, 0);
					const Interval iv      = EvaluateTerm(measure, facts);
					bool           proved  = iv.known && iv.lower >= 0;
					if (emit)
					{
						SmtFallbackOutcome smt_out;
						if (!proved || m_options.strict_kernel)
							smt_out = RunSmtFallback(
								VerificationObligationKind::TerminationDecreases,
								facts,
								[&](SmtQuery&                               q,
								    const std::function<SmtExprId(TermId)>& tr_val,
								    const std::function<SmtExprId(TermId)>&) -> SmtExprId
								{
									const SmtExprId m = tr_val(measure);
									return m == kInvalidSmtExpr
									         ? kInvalidSmtExpr
									         : q.Binary(SmtExprKind::Ge, m, q.IntConst(0));
								}
							);
						proved = proved || smt_out.proved;
						ProofWitness pw;
						if (!AttachSmtProof(pw, smt_out))
							pw.rule_name = "termination_nonneg";
						Obligation(
							VerificationObligationKind::TerminationDecreases,
							instruction.origin,
							proved,
							"cannot establish that `decreases` measure is non-negative",
							"use an unsigned measure or add a `requires` / `invariant` proving "
							"measure >= 0",
							std::move(smt_out.counterexample),
							std::move(pw)
						);
					}
				}
				else if (instruction.immediate == 1 && instruction.operand_count == 2)
				{
					const TermId   next_m  = OperandTerm(function, instruction, 0);
					const TermId   old_m   = OperandTerm(function, instruction, 1);
					const Interval next_iv = EvaluateTerm(next_m, facts);
					bool           proved  = next_iv.known && next_iv.lower >= 0
					                  && ProveStrictLess(next_m, old_m, facts);
					if (emit)
					{
						const VerificationType* next_ty = Type(next_m);
						const bool next_unsigned =
							next_ty && next_ty->kind == VerificationTypeKind::Integer
							&& !next_ty->is_signed;
						SmtFallbackOutcome smt_out;
						if (!proved || m_options.strict_kernel)
							smt_out = RunSmtFallback(
								VerificationObligationKind::TerminationDecreases,
								facts,
								[&](SmtQuery&                               q,
								    const std::function<SmtExprId(TermId)>& tr_val,
								    const std::function<SmtExprId(TermId)>&) -> SmtExprId
								{
									const SmtExprId nm = tr_val(next_m);
									const SmtExprId om = tr_val(old_m);
									if (nm == kInvalidSmtExpr || om == kInvalidSmtExpr)
										return kInvalidSmtExpr;
									// An unsigned integer measure is guaranteed >= 0 by its
									// checked IR type (independently re-verified by ProofKernel),
									// so only `nm < om` needs to be refuted by the SMT solver.
									if (next_unsigned)
										return q.Binary(SmtExprKind::Lt, nm, om);
									return q.Binary(
										SmtExprKind::And,
										q.Binary(SmtExprKind::Ge, nm, q.IntConst(0)),
										q.Binary(SmtExprKind::Lt, nm, om)
									);
								}
							);
						proved = proved || smt_out.proved;
						ProofWitness pw;
						if (!AttachSmtProof(pw, smt_out))
							pw.rule_name = "termination_strict_decrease";
						Obligation(
							VerificationObligationKind::TerminationDecreases,
							instruction.origin,
							proved,
							"cannot establish that `decreases` measure strictly decreases",
							"ensure the termination measure is >= 0 and strictly smaller on every "
							"iteration or recursive call",
							std::move(smt_out.counterexample),
							std::move(pw)
						);
					}
				}
			}
			if (instruction.operation == VerificationOperation::LoopInvariant
			    && instruction.operand_count == 1)
			{
				const TermId condition = OperandTerm(function, instruction, 0);
				if (instruction.invariant_role == VerificationInvariantRole::Assume)
				{
					RefineTrue(condition, facts);
					return;
				}
				if (emit)
				{
					const char* message = "cannot establish loop invariant on the back edge";
					if (instruction.invariant_role == VerificationInvariantRole::Entry)
						message = "cannot establish loop invariant before the first iteration";
					else if (instruction.invariant_role
					         == VerificationInvariantRole::ContinueEdge)
						message = "cannot establish loop invariant on `continue` edge";
					bool               inv_proved = ProveCondition(condition, facts);
					SmtFallbackOutcome smt_out;
					if (!inv_proved || m_options.strict_kernel)
						smt_out = TrySmtConditionFallback(
							VerificationObligationKind::LoopInvariant,
							condition,
							facts
						);
					inv_proved = inv_proved || smt_out.proved;
					ProofWitness pw;
					if (!AttachSmtProof(pw, smt_out))
						pw.rule_name = "loop_invariant_condition";
					Obligation(
						VerificationObligationKind::LoopInvariant,
						instruction.origin,
						inv_proved,
						message,
						{},
						std::move(smt_out.counterexample),
						std::move(pw)
					);
				}
			}
			if (instruction.operation == VerificationOperation::StructInvariant
			    && instruction.operand_count == 1)
			{
				const TermId condition = OperandTerm(function, instruction, 0);
				if (instruction.invariant_role == VerificationInvariantRole::Assume)
				{
					RefineTrue(condition, facts);
					return;
				}
				if (emit)
				{
					const std::string struct_name =
						instruction.member ? std::string(m_module.String(instruction.member))
						                   : std::string("<struct>");
					bool               inv_proved = ProveCondition(condition, facts);
					SmtFallbackOutcome smt_out;
					if (!inv_proved || m_options.strict_kernel)
						smt_out = TrySmtConditionFallback(
							VerificationObligationKind::StructInvariant,
							condition,
							facts
						);
					inv_proved = inv_proved || smt_out.proved;
					ProofWitness pw;
					if (!AttachSmtProof(pw, smt_out))
						pw.rule_name = "struct_invariant_condition";
					Obligation(
						VerificationObligationKind::StructInvariant,
						instruction.origin,
						inv_proved,
						"cannot establish struct invariant for `" + struct_name + "`",
						"struct invariant declared at line " + std::to_string(instruction.immediate),
						std::move(smt_out.counterexample),
						std::move(pw)
					);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::RefinementCheck
			    && instruction.operand_count == 1)
			{
				const TermId condition = OperandTerm(function, instruction, 0);
				if (instruction.invariant_role == VerificationInvariantRole::Assume)
				{
					RefineTrue(condition, facts);
					return;
				}
				if (emit)
				{
					const std::string type_name =
						instruction.member ? std::string(m_module.String(instruction.member))
						                   : std::string("<type>");
					bool               ref_proved = ProveCondition(condition, facts);
					SmtFallbackOutcome smt_out;
					if (!ref_proved || m_options.strict_kernel)
						smt_out = TrySmtConditionFallback(
							VerificationObligationKind::RefinementHolds,
							condition,
							facts
						);
					ref_proved = ref_proved || smt_out.proved;
					ProofWitness pw;
					if (!AttachSmtProof(pw, smt_out))
						pw.rule_name = "refinement_condition";
					Obligation(
						VerificationObligationKind::RefinementHolds,
						instruction.origin,
						ref_proved,
						"cannot establish refinement predicate for `" + type_name + "`",
						"refinement predicate declared at line "
							+ std::to_string(instruction.immediate),
						std::move(smt_out.counterexample),
						std::move(pw)
					);
					if (ref_proved)
						RefineTrue(condition, facts);
				}
				else
				{
					RefineTrue(condition, facts);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::SpecCall)
			{
				if (instruction.callee && InRange(instruction.callee, m_module.functions.size()))
				{
					const VerificationFunction& callee =
						m_module.functions[instruction.callee.value];
					if (emit)
						CheckCallContracts(function, instruction, callee, facts);
					if (callee.has_explicit_ensures)
						ApplyCallEnsures(function, instruction, callee, {}, facts);
					if (instruction.result && !m_building_summary)
					{
						const TermId spec_term = m_terms.ForValue(function.id, instruction.result);
						const TermId unfolded  = UnfoldSpecTerm(spec_term, facts);
						if (unfolded != InvalidTerm && unfolded != spec_term)
						{
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{spec_term, unfolded}
							);
							InsertSortedUnique(
								facts.less_equal,
								std::pair<TermId, TermId>{unfolded, spec_term}
							);
							const Interval iv = EvaluateTerm(unfolded, facts);
							if (iv.known)
							{
								const Interval cur = EvaluateTerm(spec_term, facts);
								facts.intervals.Set(
									spec_term,
									cur.known ? IntersectIntervals(cur, iv) : iv
								);
							}
						}
					}
					ReduceFacts(facts);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::LemmaCall)
			{
				if (instruction.callee && InRange(instruction.callee, m_module.functions.size()))
				{
					const VerificationFunction& callee =
						m_module.functions[instruction.callee.value];
					if (emit)
						CheckCallContracts(function, instruction, callee, facts);
					if (callee.has_explicit_ensures)
						ApplyCallEnsures(function, instruction, callee, {}, facts);
					ReduceFacts(facts);
				}
				return;
			}
			if (instruction.operation == VerificationOperation::Forall)
			{
				if (emit)
					CheckForallBody(function, instruction, facts);
				return;
			}
			if (instruction.operation == VerificationOperation::Call)
				ProcessCall(function, instruction, facts, emit);
		}

		IRProver::TransferResult IRProver::TransferBlock(
			const VerificationFunction& function,
			BlockId                    block_id,
			Facts                      facts,
			bool                       emit,
			InstructionId              stop_after
		)
		{
			++m_result.statistics.block_transfers;
			TransferResult result;
			if (!InRange(block_id, function.blocks.size()))
				return result;
			const FunctionId    prev_fn    = m_current_fn;
			const BlockId       prev_block = m_current_block;
			const InstructionId prev_inst  = m_current_inst;
			struct CurrentGuard
			{
				IRProver&     self;
				FunctionId    fn;
				BlockId       blk;
				InstructionId inst;
				~CurrentGuard()
				{
					self.m_current_fn    = fn;
					self.m_current_block = blk;
					self.m_current_inst  = inst;
				}
			} guard{*this, prev_fn, prev_block, prev_inst};
			m_current_fn    = function.id;
			m_current_block = block_id;

			const VerificationBlock& block = function.blocks[block_id.value];
			for (InstructionId instruction = block.first_instruction; instruction;
			     instruction = function.instructions[instruction.value].next)
			{
				if (m_options.cancel_flag
				    && m_options.cancel_flag->load(std::memory_order_relaxed))
				{
					m_result.cancelled = true;
					return result;
				}
				m_current_inst = instruction;
				ProcessInstruction(function, function.instructions[instruction.value], facts, emit);
				if (instruction == stop_after)
					return result;
			}
			m_current_inst = InstructionId::Invalid();
			const VerificationTerminator& terminator = block.terminator;
			if (terminator.kind == VerificationTerminatorKind::Return
			    || terminator.kind == VerificationTerminatorKind::Unreachable)
				return result;
			const TermId condition = terminator.value
			                       ? m_terms.ForValue(function.id, terminator.value)
			                       : InvalidTerm;
			Interval condition_value = condition == InvalidTerm
			                             ? Interval::Unknown()
			                             : EvaluateTerm(condition, facts);
			if (emit && terminator.kind == VerificationTerminatorKind::Branch
			    && terminator.diagnose_impossible
			    && condition_value.known && condition_value.upper == 0)
			{
				const Term* condition_term = m_terms.Get(condition);
				const bool composite = condition_term
				                    && (condition_term->operation == TermOperation::LogicalAnd
				                        || condition_term->operation == TermOperation::LogicalOr);
				// Composite source conditions diagnose their reachable component
				// branches, matching short-circuit source semantics without adding a
				// second diagnostic for the synthesized phi.
				if (!composite)
					Obligation(
						VerificationObligationKind::PossibleCondition,
						ValueOrigin(function, terminator.value),
						false,
						"condition term is provably always false",
						ImpossibleConditionDetail(condition, facts)
					);
			}

			for (std::uint32_t edge_index = terminator.first_edge;
			     edge_index < terminator.first_edge + terminator.edge_count;
			     ++edge_index)
			{
				const VerificationEdge& edge = function.edges[edge_index];
				Facts edge_facts = facts;
				if (edge.kind == VerificationEdgeKind::True)
				{
					if (condition_value.known && condition_value.upper == 0)
						continue;
					RefineTrue(condition, edge_facts);
				}
				else if (edge.kind == VerificationEdgeKind::False)
				{
					if (condition_value.known && condition_value.lower != 0)
						continue;
					RefineFalse(condition, edge_facts);
				}
				else if (edge.kind == VerificationEdgeKind::Case)
				{
					const Int128 case_lower = edge.case_lower_negative
					                            ? -static_cast<Int128>(edge.case_lower)
					                            : static_cast<Int128>(edge.case_lower);
					const Int128 case_upper = edge.case_upper_negative
					                            ? -static_cast<Int128>(edge.case_upper)
					                            : static_cast<Int128>(edge.case_upper);
					edge_facts.intervals.Set(
						CanonicalAlias(condition, edge_facts),
						Interval{true, case_lower, case_upper}
					);
				}
				// Pre-evaluate incoming `Phi` operands of `edge.to` under this outgoing
				// edge's branch-refined `edge_facts` BEFORE `JoinFacts` merges predecessors
				// (e.g. `month > 2 ? month - 3 : month + 9` joins `[0, 9]` and `[10, 11]`
				// into `[0, 11]` instead of evaluating both arms under `[1, 12]`).
				if (InRange(edge.to, function.blocks.size()))
				{
					const VerificationBlock& succ_blk = function.blocks[edge.to.value];
					for (InstructionId si = succ_blk.first_instruction;
					     si && InRange(si, function.instructions.size());
					     si = function.instructions[si.value].next)
					{
						const VerificationInstruction& sinst = function.instructions[si.value];
						if (sinst.operation != VerificationOperation::Phi)
							break;
						if (!sinst.result)
							continue;
						for (std::uint32_t pi = sinst.first_phi_input;
						     pi < sinst.first_phi_input + sinst.phi_input_count
						     && pi < function.phi_inputs.size();
						     ++pi)
						{
							if (function.phi_inputs[pi].predecessor != block_id)
								continue;
							const TermId phi_res = m_terms.ForValue(function.id, sinst.result);
							const TermId in_term =
								m_terms.ForValue(function.id, function.phi_inputs[pi].value);
							const Interval in_iv = EvaluateTerm(in_term, edge_facts);
							if (in_iv.known)
								edge_facts.intervals.Set(phi_res, in_iv);
							const FloatRange in_fr = EvaluateFloatTerm(in_term, edge_facts);
							if (in_fr.Known())
								edge_facts.float_ranges.Set(phi_res, in_fr);
							break;
						}
					}
				}
				result.successors.emplace_back(edge.to, std::move(edge_facts));
			}
			return result;
		}

		std::vector<IRProver::BlockInput> IRProver::ComputeBlockInputs(
			const VerificationFunction& function
		)
		{
			return ComputeBlockInputs(function, InitialFacts(function));
		}

		std::vector<IRProver::BlockInput> IRProver::ComputeBlockInputs(
			const VerificationFunction& function,
			Facts                       entry_facts,
			InstructionId               stop_after
		)
		{
			std::vector<BlockInput> inputs(function.blocks.size());
			if (!InRange(function.entry, function.blocks.size()))
				return inputs;
			Facts narrowing_entry = entry_facts;
			// Compute Reverse Post-Order (RPO) from `function.entry` so forward
			// diamond branches always join before downstream merges and loop
			// back-edges, avoiding exponential LIFO re-propagation.
			const std::size_t          block_count = function.blocks.size();
			std::vector<std::uint32_t> rpo_rank(
				block_count,
				std::numeric_limits<std::uint32_t>::max()
			);
			std::vector<std::uint32_t> rpo_order;
			{
				std::vector<std::uint8_t> visited(block_count, 0);
				std::vector<std::uint32_t> postorder;
				postorder.reserve(block_count);
				SmallVector<std::pair<std::uint32_t, std::uint32_t>, 64> dfs;
				dfs.emplace_back(function.entry.value, 0u);
				visited[function.entry.value] = 1;
				while (!dfs.empty())
				{
					auto& frame = dfs.back();
					const VerificationTerminator& term = function.blocks[frame.first].terminator;
					if (frame.second < term.edge_count)
					{
						const BlockId target = function.edges[term.first_edge + frame.second].to;
						++frame.second;
						if (InRange(target, block_count) && !visited[target.value])
						{
							visited[target.value] = 1;
							dfs.emplace_back(target.value, 0u);
						}
					}
					else
					{
						postorder.push_back(frame.first);
						dfs.pop_back();
					}
				}
				rpo_order.reserve(postorder.size());
				for (std::size_t idx = 0; idx < postorder.size(); ++idx)
				{
					const std::uint32_t b = postorder[postorder.size() - 1 - idx];
					rpo_rank[b]           = static_cast<std::uint32_t>(idx);
					rpo_order.push_back(b);
				}
			}
			auto is_back_edge = [&](std::uint32_t from, std::uint32_t to) -> bool
			{
				return rpo_rank[to] <= rpo_rank[from];
			};
			std::vector<bool> loop_headers(block_count, false);
			std::vector<bool> backward_sources(block_count, false);
			std::vector<std::size_t> backedge_counts(block_count, 0);
			std::vector<std::size_t> predecessor_counts(block_count, 0);
			for (std::uint32_t block_index: rpo_order)
			{
				const VerificationTerminator& terminator = function.blocks[block_index].terminator;
				for (std::uint32_t edge_index = terminator.first_edge;
				     edge_index < terminator.first_edge + terminator.edge_count;
				     ++edge_index)
				{
					const BlockId target = function.edges[edge_index].to;
					if (InRange(target, block_count)
					    && rpo_rank[target.value] != std::numeric_limits<std::uint32_t>::max())
					{
						++predecessor_counts[target.value];
						if (is_back_edge(block_index, target.value))
						{
							loop_headers[target.value] = true;
							backward_sources[block_index] = true;
							++backedge_counts[target.value];
						}
					}
				}
			}
			struct LoopInitialValues
			{
				SmallVector<std::pair<TermId, Int128>, 16> values;
				bool captured = false;
			};
			std::vector<LoopInitialValues> loop_initial_values(block_count);
			inputs[function.entry.value].facts = std::move(entry_facts);
			using WorkEntry = std::pair<std::uint32_t, BlockId>;
			auto work_greater = [](const WorkEntry& a, const WorkEntry& b)
			{
				return a.first > b.first
				    || (a.first == b.first && a.second.value > b.second.value);
			};
			SmallVector<WorkEntry, 64> work;
			std::vector<bool>          queued(block_count, false);
			work.emplace_back(rpo_rank[function.entry.value], function.entry);
			queued[function.entry.value] = true;
			std::size_t transfers = 0;
			const std::size_t maximum_transfers = std::max<std::size_t>(
				64,
				block_count * 64
			);
			bool used_widening = false;
			bool inferred_recurrence = false;
			while (!work.empty() && transfers++ < maximum_transfers)
			{
				if (m_options.cancel_flag
				    && m_options.cancel_flag->load(std::memory_order_relaxed))
				{
					m_result.cancelled = true;
					return inputs;
				}
				std::pop_heap(work.begin(), work.end(), work_greater);
				const BlockId block = work.back().second;
				work.pop_back();
				queued[block.value] = false;
				if (!inputs[block.value].facts)
					continue;
				TransferResult transferred = TransferBlock(
					function,
					block,
					*inputs[block.value].facts,
					false,
					stop_after
				);
				for (auto& successor: transferred.successors)
				{
					BlockInput& target = inputs[successor.first.value];
					const bool backward_edge = is_back_edge(block.value, successor.first.value);
					if (backward_edge && backedge_counts[successor.first.value] == 1
					    && target.facts)
					{
						LoopInitialValues& initial = loop_initial_values[successor.first.value];
						if (!initial.captured)
						{
							for (const Facts::RecurrenceUpdate& update:
							     successor.second.recurrence_updates)
								if (const Interval* value = target.facts->intervals.Get(update.term))
									if (value->known && value->lower == value->upper)
										initial.values.emplace_back(update.term, value->lower);
							initial.captured = true;
						}
						auto initial_value = [&](TermId term) -> std::optional<Int128>
						{
							for (const auto& value: initial.values)
								if (value.first == term)
									return value.second;
							return std::nullopt;
						};
						for (std::size_t first = 0;
						     first < successor.second.recurrence_updates.size();
						     ++first)
							for (std::size_t second = first + 1;
							     second < successor.second.recurrence_updates.size();
							     ++second)
							{
								const Facts::RecurrenceUpdate& left =
									successor.second.recurrence_updates[first];
								const Facts::RecurrenceUpdate& right =
									successor.second.recurrence_updates[second];
								const std::optional<Int128> left_initial =
									initial_value(left.term);
								const std::optional<Int128> right_initial =
									initial_value(right.term);
								const Term* left_term = m_terms.Get(left.term);
								const Term* right_term = m_terms.Get(right.term);
								if (!left.valid || !right.valid || left.delta <= 0 || right.delta <= 0
								    || !left_initial || !right_initial || *left_initial != 0
								    || *right_initial != 0 || !left_term || !right_term
								    || left_term->type != right_term->type)
									continue;
								const VerificationTypeId shared_type = left_term->type;
								auto scaled = [&](TermId term, std::uint64_t scale)
								{
									if (scale == 1)
										return term;
									const TermId factor = m_terms.Intern(Term{
										TermOperation::Constant,
										InvalidTerm,
										InvalidTerm,
										shared_type,
										function.id,
										PlaceId::Invalid(),
										scale,
										false,
									});
									return m_terms.Intern(Term{
										TermOperation::Multiply,
										term,
										factor,
										shared_type,
										function.id,
										PlaceId::Invalid(),
										0,
										false,
									});
								};
								const TermId scaled_left =
									scaled(left.term, static_cast<std::uint64_t>(right.delta));
								const TermId scaled_right =
									scaled(right.term, static_cast<std::uint64_t>(left.delta));
								InsertSortedUnique(
									target.facts->less_equal,
									std::pair<TermId, TermId>{scaled_left, scaled_right}
								);
								InsertSortedUnique(
									target.facts->less_equal,
									std::pair<TermId, TermId>{scaled_right, scaled_left}
								);
								inferred_recurrence = true;
								InsertSortedUnique(
									successor.second.less_equal,
									std::pair<TermId, TermId>{scaled_left, scaled_right}
								);
								InsertSortedUnique(
									successor.second.less_equal,
									std::pair<TermId, TermId>{scaled_right, scaled_left}
								);
								auto advanced_by = [&](TermId source_term_id, std::uint64_t source_delta,
								                       std::uint64_t target_delta)
								{
									const Term*              source_node = m_terms.Get(source_term_id);
									const VerificationTypeId source_type = source_node->type;
									const TermId             divisor     = m_terms.Intern(Term{
                                        TermOperation::Constant,
                                        InvalidTerm,
                                        InvalidTerm,
                                        source_type,
                                        function.id,
                                        PlaceId::Invalid(),
                                        source_delta,
                                        false,
                                    });
									const TermId iteration = m_terms.Intern(Term{
										TermOperation::Divide,
										source_term_id,
										divisor,
										source_type,
										function.id,
										PlaceId::Invalid(),
										0,
										false,
									});
									return scaled(iteration, target_delta);
								};
								const TermId expected_right = advanced_by(
									left.term,
									static_cast<std::uint64_t>(left.delta),
									static_cast<std::uint64_t>(right.delta)
								);
								const TermId expected_left = advanced_by(
									right.term,
									static_cast<std::uint64_t>(right.delta),
									static_cast<std::uint64_t>(left.delta)
								);
								for (Facts* recurrence_facts:
								     {&*target.facts, &successor.second})
								{
									InsertSortedUnique(
										recurrence_facts->less_equal,
										std::pair<TermId, TermId>{right.term, expected_right}
									);
									InsertSortedUnique(
										recurrence_facts->less_equal,
										std::pair<TermId, TermId>{expected_right, right.term}
									);
									InsertSortedUnique(
										recurrence_facts->less_equal,
										std::pair<TermId, TermId>{left.term, expected_left}
									);
									InsertSortedUnique(
										recurrence_facts->less_equal,
										std::pair<TermId, TermId>{expected_left, left.term}
									);
								}
							}
					}
					Facts merged(m_fact_storage);
					if (!target.facts
					    || (predecessor_counts[successor.first.value] == 1 && !backward_edge))
						merged = std::move(successor.second);
					// Widen only loop-header/backward-edge inputs.  Widening every
					// repeatedly updated block destroys guard facts on forward edges
					// (for example, index < length before a canonical for increment).
					else if (target.changes >= 1 && backward_edge)
					{
						merged = WidenFacts(*target.facts, std::move(successor.second));
						used_widening = true;
					}
					else
						merged = JoinFacts(*target.facts, successor.second);
					if (loop_headers[successor.first.value])
						merged.recurrence_updates.clear();
					if (target.facts && FactsEqual(*target.facts, merged))
						continue;
					target.facts = std::move(merged);
					++target.changes;
					if (!queued[successor.first.value])
					{
						work.emplace_back(rpo_rank[successor.first.value], successor.first);
						std::push_heap(work.begin(), work.end(), work_greater);
						queued[successor.first.value] = true;
					}
				}
			}
			if (!work.empty())
			{
				++m_result.statistics.fixed_point_budget_exhaustions;
				m_result.supported = false;
				for (BlockInput& input: inputs)
					if (input.facts)
						input.facts = Facts(m_fact_storage);
			}
			else if (used_widening || inferred_recurrence)
			{
				// Widening guarantees termination but deliberately drops moving bounds.
				// Blocks strictly upstream of all loops never change during narrowing;
				// transfer them once to seed `fixed_entry_candidates`, then cache
				// per-block transfer outputs and only re-transfer blocks whose input
				// facts actually changed since the previous round.
				std::vector<bool> reachable_from_loop(block_count, false);
				{
					std::vector<std::uint32_t> bfs;
					for (std::uint32_t b = 0; b < block_count; ++b)
						if (loop_headers[b])
						{
							reachable_from_loop[b] = true;
							bfs.push_back(b);
						}
					while (!bfs.empty())
					{
						const std::uint32_t cur = bfs.back();
						bfs.pop_back();
						const VerificationTerminator& term = function.blocks[cur].terminator;
						for (std::uint32_t e = term.first_edge;
						     e < term.first_edge + term.edge_count;
						     ++e)
						{
							const std::uint32_t to = function.edges[e].to.value;
							if (to < block_count && !reachable_from_loop[to])
							{
								reachable_from_loop[to] = true;
								bfs.push_back(to);
							}
						}
					}
				}
				std::vector<std::optional<Facts>> fixed_entry_candidates(block_count);
				fixed_entry_candidates[function.entry.value] = narrowing_entry;
				for (std::uint32_t block_index: rpo_order)
				{
					if (!inputs[block_index].facts || reachable_from_loop[block_index])
						continue;
					bool feeds_loop_region = false;
					const VerificationTerminator& term = function.blocks[block_index].terminator;
					for (std::uint32_t e = term.first_edge;
					     e < term.first_edge + term.edge_count;
					     ++e)
						if (function.edges[e].to.value < block_count
						    && reachable_from_loop[function.edges[e].to.value])
						{
							feeds_loop_region = true;
							break;
						}
					if (!feeds_loop_region)
						continue;
					TransferResult transferred = TransferBlock(
						function,
						BlockId::FromIndex(block_index),
						*inputs[block_index].facts,
						false,
						stop_after
					);
					for (auto& successor: transferred.successors)
					{
						if (!reachable_from_loop[successor.first.value])
							continue;
						if (loop_headers[successor.first.value])
							successor.second.recurrence_updates.clear();
						std::optional<Facts>& candidate =
							fixed_entry_candidates[successor.first.value];
						if (candidate)
							*candidate = JoinFacts(*candidate, successor.second);
						else
							candidate = std::move(successor.second);
					}
				}

				std::vector<std::optional<TransferResult>> cached_transfers(block_count);
				std::vector<bool>                          input_dirty(block_count, true);
				for (std::size_t round = 0; round < 16; ++round)
				{
					if (m_options.cancel_flag
					    && m_options.cancel_flag->load(std::memory_order_relaxed))
					{
						m_result.cancelled = true;
						return inputs;
					}
					std::vector<std::optional<Facts>> candidates = fixed_entry_candidates;
					for (std::uint32_t block_index: rpo_order)
					{
						if (!inputs[block_index].facts || !backward_sources[block_index])
							continue;
						if (input_dirty[block_index] || !cached_transfers[block_index])
						{
							cached_transfers[block_index] = TransferBlock(
								function,
								BlockId::FromIndex(block_index),
								*inputs[block_index].facts,
								false,
								stop_after
							);
							input_dirty[block_index] = false;
						}
						for (const auto& successor: cached_transfers[block_index]->successors)
						{
							if (!is_back_edge(block_index, successor.first.value))
								continue;
							Facts edge_facts = successor.second;
							if (loop_headers[successor.first.value])
								edge_facts.recurrence_updates.clear();
							std::optional<Facts>& candidate = candidates[successor.first.value];
							if (candidate)
								*candidate = JoinFacts(*candidate, edge_facts);
							else
								candidate = std::move(edge_facts);
						}
					}
					bool changed = false;
					for (std::uint32_t block_index: rpo_order)
					{
						if (!inputs[block_index].facts || !reachable_from_loop[block_index])
							continue;
						if (candidates[block_index])
						{
							Facts narrowed =
								(predecessor_counts[block_index] == 1
								 && !loop_headers[block_index])
									? std::move(*candidates[block_index])
									: NarrowFacts(
										  *inputs[block_index].facts,
										  std::move(*candidates[block_index])
									  );
							if (!FactsEqual(*inputs[block_index].facts, narrowed))
							{
								inputs[block_index].facts = std::move(narrowed);
								input_dirty[block_index]  = true;
								changed                   = true;
							}
						}
						if (input_dirty[block_index] || !cached_transfers[block_index])
						{
							cached_transfers[block_index] = TransferBlock(
								function,
								BlockId::FromIndex(block_index),
								*inputs[block_index].facts,
								false,
								stop_after
							);
							input_dirty[block_index] = false;
						}
						for (const auto& successor: cached_transfers[block_index]->successors)
						{
							if (is_back_edge(block_index, successor.first.value))
								continue;
							Facts edge_facts = successor.second;
							if (loop_headers[successor.first.value])
								edge_facts.recurrence_updates.clear();
							std::optional<Facts>& candidate = candidates[successor.first.value];
							if (candidate)
								*candidate = JoinFacts(*candidate, edge_facts);
							else
								candidate = std::move(edge_facts);
						}
					}
					++m_result.statistics.narrowing_rounds;
					if (!changed)
						break;
				}
			}
			return inputs;
		}

		void IRProver::AnalyzeFunction(const VerificationFunction& function, bool emit)
		{
			if (!function.entry)
				return;
			if (m_options.cancel_flag
			    && m_options.cancel_flag->load(std::memory_order_relaxed))
			{
				m_result.cancelled = true;
				return;
			}
			++m_result.statistics.functions_analyzed;
			const bool owns_summary = InRange(function.id, m_function_summary_states.size())
			                       && m_function_summary_states[function.id.value] == 0;
			if (owns_summary)
				m_function_summary_states[function.id.value] = 1;
			std::vector<BlockInput> inputs = ComputeBlockInputs(function);
			if (m_result.cancelled)
			{
				if (owns_summary)
					m_function_summary_states[function.id.value] = 0;
				return;
			}
			if (owns_summary)
			{
				m_function_summaries[function.id.value] =
					ComputeFunctionSummary(function, inputs);
				m_function_summary_states[function.id.value] = 2;
			}
			if (!emit)
				return;
			std::vector<bool> cfg_reachable(function.blocks.size(), false);
			if (function.entry && function.entry.value < function.blocks.size())
			{
				std::vector<std::uint32_t> wl{function.entry.value};
				cfg_reachable[function.entry.value] = true;
				while (!wl.empty())
				{
					const std::uint32_t cur = wl.back();
					wl.pop_back();
					const VerificationTerminator& term = function.blocks[cur].terminator;
					for (std::uint32_t e = 0; e < term.edge_count; ++e)
					{
						const std::uint32_t idx = term.first_edge + e;
						if (idx >= function.edges.size())
							continue;
						const BlockId succ = function.edges[idx].to;
						if (succ && succ.value < function.blocks.size()
						    && !cfg_reachable[succ.value])
						{
							cfg_reachable[succ.value] = true;
							wl.push_back(succ.value);
						}
					}
				}
			}
			for (std::size_t block = 0; block < inputs.size(); ++block)
			{
				if (m_options.cancel_flag
				    && m_options.cancel_flag->load(std::memory_order_relaxed))
				{
					m_result.cancelled = true;
					return;
				}
				if (!inputs[block].facts)
				{
					if (!cfg_reachable[block])
						continue;
					// Record semantically unreachable instructions with a genuine elementary
					// SMT witness refuting reachability of the dead frontier edge whenever
					// available (falling back to `unreachable_block` only if no single live
					// frontier edge can be refuted by SMT).
					const BlockId dead_bid = BlockId::FromIndex(static_cast<std::uint32_t>(block));
					ProofWitness  dead_witness;
					dead_witness.kind      = ProofWitnessKind::DomainStep;
					dead_witness.rule_name = "unreachable_block";
					{
						// Walk backwards through unreachable predecessors to locate the dead
						// frontier edges entering from reachable blocks.
						std::vector<BlockId>                                    dead_q{dead_bid};
						std::vector<bool>                                       dead_seen(
                            function.blocks.size(), false);
						dead_seen[dead_bid.value] = true;
						std::vector<std::pair<BlockId, VerificationEdgeKind>>   live_edges;
						for (std::size_t qi = 0; qi < dead_q.size(); ++qi)
						{
							const BlockId cur = dead_q[qi];
							for (std::size_t p = 0; p < function.blocks.size(); ++p)
							{
								const VerificationTerminator& pt = function.blocks[p].terminator;
								for (std::uint32_t ei = pt.first_edge;
								     ei < pt.first_edge + pt.edge_count && ei < function.edges.size();
								     ++ei)
								{
									if (function.edges[ei].to != cur)
										continue;
									if (inputs[p].facts)
									{
										live_edges.emplace_back(
											BlockId::FromIndex(static_cast<std::uint32_t>(p)),
											function.edges[ei].kind);
									}
									else if (!dead_seen[p])
									{
										dead_seen[p] = true;
										dead_q.push_back(
											BlockId::FromIndex(static_cast<std::uint32_t>(p)));
									}
								}
							}
						}
						if (live_edges.size() == 1)
						{
							const BlockId              lp = live_edges[0].first;
							const VerificationEdgeKind ek = live_edges[0].second;
							const VerificationTerminator& pt = function.blocks[lp.value].terminator;
							if (pt.kind == VerificationTerminatorKind::Branch && pt.value
							    && (ek == VerificationEdgeKind::True
							        || ek == VerificationEdgeKind::False))
							{
								Facts pred_end = *inputs[lp.value].facts;
								for (InstructionId pi = function.blocks[lp.value].first_instruction;
								     pi && InRange(pi, function.instructions.size());
								     pi = function.instructions[pi.value].next)
									ProcessInstruction(
										function, function.instructions[pi.value], pred_end, false);
								TermId edge_cond = m_terms.ForValue(function.id, pt.value);
								TermId prove_cond =
									(ek == VerificationEdgeKind::True)
										? m_terms.Intern(Term{
											  TermOperation::LogicalNot,
											  edge_cond,
											  InvalidTerm,
											  pt.value.value < function.values.size()
												  ? function.values[pt.value.value].type
												  : VerificationTypeId::Invalid(),
											  function.id,
											  PlaceId::Invalid(),
											  0,
											  false,
										  })
										: edge_cond;
								SmtFallbackOutcome smt_dead = TrySmtConditionFallback(
									VerificationObligationKind::Assert, prove_cond, pred_end);
								ProofWitness cand;
								if (AttachSmtProof(cand, smt_dead))
									dead_witness = std::move(cand);
							}
						}
					}
					auto record_dead =
						[&](InstructionId iid, const VerificationInstruction& inst,
					        VerificationObligationKind kind)
					{
						ProofWitness pw = dead_witness;
						std::uint32_t clause_idx = 0;
						for (std::size_t i = m_result.certificate.obligations.size(); i > 0; --i)
						{
							const ObligationCertificate& prev = m_result.certificate.obligations[i - 1];
							if (prev.function_id == function.id && prev.instruction_id == iid
							    && prev.kind == kind)
								++clause_idx;
						}
						m_result.certificate.obligations.push_back(
							ObligationCertificate{
								function.id,
								dead_bid,
								iid,
								kind,
								clause_idx,
								Span(inst.origin),
								std::move(pw),
							}
						);
					};
					for (InstructionId iid = function.blocks[block].first_instruction; iid;
					     iid = function.instructions[iid.value].next)
					{
						const VerificationInstruction& inst = function.instructions[iid.value];
						switch (inst.operation)
						{
							case VerificationOperation::CheckedAdd:
							case VerificationOperation::CheckedSubtract:
							case VerificationOperation::CheckedMultiply:
							case VerificationOperation::CheckedNegate:
								record_dead(iid, inst, VerificationObligationKind::ArithmeticFits);
								break;
							case VerificationOperation::CheckedShiftLeft:
								record_dead(iid, inst, VerificationObligationKind::ShiftCountInRange);
								record_dead(iid, inst, VerificationObligationKind::ArithmeticFits);
								break;
							case VerificationOperation::WrappingShiftLeft:
							case VerificationOperation::ShiftRight:
								record_dead(iid, inst, VerificationObligationKind::ShiftCountInRange);
								break;
							case VerificationOperation::RotateLeft:
							case VerificationOperation::RotateRight:
								if (!inst.in_wrapping)
									record_dead(
										iid,
										inst,
										VerificationObligationKind::ShiftCountInRange
									);
								break;
							case VerificationOperation::Divide:
								record_dead(iid, inst, VerificationObligationKind::DivisorNonzero);
								if (!inst.in_wrapping && Type(inst.type) && Type(inst.type)->is_signed)
									record_dead(
										iid,
										inst,
										VerificationObligationKind::SignedDivisionFits
									);
								break;
							case VerificationOperation::Remainder:
								record_dead(iid, inst, VerificationObligationKind::DivisorNonzero);
								break;
							case VerificationOperation::Convert:
								if (const VerificationType* t = Type(inst.type))
								{
									if (!inst.in_wrapping && t->kind != VerificationTypeKind::Bool)
										record_dead(
											iid,
											inst,
											VerificationObligationKind::ConversionPreservesValue
										);
									if (t->kind == VerificationTypeKind::Enum)
										record_dead(
											iid,
											inst,
											VerificationObligationKind::ConversionProducesValidEnum
										);
								}
								break;
							case VerificationOperation::FloatToInt:
								record_dead(iid, inst, VerificationObligationKind::FloatToIntFits);
								break;
							case VerificationOperation::VectorCast:
								if (const VerificationType* dst_vt = Type(inst.type))
								{
									if (dst_vt->kind == VerificationTypeKind::Vector
									    && inst.operand_count >= 1
									    && inst.first_operand < function.operands.size())
									{
										const ValueId src_v = function.operands[inst.first_operand];
										const VerificationType* dst_el = Type(dst_vt->element);
										const VerificationType* src_vt =
											InRange(src_v, function.values.size())
												? Type(function.values[src_v.value].type)
												: nullptr;
										const VerificationType* src_el =
											src_vt && src_vt->kind == VerificationTypeKind::Vector
												? Type(src_vt->element)
												: nullptr;
										if (dst_el && src_el)
										{
											if (src_el->kind == VerificationTypeKind::Float
											    && dst_el->kind == VerificationTypeKind::Integer)
												record_dead(
													iid,
													inst,
													VerificationObligationKind::FloatToIntFits
												);
											else if (!inst.in_wrapping
											         && src_el->kind == VerificationTypeKind::Integer
											         && dst_el->kind == VerificationTypeKind::Integer)
												record_dead(
													iid,
													inst,
													VerificationObligationKind::
														ConversionPreservesValue
												);
										}
									}
								}
								break;
							case VerificationOperation::Index:
								{
									bool is_unsafe_raw_ptr = false;
									if (inst.in_unsafe && inst.operand_count >= 1
									    && inst.first_operand < function.operands.size())
									{
										const ValueId bv = function.operands[inst.first_operand];
										const VerificationType* bvt =
											InRange(bv, function.values.size())
												? Type(function.values[bv.value].type)
												: nullptr;
										if (bvt && bvt->kind == VerificationTypeKind::Pointer)
											is_unsafe_raw_ptr = true;
									}
									if (!is_unsafe_raw_ptr)
										record_dead(
											iid,
											inst,
											VerificationObligationKind::IndexInBounds
										);
								}
								break;
							case VerificationOperation::VectorExtract:
							case VerificationOperation::VectorInsert:
								record_dead(iid, inst, VerificationObligationKind::IndexInBounds);
								break;
							case VerificationOperation::SubSlice:
								record_dead(iid, inst, VerificationObligationKind::SubSliceInBounds);
								break;
							case VerificationOperation::AllocateAutomatic:
								record_dead(
									iid,
									inst,
									VerificationObligationKind::AutomaticAllocationFits
								);
								break;
							case VerificationOperation::Assert:
								record_dead(iid, inst, VerificationObligationKind::Assert);
								break;
							case VerificationOperation::EnsuresCheck:
								record_dead(iid, inst, VerificationObligationKind::EnsuresClause);
								break;
							case VerificationOperation::TerminationCheck:
								record_dead(
									iid,
									inst,
									VerificationObligationKind::TerminationDecreases
								);
								break;
							case VerificationOperation::LoopInvariant:
								if (inst.invariant_role != VerificationInvariantRole::Assume)
									record_dead(iid, inst, VerificationObligationKind::LoopInvariant);
								break;
							case VerificationOperation::StructInvariant:
								if (inst.invariant_role != VerificationInvariantRole::Assume)
									record_dead(
										iid,
										inst,
										VerificationObligationKind::StructInvariant
									);
								break;
							case VerificationOperation::RefinementCheck:
								if (inst.invariant_role != VerificationInvariantRole::Assume)
									record_dead(
										iid,
										inst,
										VerificationObligationKind::RefinementHolds
									);
								break;
							case VerificationOperation::RawPointer:
								if (!inst.in_unsafe)
									record_dead(
										iid,
										inst,
										VerificationObligationKind::RawPointerSafety
									);
								break;
							case VerificationOperation::Call:
							case VerificationOperation::SpecCall:
							case VerificationOperation::LemmaCall:
								if (inst.callee && InRange(inst.callee, m_module.functions.size()))
								{
									const VerificationFunction& callee =
										m_module.functions[inst.callee.value];
									if (callee.entry && InRange(callee.entry, callee.blocks.size()))
									{
										for (const VerificationInstruction& ci: callee.instructions)
											if (ci.operation == VerificationOperation::Assume)
												record_dead(
													iid,
													inst,
													VerificationObligationKind::RequiresClause
												);
									}
								}
								break;
							default: break;
						}
					}
					continue;
				}
				const BlockId     block_id        = BlockId::FromIndex(static_cast<std::uint32_t>(block));
				const std::size_t prev_unresolved = m_result.unresolved_count;
				const std::size_t prev_diags      = m_result.diagnostics.size();
				const std::size_t prev_outcomes   = m_result.outcomes.size();
				const std::size_t prev_certs      = m_result.certificate.obligations.size();
				TransferBlock(function, block_id, *inputs[block].facts, true);
				if (m_result.unresolved_count == prev_unresolved)
					continue;
				// Path-sensitive merge-point fallback: if an obligation at a forward
				// merge block (e.g. `decreases high - low` after `if/else`) could not
				// be proved from the joined facts, check whether EVERY reachable
				// incoming CFG edge independently discharges every obligation in this
				// block.
				bool                     has_backedge   = false;
				bool                     too_many_preds = false;
				SmallVector<BlockId, 8>  preds;
				for (std::size_t pred = 0; pred < function.blocks.size(); ++pred)
				{
					const VerificationTerminator& term = function.blocks[pred].terminator;
					for (std::uint32_t ei = term.first_edge; ei < term.first_edge + term.edge_count;
					     ++ei)
					{
						if (ei >= function.edges.size() || function.edges[ei].to != block_id)
							continue;
						if (pred >= block)
						{
							has_backedge = true;
							break;
						}
						if (inputs[pred].facts
						    && std::find(preds.begin(), preds.end(), BlockId::FromIndex(pred))
						           == preds.end())
						{
							if (preds.size() >= 8)
							{
								too_many_preds = true;
								break;
							}
							preds.push_back(BlockId::FromIndex(pred));
						}
					}
					if (has_backedge || too_many_preds)
						break;
				}
				if (has_backedge || too_many_preds || preds.size() < 2)
					continue;
				std::vector<Facts> incoming_edges;
				for (BlockId pred: preds)
				{
					TransferResult tr = TransferBlock(function, pred, *inputs[pred.value].facts, false);
					for (auto& succ: tr.successors)
						if (succ.first == block_id)
							incoming_edges.push_back(std::move(succ.second));
				}
				if (incoming_edges.size() < 2 || incoming_edges.size() > 8)
					continue;
				// In `--strict-kernel` mode, first try lifting per-edge proved
				// `TerminationCheck(next_m, old_m)` facts (`next_m < old_m` holding on EVERY
				// reachable incoming edge) into the joined block state so `TransferBlock` emits
				// a genuine elementary `FarkasTree` instead of `path_sensitive_merge`!
				if (m_options.strict_kernel)
				{
					Facts lifted = *inputs[block].facts;
					bool  added_term_fact = false;
					for (InstructionId ti = function.blocks[block].first_instruction;
					     ti && InRange(ti, function.instructions.size());
					     ti = function.instructions[ti.value].next)
					{
						const VerificationInstruction& tinst = function.instructions[ti.value];
						if (tinst.operation == VerificationOperation::TerminationCheck
						    && tinst.immediate == 1 && tinst.operand_count == 2)
						{
							const TermId next_m = OperandTerm(function, tinst, 0);
							const TermId old_m  = OperandTerm(function, tinst, 1);
							bool         all_ok = true;
							for (const Facts& ef: incoming_edges)
							{
								const Interval niv = EvaluateTerm(next_m, ef);
								if (!niv.known || niv.lower < 0
								    || !ProveStrictLess(next_m, old_m, ef))
								{
									all_ok = false;
									break;
								}
							}
							if (all_ok)
							{
								InsertSortedUnique(
									lifted.less_than,
									std::pair<TermId, TermId>{
										CanonicalAlias(next_m, lifted),
										CanonicalAlias(old_m, lifted)});
								added_term_fact = true;
							}
						}
					}
					if (added_term_fact)
					{
						m_result.diagnostics.resize(prev_diags);
						m_result.outcomes.resize(prev_outcomes);
						m_result.certificate.obligations.resize(prev_certs);
						m_result.unresolved_count = prev_unresolved;
						TransferBlock(function, block_id, lifted, true);
						if (m_result.unresolved_count == prev_unresolved)
							continue;
					}
				}
				const std::size_t saved_unresolved = m_result.unresolved_count;
				const std::size_t saved_diags      = m_result.diagnostics.size();
				const std::size_t saved_outcomes   = m_result.outcomes.size();
				const std::size_t saved_certs      = m_result.certificate.obligations.size();
				bool              all_edges_proved = true;
				std::vector<ObligationCertificate> first_edge_certs;
				for (std::size_t edge_i = 0; edge_i < incoming_edges.size(); ++edge_i)
				{
					const std::size_t before       = m_result.unresolved_count;
					const std::size_t before_certs = m_result.certificate.obligations.size();
					TransferBlock(function, block_id, incoming_edges[edge_i], true);
					if (m_result.unresolved_count != before)
					{
						all_edges_proved = false;
						break;
					}
					if (edge_i == 0)
					{
						first_edge_certs.assign(
							m_result.certificate.obligations.begin()
								+ static_cast<std::ptrdiff_t>(before_certs),
							m_result.certificate.obligations.end()
						);
						for (std::size_t ci = 0; ci < first_edge_certs.size(); ++ci)
						{
							ObligationCertificate& c = first_edge_certs[ci];
							std::uint32_t          idx = 0;
							for (std::size_t pi = 0; pi < ci; ++pi)
							{
								const ObligationCertificate& prev = first_edge_certs[pi];
								if (prev.function_id == c.function_id
								    && prev.instruction_id == c.instruction_id
								    && prev.kind == c.kind)
									++idx;
							}
							c.clause_index      = idx;
							c.witness           = ProofWitness{};
							c.witness.kind      = ProofWitnessKind::DomainStep;
							c.witness.rule_name = "path_sensitive_merge";
						}
					}
				}
				m_result.diagnostics.resize(saved_diags);
				m_result.outcomes.resize(saved_outcomes);
				m_result.certificate.obligations.resize(saved_certs);
				m_result.unresolved_count = saved_unresolved;
				if (all_edges_proved)
				{
					// Preserve elementary witnesses that already proved cleanly on the joined
					// block, using `path_sensitive_merge` only for obligations that failed on
					// the joined block!
					for (std::size_t ci = 0; ci < first_edge_certs.size(); ++ci)
					{
						auto& dst = first_edge_certs[ci];
						for (std::size_t ji = prev_certs; ji < saved_certs; ++ji)
						{
							const auto& jc = m_result.certificate.obligations[ji];
							if (jc.function_id == dst.function_id
							    && jc.instruction_id == dst.instruction_id
							    && jc.kind == dst.kind
							    && jc.clause_index == dst.clause_index
							    && jc.witness.kind != ProofWitnessKind::DomainStep)
							{
								dst.witness = jc.witness;
								break;
							}
						}
					}
					m_result.diagnostics.resize(prev_diags);
					m_result.unresolved_count = prev_unresolved;
					m_result.certificate.obligations.resize(prev_certs);
					m_result.certificate.obligations.insert(
						m_result.certificate.obligations.end(),
						std::make_move_iterator(first_edge_certs.begin()),
						std::make_move_iterator(first_edge_certs.end())
					);
					for (std::size_t oi = prev_outcomes; oi < m_result.outcomes.size(); ++oi)
						m_result.outcomes[oi].proved = true;
				}
			}
		}

		void IRProver::PrepareCalledSummaries()
		{
			// Precompute summaries ONCE in deterministic ascending `FunctionId` order for
			// every non-imported function with a body that is either a `spec` function or
			// referenced as a callee anywhere in the module. Each per-slot worker clones
			// this immutable template so every slot gets instant O(1) summary cache hits
			// and bit-identical `.rhcert` bytes regardless of thread count or scheduling.
			std::vector<bool> needed(m_module.functions.size(), false);
			for (std::size_t fi = 0; fi < m_module.functions.size(); ++fi)
			{
				const VerificationFunction& fn = m_module.functions[fi];
				if (fn.is_spec)
					needed[fi] = true;
				for (const VerificationInstruction& inst: fn.instructions)
				{
					if ((inst.operation == VerificationOperation::Call
					     || inst.operation == VerificationOperation::SpecCall
					     || inst.operation == VerificationOperation::LemmaCall)
					    && InRange(inst.callee, m_module.functions.size()))
					{
						const VerificationFunction& callee =
							m_module.functions[inst.callee.value];
						if (callee.is_spec || (!callee.is_imported && callee.entry))
							needed[inst.callee.value] = true;
					}
				}
			}
			for (std::size_t fi = 0; fi < m_module.functions.size(); ++fi)
			{
				if (m_options.cancel_flag
				    && m_options.cancel_flag->load(std::memory_order_relaxed))
				{
					m_result.cancelled = true;
					return;
				}
				if (needed[fi])
				{
					m_fact_storage.Reset();
					InvalidateQueryCaches();
					(void)GetFunctionSummary(m_module.functions[fi]);
					if (m_result.cancelled)
						return;
				}
			}
		}

		VerificationProofResult IRProver::RunOne(std::size_t function_index)
		{
			m_result           = VerificationProofResult{};
			m_result.checked   = true;
			m_result.supported = true;
			m_fact_storage.Reset();
			InvalidateQueryCaches();
			AnalyzeFunction(m_module.functions[function_index], true);
			m_result.statistics.functions_reproved = m_result.cancelled ? 0 : 1;
			m_result.statistics.terms_interned     = m_terms.Size();
			m_result.statistics.peak_fact_chunks   = m_fact_storage.PeakChunkCount();
			m_result.statistics.fact_arena_pages   = m_fact_storage.PageCount();
			m_result.complete =
				!m_result.cancelled && m_result.supported && m_result.unresolved_count == 0;
			return std::move(m_result);
		}

		struct FnvHasher
		{
			std::uint64_t state = 14695981039346656037ULL;

			void Byte(std::uint8_t b)
			{
				state ^= b;
				state *= 1099511628211ULL;
			}
			void U64(std::uint64_t v)
			{
				for (int shift = 0; shift < 64; shift += 8)
					Byte(static_cast<std::uint8_t>((v >> shift) & 0xFFu));
			}
			void U32(std::uint32_t v) { U64(v); }
			void Bool(bool v) { Byte(v ? 1 : 0); }
			void Str(std::string_view s)
			{
				U64(s.size());
				for (char c: s)
					Byte(static_cast<std::uint8_t>(c));
			}
		};

		struct Sha256ByteSink
		{
			std::vector<std::uint8_t> bytes;

			void Byte(std::uint8_t b) { bytes.push_back(b); }
			void U64(std::uint64_t v)
			{
				for (int shift = 0; shift < 64; shift += 8)
					bytes.push_back(static_cast<std::uint8_t>((v >> shift) & 0xFFu));
			}
			void U32(std::uint32_t v)
			{
				for (int shift = 0; shift < 32; shift += 8)
					bytes.push_back(static_cast<std::uint8_t>((v >> shift) & 0xFFu));
			}
			void Bool(bool v) { bytes.push_back(v ? 1u : 0u); }
			void Str(std::string_view s)
			{
				U64(s.size());
				bytes.insert(
					bytes.end(),
					reinterpret_cast<const std::uint8_t*>(s.data()),
					reinterpret_cast<const std::uint8_t*>(s.data()) + s.size()
				);
			}
			void RawBytes(const std::uint8_t* p, std::size_t n)
			{
				bytes.insert(bytes.end(), p, p + n);
			}
			std::array<std::uint8_t, 32> Digest() const
			{
				return Sha256(bytes.data(), bytes.size());
			}
		};

		template<typename Hasher>
		void HashVerificationTypeImpl(
			Hasher&                           h,
			const VerificationModule&         mod,
			VerificationTypeId                id,
			std::unordered_set<std::uint32_t>& visited
		)
		{
			if (!InRange(id, mod.types.size()))
			{
				h.Byte(0);
				return;
			}
			if (!visited.insert(id.value).second)
			{
				h.Byte(2);
				h.Str(mod.String(mod.types[id.value].name));
				return;
			}
			h.Byte(1);
			const VerificationType& t = mod.types[id.value];
			h.Byte(static_cast<std::uint8_t>(t.kind));
			h.Str(mod.String(t.name));
			h.U64(t.array_length);
			h.U64(t.byte_size);
			h.U32(t.bit_width);
			h.Bool(t.is_signed);
			h.Bool(t.is_const);
			h.Bool(t.is_secret);
			HashVerificationTypeImpl(h, mod, t.element, visited);
			visited.erase(id.value);
		}

		template<typename Hasher>
		void HashVerificationType(
			Hasher&                   h,
			const VerificationModule& mod,
			VerificationTypeId        id
		)
		{
			std::unordered_set<std::uint32_t> visited;
			HashVerificationTypeImpl(h, mod, id, visited);
		}

		// Hash a value expression DAG inside `fn` structurally with memoization
		// (independent of raw ValueId/InstructionId/BlockId numbering or source spans,
		// with no depth cutoff that could cause false fingerprint collisions).
		template<typename Hasher>
		void HashValueExpr(
			Hasher&                                       h,
			const VerificationModule&                     mod,
			const VerificationFunction&                   fn,
			ValueId                                       val,
			std::unordered_map<std::uint32_t, std::uint32_t>& memo
		)
		{
			if (!InRange(val, fn.values.size()))
			{
				h.Byte(0);
				return;
			}
			if (const auto mit = memo.find(val.value); mit != memo.end())
			{
				h.Byte(3);
				h.U32(mit->second);
				return;
			}
			const std::uint32_t visit_id = static_cast<std::uint32_t>(memo.size());
			memo.emplace(val.value, visit_id);
			const InstructionId def_id = fn.values[val.value].definition;
			if (!InRange(def_id, fn.instructions.size()))
			{
				h.Byte(1);
				return;
			}
			h.Byte(2);
			const VerificationInstruction& ins = fn.instructions[def_id.value];
			h.Byte(static_cast<std::uint8_t>(ins.operation));
			HashVerificationType(h, mod, ins.type);
			h.U64(ins.immediate);
			h.Bool(ins.in_wrapping);
			h.Bool(ins.immediate_negative);
			h.Str(mod.String(ins.member));
			if (ins.callee && InRange(ins.callee, mod.functions.size()))
				h.Str(mod.String(mod.functions[ins.callee.value].name));
			if (ins.place && InRange(ins.place, fn.places.size()))
			{
				// Hash the full parent chain to the root with cycle detection (no depth
				// cutoff) so arbitrarily deep nested fields (`b.l.v` vs `b.r.v`) NEVER
				// collide in contract fingerprints!
				std::unordered_set<std::uint32_t> seen_places;
				PlaceId                           cur_p = ins.place;
				while (cur_p && InRange(cur_p, fn.places.size())
				       && seen_places.insert(cur_p.value).second)
				{
					const VerificationPlace& p = fn.places[cur_p.value];
					h.Byte(0xD0);
					h.Byte(static_cast<std::uint8_t>(p.kind));
					h.U32(p.field_index);
					if (p.symbol && InRange(p.symbol, fn.symbols.size()))
					{
						h.Byte(static_cast<std::uint8_t>(fn.symbols[p.symbol.value].kind));
						h.Str(mod.String(fn.symbols[p.symbol.value].name));
					}
					cur_p = p.parent;
				}
				h.Byte(0xD1);
			}
			h.U32(ins.operand_count);
			for (std::uint32_t i = 0; i < ins.operand_count; ++i)
				if (ins.first_operand + i < fn.operands.size())
					HashValueExpr(h, mod, fn, fn.operands[ins.first_operand + i], memo);
			h.U32(ins.phi_input_count);
			for (std::uint32_t i = 0; i < ins.phi_input_count; ++i)
			{
				if (ins.first_phi_input + i < fn.phi_inputs.size())
				{
					const VerificationPhiInput& pi = fn.phi_inputs[ins.first_phi_input + i];
					h.Byte(0xF1);
					HashValueExpr(h, mod, fn, pi.value, memo);
					if (pi.predecessor && InRange(pi.predecessor, fn.blocks.size()))
					{
						const VerificationBlock& pb = fn.blocks[pi.predecessor.value];
						h.Byte(static_cast<std::uint8_t>(pb.terminator.kind));
						if (pb.terminator.value)
							HashValueExpr(h, mod, fn, pb.terminator.value, memo);
						for (std::uint32_t ei = 0; ei < pb.terminator.edge_count; ++ei)
						{
							if (pb.terminator.first_edge + ei >= fn.edges.size())
								continue;
							const VerificationEdge& e = fn.edges[pb.terminator.first_edge + ei];
							if (e.to == ins.block)
							{
								h.Byte(static_cast<std::uint8_t>(e.kind));
								if (e.condition)
									HashValueExpr(h, mod, fn, e.condition, memo);
								h.U64(e.case_lower);
								h.U64(e.case_upper);
								h.Bool(e.case_lower_negative);
								h.Bool(e.case_upper_negative);
							}
						}
					}
				}
			}
			if (ins.sub_block && InRange(ins.sub_block, fn.blocks.size()))
			{
				// Hash the FULL reachable CFG of a quantifier / nested `sub_block`
				// (including multi-block short-circuit `&&`/`||`/`?:`, phis, and edges).
				std::unordered_map<std::uint32_t, std::uint32_t> sub_blk_id;
				std::vector<std::uint32_t>                       sbfs;
				sub_blk_id[ins.sub_block.value] = 0;
				sbfs.push_back(ins.sub_block.value);
				for (std::size_t qi = 0; qi < sbfs.size(); ++qi)
				{
					const std::uint32_t      bi  = sbfs[qi];
					const VerificationBlock& blk = fn.blocks[bi];
					h.Byte(0xD2);
					h.U32(sub_blk_id[bi]);
					for (InstructionId sid = blk.first_instruction;
					     sid && InRange(sid, fn.instructions.size());
					     sid = fn.instructions[sid.value].next)
					{
						const VerificationInstruction& sins = fn.instructions[sid.value];
						h.Byte(0xD3);
						h.Byte(static_cast<std::uint8_t>(sins.operation));
						HashVerificationType(h, mod, sins.type);
						h.U64(sins.immediate);
						h.Bool(sins.immediate_negative);
						h.Bool(sins.in_wrapping);
						h.Bool(sins.in_unsafe);
						h.U32(sins.operand_count);
						for (std::uint32_t oi = 0; oi < sins.operand_count; ++oi)
							if (sins.first_operand + oi < fn.operands.size())
								HashValueExpr(
									h, mod, fn, fn.operands[sins.first_operand + oi], memo
								);
						h.U32(sins.phi_input_count);
						for (std::uint32_t pi = 0; pi < sins.phi_input_count; ++pi)
							if (sins.first_phi_input + pi < fn.phi_inputs.size())
								HashValueExpr(
									h, mod, fn, fn.phi_inputs[sins.first_phi_input + pi].value,
									memo
								);
					}
					h.Byte(0xD4);
					h.Byte(static_cast<std::uint8_t>(blk.terminator.kind));
					if (blk.terminator.value)
						HashValueExpr(h, mod, fn, blk.terminator.value, memo);
					h.U32(blk.terminator.edge_count);
					for (std::uint32_t ei = 0; ei < blk.terminator.edge_count; ++ei)
					{
						if (blk.terminator.first_edge + ei >= fn.edges.size())
							continue;
						const VerificationEdge& edge = fn.edges[blk.terminator.first_edge + ei];
						h.Byte(static_cast<std::uint8_t>(edge.kind));
						if (edge.condition)
							HashValueExpr(h, mod, fn, edge.condition, memo);
						h.U64(edge.case_lower);
						h.U64(edge.case_upper);
						h.Bool(edge.case_lower_negative);
						h.Bool(edge.case_upper_negative);
						if (edge.to && InRange(edge.to, fn.blocks.size()))
						{
							auto [it, inserted] = sub_blk_id.emplace(
								edge.to.value, static_cast<std::uint32_t>(sbfs.size())
							);
							if (inserted)
								sbfs.push_back(edge.to.value);
							h.U32(it->second);
						}
					}
				}
			}
		}

		// Hash the full normalized IR of one function, omitting all source spans/OriginIds
		// and resolving TypeIds/FunctionIds/StringIds by content so edits to other
		// functions or line shifts do not alter the fingerprint.
		template<typename Hasher>
		void HashFunctionFullIR(
			Hasher&                     h,
			const VerificationModule&   mod,
			const VerificationFunction& fn
		)
		{
			h.Str(mod.String(fn.name));
			HashVerificationType(h, mod, fn.return_type);
			h.Bool(fn.is_extern);
			h.Bool(fn.is_imported);
			h.Bool(fn.is_export);
			h.Bool(fn.is_spec);
			h.Bool(fn.is_lemma);
			h.Bool(fn.is_global_initializer);
			h.Bool(fn.is_contract_pure);
			h.Bool(fn.has_explicit_ensures);
			h.Bool(fn.has_explicit_modifies);
			h.U64(fn.modifies_params.size());
			for (std::uint8_t m: fn.modifies_params)
				h.Byte(m);
			h.U64(fn.target_features.size());
			for (const std::string& feat: fn.target_features)
				h.Str(feat);
			h.U32(fn.entry.value);
			h.U32(fn.ensures_block.value);

			h.U64(fn.symbols.size());
			for (const VerificationSymbol& s: fn.symbols)
			{
				h.Str(mod.String(s.name));
				HashVerificationType(h, mod, s.type);
				h.U32(s.place.value);
				h.U32(s.snapshot_of.value);
				h.Byte(static_cast<std::uint8_t>(s.kind));
				h.Bool(s.is_mutable);
				h.Bool(s.noalias);
				h.Bool(s.out);
			}
			h.U64(fn.places.size());
			for (const VerificationPlace& p: fn.places)
			{
				h.U32(p.symbol.value);
				HashVerificationType(h, mod, p.type);
				h.U32(p.region.value);
				h.U32(p.parent.value);
				h.U32(p.field_index);
				h.Byte(static_cast<std::uint8_t>(p.kind));
				h.Bool(p.is_mutable);
			}
			h.U64(fn.regions.size());
			for (const VerificationRegion& r: fn.regions)
			{
				h.Byte(static_cast<std::uint8_t>(r.kind));
				h.U32(r.root.value);
				h.U32(r.parent.value);
				h.Bool(r.has_const_element_range);
				h.U64(r.const_element_min_mag);
				h.Bool(r.const_element_min_neg);
				h.U64(r.const_element_max_mag);
				h.Bool(r.const_element_max_neg);
			}
			h.U64(fn.address_taken_places.size());
			for (PlaceId p: fn.address_taken_places)
				h.U32(p.value);
			h.U64(fn.region_alias_edges.size());
			for (const auto& [a, b]: fn.region_alias_edges)
			{
				h.U32(a.value);
				h.U32(b.value);
			}
			h.U64(fn.unknown_alias_regions.size());
			for (RegionId r: fn.unknown_alias_regions)
				h.U32(r.value);
			h.U64(fn.blocks.size());
			for (const VerificationBlock& b: fn.blocks)
			{
				h.Str(mod.String(b.name));
				h.U32(b.first_instruction.value);
				h.U32(b.last_instruction.value);
				h.Byte(static_cast<std::uint8_t>(b.terminator.kind));
				h.U32(b.terminator.value.value);
				h.U32(b.terminator.first_edge);
				h.U32(b.terminator.edge_count);
				h.Bool(b.terminator.diagnose_impossible);
			}
			h.U64(fn.instructions.size());
			for (const VerificationInstruction& ins: fn.instructions)
			{
				h.Byte(static_cast<std::uint8_t>(ins.operation));
				h.U32(ins.block.value);
				h.U32(ins.next.value);
				h.U32(ins.result.value);
				HashVerificationType(h, mod, ins.type);
				h.U32(ins.place.value);
				h.U32(ins.region.value);
				if (ins.callee && InRange(ins.callee, mod.functions.size()))
				{
					h.Byte(1);
					h.Str(mod.String(mod.functions[ins.callee.value].name));
				}
				else
					h.Byte(0);
				h.U32(ins.sub_block.value);
				h.Str(mod.String(ins.member));
				h.U32(ins.first_operand);
				h.U32(ins.operand_count);
				h.U32(ins.first_phi_input);
				h.U32(ins.phi_input_count);
				h.U32(ins.first_effect);
				h.U32(ins.effect_count);
				h.U64(ins.immediate);
				h.Byte(static_cast<std::uint8_t>(ins.invariant_role));
				h.Bool(ins.in_wrapping);
				h.Bool(ins.in_unsafe);
				h.Bool(ins.is_augmented_assignment);
				h.Bool(ins.immediate_negative);
			}
			h.U64(fn.operands.size());
			for (ValueId v: fn.operands)
				h.U32(v.value);
			h.U64(fn.phi_inputs.size());
			for (const VerificationPhiInput& phi: fn.phi_inputs)
			{
				h.U32(phi.predecessor.value);
				h.U32(phi.value.value);
			}
			h.U64(fn.effects.size());
			for (const VerificationEffect& e: fn.effects)
			{
				h.Byte(static_cast<std::uint8_t>(e.kind));
				h.U32(e.place.value);
				h.U32(e.region.value);
			}
			h.U64(fn.edges.size());
			for (const VerificationEdge& e: fn.edges)
			{
				h.U32(e.from.value);
				h.U32(e.to.value);
				h.U32(e.condition.value);
				h.Byte(static_cast<std::uint8_t>(e.kind));
				h.U64(e.case_lower);
				h.U64(e.case_upper);
				h.Bool(e.case_lower_negative);
				h.Bool(e.case_upper_negative);
			}
			h.U64(fn.values.size());
			for (const VerificationValue& v: fn.values)
			{
				HashVerificationType(h, mod, v.type);
				h.U32(v.definition.value);
			}
			h.U64(fn.out_param_fields_known.size());
			for (bool k: fn.out_param_fields_known)
				h.Bool(k);
			h.U64(fn.out_param_written_masks.size());
			for (std::uint64_t m: fn.out_param_written_masks)
				h.U64(m);
		}

		// Hash ONLY the public contract boundary of `callee` (signature, parameter
		// qualifiers, `modifies_mask`, `requires` Assume expressions, and `ensures`
		// expressions) so editing an `ensures`-annotated callee's body without changing
		// its contract does NOT invalidate callers!
		template<typename Hasher>
		void HashFunctionContract(
			Hasher&                     h,
			const VerificationModule&   mod,
			const VerificationFunction& fn
		)
		{
			h.Str(mod.String(fn.name));
			HashVerificationType(h, mod, fn.return_type);
			h.Bool(fn.is_extern);
			h.Bool(fn.is_imported);
			h.Bool(fn.is_export);
			h.Bool(fn.is_spec);
			h.Bool(fn.is_lemma);
			h.Bool(fn.is_contract_pure);
			h.Bool(fn.has_explicit_ensures);
			h.Bool(fn.has_explicit_modifies);
			h.U64(fn.modifies_params.size());
			for (std::uint8_t m: fn.modifies_params)
				h.Byte(m);
			h.U64(fn.target_features.size());
			for (const std::string& feat: fn.target_features)
				h.Str(feat);
			h.U64(fn.out_param_fields_known.size());
			for (bool k: fn.out_param_fields_known)
				h.Bool(k);
			h.U64(fn.out_param_written_masks.size());
			for (std::uint64_t m: fn.out_param_written_masks)
				h.U64(m);
			for (const VerificationSymbol& s: fn.symbols)
			{
				if (s.kind != VerificationSymbolKind::Parameter)
					continue;
				h.Str(mod.String(s.name));
				HashVerificationType(h, mod, s.type);
				h.Bool(s.is_mutable);
				h.Bool(s.noalias);
				h.Bool(s.out);
			}
			std::unordered_map<std::uint32_t, std::uint32_t> expr_memo;
			// Hash the complete backward-reachable entry-contract CFG leading to every
			// `Assume` instruction (capturing short-circuit `&&`/`||`/`?:`, `Phi`, and
			// branch edge conditions — not just single-block `Assume` operands!).
			{
				std::vector<std::vector<std::uint32_t>> preds(fn.blocks.size());
				for (const VerificationEdge& e: fn.edges)
					if (e.from && InRange(e.from, fn.blocks.size()) && e.to
					    && InRange(e.to, fn.blocks.size()))
						preds[e.to.value].push_back(e.from.value);
				std::vector<bool>        in_assume_slice(fn.blocks.size(), false);
				std::vector<std::uint32_t> work;
				for (const VerificationInstruction& ins: fn.instructions)
				{
					if (ins.operation == VerificationOperation::Assume && ins.operand_count == 1
					    && ins.first_operand < fn.operands.size())
					{
						h.Byte(0xA1);
						HashValueExpr(h, mod, fn, fn.operands[ins.first_operand], expr_memo);
						if (ins.block && InRange(ins.block, fn.blocks.size())
						    && !in_assume_slice[ins.block.value])
						{
							in_assume_slice[ins.block.value] = true;
							work.push_back(ins.block.value);
						}
					}
				}
				while (!work.empty())
				{
					const std::uint32_t cur = work.back();
					work.pop_back();
					for (std::uint32_t p: preds[cur])
						if (!in_assume_slice[p])
						{
							in_assume_slice[p] = true;
							work.push_back(p);
						}
				}
				if (fn.entry && InRange(fn.entry, fn.blocks.size())
				    && in_assume_slice[fn.entry.value])
				{
					std::unordered_map<std::uint32_t, std::uint32_t> local_blk_id;
					std::vector<std::uint32_t>                       bfs;
					local_blk_id[fn.entry.value] = 0;
					bfs.push_back(fn.entry.value);
					for (std::size_t qi = 0; qi < bfs.size(); ++qi)
					{
						const std::uint32_t      bi  = bfs[qi];
						const VerificationBlock& blk = fn.blocks[bi];
						h.Byte(0xA2);
						h.U32(local_blk_id[bi]);
						for (InstructionId iid = blk.first_instruction;
						     iid && InRange(iid, fn.instructions.size());
						     iid = fn.instructions[iid.value].next)
						{
							const VerificationInstruction& ins = fn.instructions[iid.value];
							if (ins.operation == VerificationOperation::Assume)
							{
								h.Byte(0xA3);
								h.U32(ins.operand_count);
								for (std::uint32_t oi = 0; oi < ins.operand_count; ++oi)
									if (ins.first_operand + oi < fn.operands.size())
										HashValueExpr(
											h, mod, fn, fn.operands[ins.first_operand + oi],
											expr_memo
										);
							}
						}
						bool has_internal_assume_edge = false;
						for (std::uint32_t ei = 0; ei < blk.terminator.edge_count; ++ei)
						{
							if (blk.terminator.first_edge + ei >= fn.edges.size())
								continue;
							const VerificationEdge& edge =
								fn.edges[blk.terminator.first_edge + ei];
							if (edge.to && InRange(edge.to, fn.blocks.size())
							    && in_assume_slice[edge.to.value])
							{
								has_internal_assume_edge = true;
								break;
							}
						}
						if (has_internal_assume_edge)
						{
							h.Byte(static_cast<std::uint8_t>(blk.terminator.kind));
							if (blk.terminator.value)
								HashValueExpr(h, mod, fn, blk.terminator.value, expr_memo);
							for (std::uint32_t ei = 0; ei < blk.terminator.edge_count; ++ei)
							{
								if (blk.terminator.first_edge + ei >= fn.edges.size())
									continue;
								const VerificationEdge& edge =
									fn.edges[blk.terminator.first_edge + ei];
								if (!edge.to || !InRange(edge.to, fn.blocks.size())
								    || !in_assume_slice[edge.to.value])
									continue;
								h.Byte(0xA4);
								h.Byte(static_cast<std::uint8_t>(edge.kind));
								if (edge.condition)
									HashValueExpr(h, mod, fn, edge.condition, expr_memo);
								h.U64(edge.case_lower);
								h.U64(edge.case_upper);
								h.Bool(edge.case_lower_negative);
								h.Bool(edge.case_upper_negative);
								auto [it, inserted] = local_blk_id.emplace(
									edge.to.value, static_cast<std::uint32_t>(bfs.size())
								);
								if (inserted)
									bfs.push_back(edge.to.value);
								h.U32(it->second);
							}
						}
					}
				}
			}
			if (fn.has_explicit_ensures && InRange(fn.ensures_block, fn.blocks.size()))
			{
				// Fingerprint the ENTIRE reachable postcondition CFG (including
				// short-circuit `&&`/`||`/`?:` branches, phi inputs, and edges).
				std::unordered_map<std::uint32_t, std::uint32_t> local_blk_id;
				std::vector<std::uint32_t>                       bfs;
				local_blk_id[fn.ensures_block.value] = 0;
				bfs.push_back(fn.ensures_block.value);
				for (std::size_t qi = 0; qi < bfs.size(); ++qi)
				{
					const std::uint32_t      bi  = bfs[qi];
					const VerificationBlock& blk = fn.blocks[bi];
					h.Byte(0xE0);
					h.U32(local_blk_id[bi]);
					for (InstructionId iid = blk.first_instruction;
					     iid && InRange(iid, fn.instructions.size());
					     iid = fn.instructions[iid.value].next)
					{
						const VerificationInstruction& ins = fn.instructions[iid.value];
						h.Byte(0xE1);
						h.Byte(static_cast<std::uint8_t>(ins.operation));
						HashVerificationType(h, mod, ins.type);
						h.U64(ins.immediate);
						h.Bool(ins.immediate_negative);
						h.Bool(ins.in_wrapping);
						h.Bool(ins.in_unsafe);
						h.U32(ins.operand_count);
						for (std::uint32_t oi = 0; oi < ins.operand_count; ++oi)
							if (ins.first_operand + oi < fn.operands.size())
								HashValueExpr(
									h,
									mod,
									fn,
									fn.operands[ins.first_operand + oi],
									expr_memo
								);
						h.U32(ins.phi_input_count);
						for (std::uint32_t pi = 0; pi < ins.phi_input_count; ++pi)
							if (ins.first_phi_input + pi < fn.phi_inputs.size())
								HashValueExpr(
									h,
									mod,
									fn,
									fn.phi_inputs[ins.first_phi_input + pi].value,
									expr_memo
								);
					}
					h.Byte(0xE2);
					h.Byte(static_cast<std::uint8_t>(blk.terminator.kind));
					if (blk.terminator.value)
						HashValueExpr(h, mod, fn, blk.terminator.value, expr_memo);
					h.U32(blk.terminator.edge_count);
					for (std::uint32_t ei = 0; ei < blk.terminator.edge_count; ++ei)
					{
						if (blk.terminator.first_edge + ei >= fn.edges.size())
							continue;
						const VerificationEdge& edge = fn.edges[blk.terminator.first_edge + ei];
						h.Byte(static_cast<std::uint8_t>(edge.kind));
						if (edge.condition)
							HashValueExpr(h, mod, fn, edge.condition, expr_memo);
						h.U64(edge.case_lower);
						h.U64(edge.case_upper);
						h.Bool(edge.case_lower_negative);
						h.Bool(edge.case_upper_negative);
						if (edge.to && InRange(edge.to, fn.blocks.size()))
						{
							auto [it, inserted] = local_blk_id.emplace(
								edge.to.value,
								static_cast<std::uint32_t>(bfs.size())
							);
							if (inserted)
								bfs.push_back(edge.to.value);
							h.U32(it->second);
						}
					}
				}
			}
		}

		std::uint64_t HashGlobalContext(
			const VerificationModule& mod,
			const std::string&        solver_version,
			std::uint64_t             rlimit,
			bool                      strict_kernel
		)
		{
			FnvHasher h;
			h.Str("rhenium-fn-fp-v3");
			h.Str(solver_version);
			h.U64(rlimit);
			h.Bool(strict_kernel);

			std::vector<std::size_t> enum_order(mod.enums.size());
			std::iota(enum_order.begin(), enum_order.end(), 0);
			std::sort(
				enum_order.begin(),
				enum_order.end(),
				[&](std::size_t a, std::size_t b)
				{ return mod.String(mod.enums[a].name) < mod.String(mod.enums[b].name); }
			);
			h.U64(enum_order.size());
			for (std::size_t ei: enum_order)
			{
				const VerificationEnum& e = mod.enums[ei];
				h.Str(mod.String(e.name));
				HashVerificationType(h, mod, e.type);
				h.U32(e.case_count);
				for (std::uint32_t k = 0; k < e.case_count; ++k)
					if (e.first_case + k < mod.enum_case_values.size())
						h.U64(mod.enum_case_values[e.first_case + k]);
			}

			// Global initializers and pure `spec` functions can influence any function.
			std::vector<std::size_t> shared_fns;
			for (std::size_t i = 0; i < mod.functions.size(); ++i)
				if (mod.functions[i].is_global_initializer || mod.functions[i].is_spec)
					shared_fns.push_back(i);
			std::sort(
				shared_fns.begin(),
				shared_fns.end(),
				[&](std::size_t a, std::size_t b)
				{ return mod.String(mod.functions[a].name) < mod.String(mod.functions[b].name); }
			);
			h.U64(shared_fns.size());
			for (std::size_t fi: shared_fns)
				HashFunctionFullIR(h, mod, mod.functions[fi]);
			return h.state;
		}

		std::uint64_t ComputeFunctionProofFingerprint(
			const VerificationModule& mod,
			std::size_t               fn_index,
			std::uint64_t             global_context_hash
		)
		{
			FnvHasher h;
			h.U64(global_context_hash);
			HashFunctionFullIR(h, mod, mod.functions[fn_index]);

			// Collect transitive callees so contract/summary changes invalidate callers
			// while edits to unrelated functions leave this fingerprint identical.
			std::vector<bool>        visited(mod.functions.size(), false);
			std::vector<std::size_t> queue;
			std::vector<std::size_t> callees;
			visited[fn_index] = true;
			queue.push_back(fn_index);
			while (!queue.empty())
			{
				const std::size_t cur = queue.back();
				queue.pop_back();
				for (const VerificationInstruction& ins: mod.functions[cur].instructions)
				{
					if (!ins.callee || !InRange(ins.callee, mod.functions.size()))
						continue;
					const std::size_t cid = ins.callee.value;
					if (visited[cid])
						continue;
					visited[cid] = true;
					callees.push_back(cid);
					// Only traverse through callees without an explicit opaque `ensures`
					// boundary (their inferred summaries may depend on their own callees).
					if (!mod.functions[cid].has_explicit_ensures && !mod.functions[cid].is_extern
					    && !mod.functions[cid].is_imported)
						queue.push_back(cid);
				}
			}
			std::sort(
				callees.begin(),
				callees.end(),
				[&](std::size_t a, std::size_t b)
				{ return mod.String(mod.functions[a].name) < mod.String(mod.functions[b].name); }
			);
			h.U64(callees.size());
			for (std::size_t cid: callees)
			{
				const VerificationFunction& callee = mod.functions[cid];
				HashFunctionContract(h, mod, callee);
				if (!callee.has_explicit_ensures && !callee.is_extern && !callee.is_imported
				    && callee.entry)
					HashFunctionFullIR(h, mod, callee);
			}
			return h.state;
		}
	}  // namespace

	std::optional<CachedFunctionProof> FunctionProofCache::Lookup(
		const std::string& name,
		std::uint64_t      fingerprint,
		std::uint32_t      origin_offset
	) const
	{
		std::lock_guard<std::mutex> lock(m_mutex);
		const auto                  it = m_entries.find(name);
		if (it == m_entries.end() || it->second.fingerprint != fingerprint)
			return std::nullopt;
		// Clean functions have zero diagnostics so shifting line numbers above them
		// never invalidates the cached result; failing functions re-prove when moved
		// so embedded line-number notes remain exact.
		if (!it->second.diagnostics.empty() && it->second.origin_offset != origin_offset)
			return std::nullopt;
		return it->second;
	}

	void FunctionProofCache::Store(const std::string& name, CachedFunctionProof entry)
	{
		std::lock_guard<std::mutex> lock(m_mutex);
		m_entries[name] = std::move(entry);
	}

	void FunctionProofCache::Clear()
	{
		std::lock_guard<std::mutex> lock(m_mutex);
		m_entries.clear();
	}

	std::size_t FunctionProofCache::Size() const
	{
		std::lock_guard<std::mutex> lock(m_mutex);
		return m_entries.size();
	}

	namespace
	{
		// Persistent content-addressed on-disk function proof cache (`.rhfn`, RHN-FNCACHE-SHA256-v2).
		// Soundness invariants:
		//  1. ONLY functions whose proofs are 100% elementary (0 `DomainStep` witnesses) are
		//     saved to or loaded from `.rhfn` disk entries, so even in non-strict mode a forged
		//     disk entry can NEVER smuggle prover-trusted `DomainStep` witnesses past the kernel!
		//  2. Every disk hit rebinds spans/ids to the live module and is independently re-verified
		//     by `VerifyProofCertificate` before `ProveVerificationIR` returns. Any tampered,
		//     corrupt, or mismatched entry fails closed and re-proves cleanly from scratch.
		constexpr std::uint8_t  kDiskFnCacheMagic[4]     = {'R', 'H', 'N', 'F'};
		constexpr std::uint32_t kDiskFnCacheVersion      = 1u;
		constexpr std::uint32_t kDiskFnMaxOutcomes       = 65536u;
		constexpr std::uint32_t kDiskFnMaxCertBytes      = 16u * 1024u * 1024u;
		constexpr char          kDiskFnCacheDomain[]     = "RHN-FNCACHE-SHA256-v2";
		constexpr char          kDiskFnCompilerVersion[] = "rheniumc 0.1.0";

		std::array<std::uint8_t, 32> ComputeGlobalContextSha256(
			const VerificationModule& mod,
			const ProofOptions&       options,
			const std::string&        solver_version
		)
		{
			Sha256ByteSink h;
			h.Str(kDiskFnCacheDomain);
			h.Str(kDiskFnCompilerVersion);
			h.U32(kProofCertificateVersion);
			h.Str(options.target_triple);
			h.Bool(options.strict_kernel);
			h.Str(options.smt.solver);
			h.Str(solver_version);
			h.U64(options.smt.rlimit);
			h.Str(mod.String(mod.name));

			std::vector<std::size_t> enum_order(mod.enums.size());
			std::iota(enum_order.begin(), enum_order.end(), 0);
			std::sort(
				enum_order.begin(),
				enum_order.end(),
				[&](std::size_t a, std::size_t b)
				{ return mod.String(mod.enums[a].name) < mod.String(mod.enums[b].name); }
			);
			h.U64(enum_order.size());
			for (std::size_t ei: enum_order)
			{
				const VerificationEnum& e = mod.enums[ei];
				h.Str(mod.String(e.name));
				HashVerificationType(h, mod, e.type);
				h.U32(e.case_count);
				for (std::uint32_t c = 0; c < e.case_count; ++c)
					if (e.first_case + c < mod.enum_case_values.size())
						h.U64(mod.enum_case_values[e.first_case + c]);
			}

			std::vector<std::size_t> shared_fns;
			for (std::size_t i = 0; i < mod.functions.size(); ++i)
				if (mod.functions[i].is_global_initializer || mod.functions[i].is_spec)
					shared_fns.push_back(i);
			std::sort(
				shared_fns.begin(),
				shared_fns.end(),
				[&](std::size_t a, std::size_t b)
				{ return mod.String(mod.functions[a].name) < mod.String(mod.functions[b].name); }
			);
			h.U64(shared_fns.size());
			for (std::size_t fi: shared_fns)
				HashFunctionFullIR(h, mod, mod.functions[fi]);
			return h.Digest();
		}

		std::array<std::uint8_t, 32> ComputeDiskFunctionCacheKey(
			const VerificationModule&           mod,
			std::size_t                         fn_index,
			const std::array<std::uint8_t, 32>& global_ctx_digest
		)
		{
			Sha256ByteSink h;
			h.Str(kDiskFnCacheDomain);
			h.RawBytes(global_ctx_digest.data(), global_ctx_digest.size());
			const VerificationFunction& target_fn = mod.functions[fn_index];
			HashFunctionFullIR(h, mod, target_fn);
			// Include function-relative line/column positions so shifts ABOVE this function
			// still hit the cache while internal reformatting invalidates cleanly to guarantee
			// 100% bit-identical `.rhcert` spans.
			if (InRange(target_fn.origin, mod.origins.size()))
			{
				const SourceSpan& fsp = mod.origins[target_fn.origin.value].span;
				h.U64(fsp.end.offset >= fsp.begin.offset ? (fsp.end.offset - fsp.begin.offset) : 0);
				for (const VerificationInstruction& ins: target_fn.instructions)
				{
					if (InRange(ins.origin, mod.origins.size()))
					{
						const SourceSpan& isp = mod.origins[ins.origin.value].span;
						h.U32(isp.begin.line >= fsp.begin.line ? (isp.begin.line - fsp.begin.line)
						                                       : ~std::uint32_t{0});
						h.U32(isp.begin.column);
					}
					else
						h.Byte(0);
				}
			}

			std::vector<bool>        visited(mod.functions.size(), false);
			std::vector<std::size_t> queue;
			std::vector<std::size_t> callees;
			visited[fn_index] = true;
			queue.push_back(fn_index);
			while (!queue.empty())
			{
				const std::size_t cur = queue.back();
				queue.pop_back();
				for (const VerificationInstruction& ins: mod.functions[cur].instructions)
				{
					if (!ins.callee || !InRange(ins.callee, mod.functions.size()))
						continue;
					const std::size_t cid = ins.callee.value;
					if (visited[cid])
						continue;
					visited[cid] = true;
					callees.push_back(cid);
					if (!mod.functions[cid].has_explicit_ensures && !mod.functions[cid].is_extern
					    && !mod.functions[cid].is_imported)
						queue.push_back(cid);
				}
			}
			std::sort(
				callees.begin(),
				callees.end(),
				[&](std::size_t a, std::size_t b)
				{ return mod.String(mod.functions[a].name) < mod.String(mod.functions[b].name); }
			);
			h.U64(callees.size());
			for (std::size_t cid: callees)
			{
				const VerificationFunction& callee = mod.functions[cid];
				HashFunctionContract(h, mod, callee);
				if (!callee.has_explicit_ensures && !callee.is_extern && !callee.is_imported
				    && callee.entry)
					HashFunctionFullIR(h, mod, callee);
			}
			return h.Digest();
		}

		std::filesystem::path DiskFunctionCachePath(
			const std::string&                  cache_dir,
			const std::array<std::uint8_t, 32>& key
		)
		{
			const std::string hex = Sha256Hex(key);
			return std::filesystem::path(cache_dir) / hex.substr(0, 2) / (hex + ".rhfn");
		}

		bool LoadDiskFunctionProof(
			const std::filesystem::path&        path,
			const std::array<std::uint8_t, 32>& expected_key,
			const VerificationModule&           module,
			std::size_t                         fn_index,
			VerificationProofResult&            out_res
		)
		{
			// Refuse symlinked or non-regular files and world-writable/foreign-owned cache
			// directories or files; open non-blocking so a planted FIFO can never stall.
			const std::filesystem::path shard_dir = path.parent_path();
			const std::filesystem::path root_dir  = shard_dir.parent_path();
#if defined(_WIN32)
			const DWORD root_attr  = GetFileAttributesA(root_dir.string().c_str());
			const DWORD shard_attr = GetFileAttributesA(shard_dir.string().c_str());
			if (root_attr == INVALID_FILE_ATTRIBUTES
			    || (root_attr & FILE_ATTRIBUTE_DIRECTORY) == 0
			    || (root_attr & FILE_ATTRIBUTE_REPARSE_POINT) != 0)
				return false;
			if (shard_attr == INVALID_FILE_ATTRIBUTES
			    || (shard_attr & FILE_ATTRIBUTE_DIRECTORY) == 0
			    || (shard_attr & FILE_ATTRIBUTE_REPARSE_POINT) != 0)
				return false;
			HANDLE h = CreateFileA(
				path.string().c_str(),
				GENERIC_READ,
				FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
				nullptr,
				OPEN_EXISTING,
				FILE_FLAG_OPEN_REPARSE_POINT,
				nullptr
			);
			if (h == INVALID_HANDLE_VALUE)
				return false;
			BY_HANDLE_FILE_INFORMATION fi{};
			LARGE_INTEGER              fsize{};
			if (GetFileType(h) != FILE_TYPE_DISK || !GetFileInformationByHandle(h, &fi)
			    || (fi.dwFileAttributes
			        & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT))
			           != 0
			    || !GetFileSizeEx(h, &fsize) || fsize.QuadPart < 72
			    || static_cast<std::uint64_t>(fsize.QuadPart)
			           > static_cast<std::uint64_t>(kDiskFnMaxCertBytes + 1024u * 1024u))
			{
				CloseHandle(h);
				return false;
			}
			std::vector<std::uint8_t> buf(static_cast<std::size_t>(fsize.QuadPart));
			std::size_t               got = 0;
			while (got < buf.size())
			{
				const DWORD chunk =
					static_cast<DWORD>(std::min<std::size_t>(buf.size() - got, 0x7fff0000u));
				DWORD n = 0;
				if (!ReadFile(h, buf.data() + got, chunk, &n, nullptr) || n == 0)
				{
					CloseHandle(h);
					return false;
				}
				got += static_cast<std::size_t>(n);
			}
			CloseHandle(h);
#else
			struct stat root_st{};
			struct stat dir_st{};
			if (lstat(root_dir.c_str(), &root_st) != 0 || !S_ISDIR(root_st.st_mode)
			    || root_st.st_uid != geteuid() || ((root_st.st_mode & 0002) != 0))
				return false;
			if (lstat(shard_dir.c_str(), &dir_st) != 0 || !S_ISDIR(dir_st.st_mode)
			    || dir_st.st_uid != geteuid() || ((dir_st.st_mode & 0002) != 0))
				return false;
			const int fd = open(path.c_str(), O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC);
			if (fd < 0)
				return false;
			struct stat file_st{};
			if (fstat(fd, &file_st) != 0 || !S_ISREG(file_st.st_mode)
			    || file_st.st_uid != geteuid() || ((file_st.st_mode & 0002) != 0)
			    || file_st.st_size < 72
			    || file_st.st_size
			           > static_cast<off_t>(kDiskFnMaxCertBytes + 1024u * 1024u))
			{
				close(fd);
				return false;
			}
			std::vector<std::uint8_t> buf(static_cast<std::size_t>(file_st.st_size));
			std::size_t               got = 0;
			while (got < buf.size())
			{
				const ssize_t n = read(fd, buf.data() + got, buf.size() - got);
				if (n < 0)
				{
					if (errno == EINTR)
						continue;
					close(fd);
					return false;
				}
				if (n == 0)
				{
					close(fd);
					return false;
				}
				got += static_cast<std::size_t>(n);
			}
			close(fd);
#endif

			if (std::memcmp(buf.data(), kDiskFnCacheMagic, 4u) != 0)
				return false;
			auto read_u32 = [&](std::size_t& pos, std::uint32_t& v) -> bool
			{
				if (pos + 4u > buf.size())
					return false;
				v = 0;
				for (unsigned s = 0; s < 32u; s += 8u)
					v |= static_cast<std::uint32_t>(buf[pos++]) << s;
				return true;
			};
			std::size_t   pos = 4u;
			std::uint32_t ver = 0;
			if (!read_u32(pos, ver) || ver != kDiskFnCacheVersion)
				return false;
			if (std::memcmp(buf.data() + pos, expected_key.data(), 32u) != 0)
				return false;
			pos += 32u;
			std::array<std::uint8_t, 32> stored_payload_sha{};
			std::memcpy(stored_payload_sha.data(), buf.data() + pos, 32u);
			pos += 32u;

			const std::size_t payload_offset = pos;
			const auto        actual_sha =
				Sha256(buf.data() + payload_offset, buf.size() - payload_offset);
			if (actual_sha != stored_payload_sha)
				return false;

			auto read_u64 = [&](std::size_t& p, std::uint64_t& v) -> bool
			{
				if (p + 8u > buf.size())
					return false;
				v = 0;
				for (unsigned s = 0; s < 64u; s += 8u)
					v |= static_cast<std::uint64_t>(buf[p++]) << s;
				return true;
			};
			std::uint64_t saved_fn_begin_off = 0;
			std::uint64_t saved_fn_end_off   = 0;
			std::uint32_t saved_fn_begin_line = 0;
			if (!read_u64(pos, saved_fn_begin_off) || !read_u64(pos, saved_fn_end_off)
			    || !read_u32(pos, saved_fn_begin_line))
				return false;

			std::uint32_t outcome_count = 0;
			if (!read_u32(pos, outcome_count) || outcome_count > kDiskFnMaxOutcomes)
				return false;
			if (pos + static_cast<std::size_t>(outcome_count) * 2u > buf.size())
				return false;
			std::vector<VerificationObligationOutcome> outcomes;
			outcomes.reserve(outcome_count);
			for (std::uint32_t i = 0; i < outcome_count; ++i)
			{
				const std::uint8_t kind_byte   = buf[pos++];
				const std::uint8_t proved_byte = buf[pos++];
				if (proved_byte != 1u)
					return false;
				VerificationObligationOutcome o;
				o.kind   = static_cast<VerificationObligationKind>(kind_byte);
				o.proved = true;
				outcomes.push_back(o);
			}
			std::uint32_t cert_len = 0;
			if (!read_u32(pos, cert_len) || cert_len > kDiskFnMaxCertBytes
			    || pos + cert_len != buf.size())
				return false;

			std::string err;
			auto        fn_cert_opt = DeserializeProofCertificate(buf.data() + pos, cert_len, err);
			if (!fn_cert_opt.has_value())
				return false;
			ProofCertificate& fn_cert = *fn_cert_opt;
			if (fn_cert.format_version != kProofCertificateVersion
			    || fn_cert.ir_hash != expected_key)
				return false;

			const VerificationFunction& fn = module.functions[fn_index];
			const FunctionId cur_fn_id =
				FunctionId::FromIndex(static_cast<std::uint32_t>(fn_index));
			const SourceSpan fn_span = InRange(fn.origin, module.origins.size())
			                             ? module.origins[fn.origin.value].span
			                             : SourceSpan{};
			const bool same_fn_len =
				fn_span.end.offset >= fn_span.begin.offset
				&& saved_fn_end_off >= saved_fn_begin_off
				&& (fn_span.end.offset - fn_span.begin.offset)
				       == (saved_fn_end_off - saved_fn_begin_off);
			for (ObligationCertificate& ob: fn_cert.obligations)
			{
				// Soundness invariant: NEVER load prover-trusted `DomainStep` witnesses from
				// disk cache, even when `strict_kernel == false`. Every cached obligation must
				// be independently kernel-verified via elementary witnesses.
				if (ob.witness.kind == ProofWitnessKind::DomainStep)
					return false;
				if (!ob.instruction_id || !InRange(ob.instruction_id, fn.instructions.size())
				    || !ob.block_id || !InRange(ob.block_id, fn.blocks.size()))
					return false;
				ob.function_id = cur_fn_id;
				const VerificationInstruction& inst = fn.instructions[ob.instruction_id.value];
				if (same_fn_len && ob.span.begin.offset >= saved_fn_begin_off
				    && ob.span.end.offset >= ob.span.begin.offset
				    && ob.span.end.offset <= saved_fn_end_off
				    && ob.span.begin.line >= saved_fn_begin_line
				    && ob.span.end.line >= saved_fn_begin_line)
				{
					const std::uint64_t rel_begin = ob.span.begin.offset - saved_fn_begin_off;
					const std::uint64_t rel_end   = ob.span.end.offset - saved_fn_begin_off;
					const std::uint32_t rel_bl    = ob.span.begin.line - saved_fn_begin_line;
					const std::uint32_t rel_el    = ob.span.end.line - saved_fn_begin_line;
					ob.span.begin.offset          = fn_span.begin.offset + rel_begin;
					ob.span.end.offset            = fn_span.begin.offset + rel_end;
					ob.span.begin.line            = fn_span.begin.line + rel_bl;
					ob.span.end.line              = fn_span.begin.line + rel_el;
				}
				else
				{
					OriginId oid = inst.origin;
					if (ob.kind == VerificationObligationKind::DivisorNonzero
					    && inst.operand_count >= 2 && inst.first_operand + 1 < fn.operands.size())
					{
						const ValueId dv = fn.operands[inst.first_operand + 1];
						if (dv && InRange(dv, fn.values.size()) && fn.values[dv.value].origin)
							oid = fn.values[dv.value].origin;
					}
					ob.span = InRange(oid, module.origins.size())
					            ? module.origins[oid.value].span
					            : fn_span;
				}
				if (ob.witness.kind == ProofWitnessKind::EnumMembership)
					ob.witness.enum_type = inst.type;
			}
			for (std::size_t i = 0; i < outcomes.size(); ++i)
			{
				if (i < fn_cert.obligations.size()
				    && fn_cert.obligations[i].kind == outcomes[i].kind)
					outcomes[i].span = fn_cert.obligations[i].span;
				else
					outcomes[i].span = fn_span;
			}

			out_res                              = VerificationProofResult{};
			out_res.checked                      = true;
			out_res.supported                    = true;
			out_res.complete                     = true;
			out_res.unresolved_count             = 0;
			out_res.outcomes                     = std::move(outcomes);
			out_res.certificate.obligations      = std::move(fn_cert.obligations);
			out_res.statistics.functions_cached  = 1;
			return true;
		}

		bool SaveDiskFunctionProof(
			const std::filesystem::path&                      path,
			const std::array<std::uint8_t, 32>&               key,
			std::string_view                                  module_name,
			const SourceSpan&                                 fn_span,
			const VerificationObligationOutcome*              outcomes_ptr,
			std::size_t                                       outcome_count,
			const ObligationCertificate*                      obs_ptr,
			std::size_t                                       ob_count
		)
		{
			if (outcome_count > kDiskFnMaxOutcomes)
				return false;
			ProofCertificate fn_cert;
			fn_cert.format_version = kProofCertificateVersion;
			fn_cert.ir_hash        = key;
			fn_cert.module_name    = std::string(module_name);
			fn_cert.obligations.assign(obs_ptr, obs_ptr + ob_count);

			const std::vector<std::uint8_t> cert_bytes = SerializeProofCertificate(fn_cert);
			if (cert_bytes.empty() || cert_bytes.size() > kDiskFnMaxCertBytes)
				return false;

			auto append_u32 = [](std::vector<std::uint8_t>& out, std::uint32_t v)
			{
				for (unsigned s = 0; s < 32u; s += 8u)
					out.push_back(static_cast<std::uint8_t>((v >> s) & 0xffu));
			};
			auto append_u64 = [](std::vector<std::uint8_t>& out, std::uint64_t v)
			{
				for (unsigned s = 0; s < 64u; s += 8u)
					out.push_back(static_cast<std::uint8_t>((v >> s) & 0xffu));
			};
			std::vector<std::uint8_t> payload;
			payload.reserve(28u + outcome_count * 2u + cert_bytes.size());
			append_u64(payload, fn_span.begin.offset);
			append_u64(payload, fn_span.end.offset);
			append_u32(payload, fn_span.begin.line);
			append_u32(payload, static_cast<std::uint32_t>(outcome_count));
			for (std::size_t i = 0; i < outcome_count; ++i)
			{
				payload.push_back(static_cast<std::uint8_t>(outcomes_ptr[i].kind));
				payload.push_back(outcomes_ptr[i].proved ? 1u : 0u);
			}
			append_u32(payload, static_cast<std::uint32_t>(cert_bytes.size()));
			payload.insert(payload.end(), cert_bytes.begin(), cert_bytes.end());

			const auto                payload_sha = Sha256(payload.data(), payload.size());
			std::vector<std::uint8_t> file_bytes;
			file_bytes.reserve(72u + payload.size());
			file_bytes.insert(file_bytes.end(), kDiskFnCacheMagic, kDiskFnCacheMagic + 4u);
			append_u32(file_bytes, kDiskFnCacheVersion);
			file_bytes.insert(file_bytes.end(), key.begin(), key.end());
			file_bytes.insert(file_bytes.end(), payload_sha.begin(), payload_sha.end());
			file_bytes.insert(file_bytes.end(), payload.begin(), payload.end());

			std::error_code ec;
			std::filesystem::create_directories(path.parent_path(), ec);
			if (ec)
				return false;

#if defined(_WIN32)
			const DWORD     pid = GetCurrentProcessId();
			std::mt19937_64 rng(
				static_cast<std::uint64_t>(
					std::chrono::steady_clock::now().time_since_epoch().count()
				)
				^ (static_cast<std::uint64_t>(pid) << 32u)
			);
			HANDLE      h = INVALID_HANDLE_VALUE;
			std::string tmp_path;
			for (int attempt = 0; attempt < 256; ++attempt)
			{
				tmp_path = (path.parent_path()
				            / (".rhfn-tmp-" + std::to_string(pid) + "-" + std::to_string(rng())))
				               .string();
				h = CreateFileA(
					tmp_path.c_str(),
					GENERIC_WRITE,
					0,
					nullptr,
					CREATE_NEW,
					FILE_ATTRIBUTE_NORMAL,
					nullptr
				);
				if (h != INVALID_HANDLE_VALUE || GetLastError() != ERROR_FILE_EXISTS)
					break;
			}
			if (h == INVALID_HANDLE_VALUE)
				return false;
			std::size_t written = 0;
			while (written < file_bytes.size())
			{
				const DWORD chunk = static_cast<DWORD>(
					std::min<std::size_t>(file_bytes.size() - written, 0x7fff0000u)
				);
				DWORD n = 0;
				if (!WriteFile(h, file_bytes.data() + written, chunk, &n, nullptr) || n == 0)
				{
					CloseHandle(h);
					DeleteFileA(tmp_path.c_str());
					return false;
				}
				written += static_cast<std::size_t>(n);
			}
			if (!CloseHandle(h))
			{
				DeleteFileA(tmp_path.c_str());
				return false;
			}
			bool moved = false;
			for (int retry = 0; retry < 20; ++retry)
			{
				if (MoveFileExA(tmp_path.c_str(), path.string().c_str(), MOVEFILE_REPLACE_EXISTING))
				{
					moved = true;
					break;
				}
				const DWORD err = GetLastError();
				if (err != ERROR_SHARING_VIOLATION && err != ERROR_ACCESS_DENIED)
					break;
				Sleep(50u);
			}
			if (!moved)
			{
				DeleteFileA(tmp_path.c_str());
				return false;
			}
			return true;
#else
			const std::string tmpl = (path.parent_path() / ".rhfn-tmp-XXXXXX").string();
			std::vector<char> pattern(tmpl.begin(), tmpl.end());
			pattern.push_back('\0');
			const int fd = mkstemp(pattern.data());
			if (fd < 0)
				return false;
			const std::string tmp_path(pattern.data());
			std::size_t       written = 0;
			while (written < file_bytes.size())
			{
				const ssize_t n =
					write(fd, file_bytes.data() + written, file_bytes.size() - written);
				if (n < 0)
				{
					if (errno == EINTR)
						continue;
					close(fd);
					std::remove(tmp_path.c_str());
					return false;
				}
				written += static_cast<std::size_t>(n);
			}
			if (close(fd) != 0)
			{
				std::remove(tmp_path.c_str());
				return false;
			}
			if (std::rename(tmp_path.c_str(), path.c_str()) != 0)
			{
				std::remove(tmp_path.c_str());
				return false;
			}
			return true;
#endif
		}

		void TallyObligationKind(FunctionProofExplain& fn_rep, VerificationObligationKind kind)
		{
			switch (kind)
			{
				case VerificationObligationKind::IndexInBounds:
				case VerificationObligationKind::SubSliceInBounds:
				case VerificationObligationKind::RawPointerSafety:
					++fn_rep.kind_bounds;
					break;
				case VerificationObligationKind::ArithmeticFits:
				case VerificationObligationKind::SignedDivisionFits:
				case VerificationObligationKind::ConversionPreservesValue:
				case VerificationObligationKind::AutomaticExtentFits:
				case VerificationObligationKind::AutomaticAllocationFits:
					++fn_rep.kind_overflow;
					break;
				case VerificationObligationKind::ShiftCountInRange:
					++fn_rep.kind_shift;
					break;
				case VerificationObligationKind::DivisorNonzero:
					++fn_rep.kind_div_zero;
					break;
				case VerificationObligationKind::FloatToIntFits:
					++fn_rep.kind_float_to_int;
					break;
				case VerificationObligationKind::ConversionProducesValidEnum:
					++fn_rep.kind_enum;
					break;
				case VerificationObligationKind::RequiresClause:
					++fn_rep.kind_requires;
					break;
				case VerificationObligationKind::EnsuresClause:
					++fn_rep.kind_ensures;
					break;
				case VerificationObligationKind::Assert:
					++fn_rep.kind_assert;
					break;
				case VerificationObligationKind::LoopInvariant:
				case VerificationObligationKind::StructInvariant:
				case VerificationObligationKind::RefinementHolds:
					++fn_rep.kind_invariant;
					break;
				case VerificationObligationKind::TerminationDecreases:
					++fn_rep.kind_decreases;
					break;
				case VerificationObligationKind::PossibleCondition:
				case VerificationObligationKind::NonredundantRequires:
					++fn_rep.kind_other;
					break;
			}
		}

		void TallyWitnessKind(FunctionProofExplain& fn_rep, ProofWitnessKind kind)
		{
			switch (kind)
			{
				case ProofWitnessKind::IntervalArithmetic: ++fn_rep.witness_interval; break;
				case ProofWitnessKind::FarkasTree: ++fn_rep.witness_farkas; break;
				case ProofWitnessKind::RupProof: ++fn_rep.witness_rup; break;
				case ProofWitnessKind::FloatInterval: ++fn_rep.witness_float; break;
				case ProofWitnessKind::EnumMembership: ++fn_rep.witness_enum; break;
				case ProofWitnessKind::ConstantEval: ++fn_rep.witness_const; break;
				case ProofWitnessKind::DomainStep: ++fn_rep.witness_domain_step; break;
			}
		}

		bool VerificationTypeHasSecret(
			const VerificationModule& module,
			VerificationTypeId        tid
		)
		{
			for (unsigned depth = 0; depth < 16u && tid && tid.value < module.types.size(); ++depth)
			{
				const VerificationType& t = module.types[tid.value];
				if (t.is_secret)
					return true;
				tid = t.element;
			}
			return false;
		}

		bool VerificationFunctionUsesSecret(
			const VerificationModule&   module,
			const VerificationFunction& fn
		)
		{
			if (VerificationTypeHasSecret(module, fn.return_type))
				return true;
			for (const VerificationSymbol& sym: fn.symbols)
				if (VerificationTypeHasSecret(module, sym.type))
					return true;
			for (const VerificationPlace& place: fn.places)
				if (VerificationTypeHasSecret(module, place.type))
					return true;
			for (const VerificationValue& val: fn.values)
				if (VerificationTypeHasSecret(module, val.type))
					return true;
			return false;
		}

		const char* CacheHitKindName(FunctionCacheHitKind kind)
		{
			switch (kind)
			{
				case FunctionCacheHitKind::Miss: return "miss";
				case FunctionCacheHitKind::Memory: return "hit(mem)";
				case FunctionCacheHitKind::Disk: return "hit(disk)";
			}
			return "miss";
		}

		void FinalizeAndVerifyKernelCertificate(
			const VerificationModule& module,
			const ProofOptions&       options,
			VerificationProofResult&  result
		)
		{
			result.certificate.format_version = kProofCertificateVersion;
			result.certificate.ir_hash        = ComputeVerificationIRHash(module);
			result.certificate.module_name    = std::string(module.String(module.name));
			if (!result.complete)
				return;
			KernelVerifyOptions kopts;
			kopts.strict_kernel     = options.strict_kernel;
			kopts.check_ir_coverage = true;
			result.kernel_result = VerifyProofCertificate(module, result.certificate, kopts);
			if (!result.kernel_result.ok)
			{
				result.diagnostics.insert(
					result.diagnostics.end(),
					result.kernel_result.diagnostics.begin(),
					result.kernel_result.diagnostics.end()
				);
				result.unresolved_count += result.kernel_result.diagnostics.size();
				result.complete = false;
			}
		}
	}  // namespace

	VerificationProofResult ProveVerificationIR(
		const VerificationModule& module,
		const ProofOptions&       options
	)
	{
		const std::vector<VerificationIRIssue> issues = VerifyVerificationIR(module);
		if (!issues.empty())
		{
			VerificationProofResult result;
			for (const VerificationIRIssue& issue: issues)
				result.diagnostics.push_back(
					Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Prover,
						issue.span,
						"internal verification IR invariant failed",
						issue.message,
					}
				);
			result.checked   = true;
			result.supported = false;
			result.complete  = false;
			return result;
		}

		ProofCache  local_cache;
		ProofCache* active_cache = options.shared_cache ? options.shared_cache : &local_cache;
		const bool  persist_disk = !options.shared_cache && !options.cache_path.empty();
		if (persist_disk)
			local_cache.LoadFromFile(options.cache_path);

		std::vector<std::size_t> work;
		work.reserve(module.functions.size());
		for (std::size_t idx = 0; idx < module.functions.size(); ++idx)
			if (!module.functions[idx].is_imported && module.functions[idx].entry)
				work.push_back(idx);

		// Per-slot isolated proving path (used uniformly for both sequential and parallel
		// execution so every function sees an identical clean `IRProver` state and emits
		// bit-identical `.rhcert` bytes regardless of thread count or scheduling order).
		std::vector<VerificationProofResult>          slot_results(work.size());
		std::vector<std::uint64_t>                    fingerprints(work.size(), 0);
		std::vector<std::uint32_t>                    origin_offsets(work.size(), 0);
		std::vector<std::array<std::uint8_t, 32>>     disk_keys(work.size());
		std::vector<bool>                             disk_hit(work.size(), false);
		std::vector<bool>                             mem_hit(work.size(), false);
		std::vector<std::size_t>                      uncached_slots;
		uncached_slots.reserve(work.size());

		const bool use_mem_cache  = options.function_cache != nullptr;
		const bool use_disk_cache = !options.function_cache_dir.empty();
		bool       any_disk_hit   = false;
		if (use_mem_cache || use_disk_cache)
		{
			const auto        backend_probe = CreateSmtBackend(options.smt);
			const std::string solver_ver    = backend_probe ? backend_probe->Version() : "none";
			const std::uint64_t global_hash = use_mem_cache
			                                    ? HashGlobalContext(
													  module,
													  solver_ver,
													  options.smt.rlimit,
													  options.strict_kernel
												  )
			                                    : 0u;
			const std::array<std::uint8_t, 32> disk_global_digest =
				use_disk_cache ? ComputeGlobalContextSha256(module, options, solver_ver)
				               : std::array<std::uint8_t, 32>{};
			for (std::size_t slot = 0; slot < work.size(); ++slot)
			{
				if (options.cancel_flag
				    && options.cancel_flag->load(std::memory_order_relaxed))
				{
					VerificationProofResult cancelled_res;
					cancelled_res.checked   = true;
					cancelled_res.cancelled = true;
					return cancelled_res;
				}
				const VerificationFunction& fn = module.functions[work[slot]];
				if (use_mem_cache)
				{
					FnvHasher span_hasher;
					if (InRange(fn.origin, module.origins.size()))
					{
						const SourceSpan& sp = module.origins[fn.origin.value].span;
						span_hasher.U64(sp.begin.offset);
						span_hasher.U64(sp.end.offset);
					}
					for (const VerificationInstruction& ins: fn.instructions)
						if (InRange(ins.origin, module.origins.size()))
						{
							const SourceSpan& sp = module.origins[ins.origin.value].span;
							span_hasher.U64(sp.begin.offset);
							span_hasher.U64(sp.end.offset);
						}
					const std::uint32_t origin_off = static_cast<std::uint32_t>(
						span_hasher.state ^ (span_hasher.state >> 32u)
					);
					const std::uint64_t fp =
						ComputeFunctionProofFingerprint(module, work[slot], global_hash);
					fingerprints[slot]   = fp;
					origin_offsets[slot] = origin_off;
					const std::string fn_name(module.String(fn.name));
					if (auto cached = options.function_cache->Lookup(fn_name, fp, origin_off))
					{
						VerificationProofResult& res = slot_results[slot];
						res.checked                  = true;
						res.supported                = true;
						res.unresolved_count         = cached->unresolved_count;
						res.diagnostics              = std::move(cached->diagnostics);
						res.outcomes                 = std::move(cached->outcomes);
						res.certificate.obligations  = std::move(cached->certificates);
						const FunctionId cur_fn_id =
							FunctionId::FromIndex(static_cast<std::uint32_t>(work[slot]));
						for (ObligationCertificate& ob: res.certificate.obligations)
						{
							ob.function_id = cur_fn_id;
							if (ob.instruction_id
							    && InRange(ob.instruction_id, fn.instructions.size()))
							{
								const VerificationInstruction& inst =
									fn.instructions[ob.instruction_id.value];
								if (InRange(inst.origin, module.origins.size()))
									ob.span = module.origins[inst.origin.value].span;
								if (ob.witness.kind == ProofWitnessKind::EnumMembership)
									ob.witness.enum_type = inst.type;
							}
						}
						res.complete                    = res.unresolved_count == 0;
						res.statistics.functions_cached = 1;
						mem_hit[slot]                   = true;
					}
				}
				if (!mem_hit[slot] && use_disk_cache)
				{
					disk_keys[slot] =
						ComputeDiskFunctionCacheKey(module, work[slot], disk_global_digest);
					const auto path =
						DiskFunctionCachePath(options.function_cache_dir, disk_keys[slot]);
					if (LoadDiskFunctionProof(
							path, disk_keys[slot], module, work[slot], slot_results[slot]
						))
					{
						disk_hit[slot] = true;
						any_disk_hit   = true;
					}
				}
				if (!mem_hit[slot] && !disk_hit[slot])
					uncached_slots.push_back(slot);
			}
		}
		else
		{
			for (std::size_t slot = 0; slot < work.size(); ++slot)
				uncached_slots.push_back(slot);
		}

		std::size_t worker_count = 1;
#if !defined(__EMSCRIPTEN__) || defined(__EMSCRIPTEN_PTHREADS__)
		if (uncached_slots.size() >= 4 && options.max_threads != 1)
		{
			if (options.max_threads > 1)
				worker_count = std::min<std::size_t>(options.max_threads, uncached_slots.size());
			else
			{
				const unsigned    hw  = std::thread::hardware_concurrency();
				const std::size_t cap = hw > 1 ? std::min<std::size_t>(hw, 16u) : 1u;
				worker_count          = std::min<std::size_t>(cap, uncached_slots.size());
			}
		}
#endif

		// Schedule largest functions first (LPT) so heavy loop-rich functions start at t=0
		// instead of creating a long single-thread tail at the end of parallel verification.
		if (worker_count > 1 && uncached_slots.size() > 1)
		{
			std::sort(
				uncached_slots.begin(),
				uncached_slots.end(),
				[&](std::size_t a, std::size_t b)
				{
					return module.functions[work[a]].instructions.size()
					     > module.functions[work[b]].instructions.size();
				}
			);
		}

		std::optional<IRProver> base_prover;
		if (!uncached_slots.empty())
		{
			base_prover.emplace(module, options, active_cache);
			base_prover->PrepareCalledSummaries();
			if (base_prover->WasCancelled()
			    || (options.cancel_flag
			        && options.cancel_flag->load(std::memory_order_relaxed)))
			{
				VerificationProofResult cancelled_res;
				cancelled_res.checked   = true;
				cancelled_res.cancelled = true;
				return cancelled_res;
			}
		}

		std::atomic<std::size_t> next_task{0};
		std::atomic<bool>        any_cancelled{false};
		auto                     worker_loop = [&]()
		{
			const IRProver& tpl = *base_prover;
			for (;;)
			{
				if (options.cancel_flag
				    && options.cancel_flag->load(std::memory_order_relaxed))
				{
					any_cancelled.store(true, std::memory_order_relaxed);
					break;
				}
				const std::size_t task = next_task.fetch_add(1, std::memory_order_relaxed);
				if (task >= uncached_slots.size())
					break;
				const std::size_t slot = uncached_slots[task];
				// Clone the deterministic read-only template per function so every slot
				// starts from identical `TermId`s and cached summaries and emits
				// bit-identical `.rhcert` bytes regardless of thread count or scheduling.
				IRProver prover(tpl, active_cache);
				slot_results[slot] = prover.RunOne(work[slot]);
				if (slot_results[slot].cancelled)
				{
					any_cancelled.store(true, std::memory_order_relaxed);
					break;
				}
				if (options.function_cache)
				{
					const VerificationFunction& fn = module.functions[work[slot]];
					CachedFunctionProof         entry;
					entry.fingerprint      = fingerprints[slot];
					entry.origin_offset    = origin_offsets[slot];
					entry.unresolved_count = slot_results[slot].unresolved_count;
					entry.diagnostics      = slot_results[slot].diagnostics;
					entry.outcomes         = slot_results[slot].outcomes;
					entry.certificates     = slot_results[slot].certificate.obligations;
					options.function_cache->Store(
						std::string(module.String(fn.name)),
						std::move(entry)
					);
				}
			}
		};

		std::size_t spawned_workers = 0;
		if (!uncached_slots.empty())
		{
			std::vector<SizedThread> workers;
			workers.reserve(worker_count - 1);
			for (std::size_t t = 1; t < worker_count; ++t)
			{
				try
				{
					workers.emplace_back(worker_loop);
				}
				catch (const std::system_error&)
				{
					break;
				}
				catch (const std::bad_alloc&)
				{
					break;
				}
			}
			spawned_workers = workers.size();
			worker_loop();
			for (SizedThread& t: workers)
				t.join();
		}

		// Merge strictly in ascending function-ID order so diagnostics, outcomes,
		// and completeness are 100% deterministic regardless of scheduling order.
		VerificationProofResult merged;
		merged.checked                        = true;
		merged.supported                      = true;
		merged.cancelled                      = any_cancelled.load(std::memory_order_relaxed);
		merged.statistics.worker_threads_used = spawned_workers + 1;
		if (base_prover.has_value())
		{
			const auto& bs = base_prover->Statistics();
			merged.statistics.function_summaries_computed += bs.function_summaries_computed;
			merged.statistics.guarded_summaries_computed += bs.guarded_summaries_computed;
			merged.statistics.guarded_summary_cases += bs.guarded_summary_cases;
			merged.statistics.guarded_summary_budget_fallbacks +=
				bs.guarded_summary_budget_fallbacks;
			merged.statistics.block_transfers += bs.block_transfers;
			merged.statistics.call_transfers += bs.call_transfers;
			merged.statistics.fixed_point_budget_exhaustions += bs.fixed_point_budget_exhaustions;
			merged.statistics.narrowing_rounds += bs.narrowing_rounds;
			merged.statistics.region_range_updates += bs.region_range_updates;
		}
		struct DiskSaveSlice
		{
			std::size_t slot      = 0;
			std::size_t out_begin = 0;
			std::size_t out_count = 0;
			std::size_t ob_begin  = 0;
			std::size_t ob_count  = 0;
		};
		std::vector<DiskSaveSlice> disk_save_slices;
		for (std::size_t si = 0; si < slot_results.size(); ++si)
		{
			VerificationProofResult& slot = slot_results[si];
			const std::size_t        out_begin = merged.outcomes.size();
			const std::size_t        out_count = slot.outcomes.size();
			const std::size_t        ob_begin  = merged.certificate.obligations.size();
			const std::size_t        ob_count  = slot.certificate.obligations.size();
			bool slot_has_domain_step = false;
			for (const ObligationCertificate& ob: slot.certificate.obligations)
				if (ob.witness.kind == ProofWitnessKind::DomainStep)
				{
					slot_has_domain_step = true;
					break;
				}
			if (use_disk_cache && !disk_hit[si] && !mem_hit[si] && slot.supported
			    && !slot.cancelled && slot.unresolved_count == 0 && slot.diagnostics.empty()
			    && !slot_has_domain_step)
				disk_save_slices.push_back(DiskSaveSlice{si, out_begin, out_count, ob_begin, ob_count});
			merged.diagnostics.insert(
				merged.diagnostics.end(),
				std::make_move_iterator(slot.diagnostics.begin()),
				std::make_move_iterator(slot.diagnostics.end())
			);
			merged.outcomes.insert(
				merged.outcomes.end(),
				std::make_move_iterator(slot.outcomes.begin()),
				std::make_move_iterator(slot.outcomes.end())
			);
			merged.certificate.obligations.insert(
				merged.certificate.obligations.end(),
				std::make_move_iterator(slot.certificate.obligations.begin()),
				std::make_move_iterator(slot.certificate.obligations.end())
			);
			if (options.collect_explain)
			{
				const VerificationFunction& fn_info = module.functions[work[si]];
				FunctionProofExplain        fn_rep;
				fn_rep.name                  = std::string(module.String(fn_info.name));
				fn_rep.is_global_initializer = fn_info.is_global_initializer;
				fn_rep.uses_secret_types     = VerificationFunctionUsesSecret(module, fn_info);
				fn_rep.cache_hit =
					disk_hit[si]
						? FunctionCacheHitKind::Disk
						: (mem_hit[si] ? FunctionCacheHitKind::Memory : FunctionCacheHitKind::Miss);
				fn_rep.candidate_obligations  = ob_count;
				fn_rep.unresolved_obligations = slot.unresolved_count;
				fn_rep.smt_queries            = slot.statistics.smt_queries;
				fn_rep.smt_proved             = slot.statistics.smt_proved;
				fn_rep.smt_cache_hits         = slot.statistics.smt_cache_hits;
				for (std::size_t oi = 0; oi < ob_count; ++oi)
				{
					const ObligationCertificate& ob =
						merged.certificate.obligations[ob_begin + oi];
					TallyObligationKind(fn_rep, ob.kind);
					TallyWitnessKind(fn_rep, ob.witness.kind);
				}
				for (std::size_t ui = 0; ui < out_count; ++ui)
				{
					const VerificationObligationOutcome& outc = merged.outcomes[out_begin + ui];
					if (!outc.proved)
						TallyObligationKind(fn_rep, outc.kind);
				}
				merged.function_reports.push_back(std::move(fn_rep));
			}
			merged.unresolved_count += slot.unresolved_count;
			merged.supported = merged.supported && slot.supported;
			merged.cancelled = merged.cancelled || slot.cancelled;
			merged.statistics.functions_analyzed += slot.statistics.functions_analyzed;
			merged.statistics.functions_cached += slot.statistics.functions_cached;
			merged.statistics.functions_reproved += slot.statistics.functions_reproved;
			merged.statistics.function_summaries_computed +=
				slot.statistics.function_summaries_computed;
			merged.statistics.guarded_summaries_computed +=
				slot.statistics.guarded_summaries_computed;
			merged.statistics.guarded_summary_cases += slot.statistics.guarded_summary_cases;
			merged.statistics.guarded_summary_budget_fallbacks +=
				slot.statistics.guarded_summary_budget_fallbacks;
			merged.statistics.block_transfers += slot.statistics.block_transfers;
			merged.statistics.call_transfers += slot.statistics.call_transfers;
			merged.statistics.call_contracts_checked += slot.statistics.call_contracts_checked;
			merged.statistics.fixed_point_budget_exhaustions +=
				slot.statistics.fixed_point_budget_exhaustions;
			merged.statistics.narrowing_rounds += slot.statistics.narrowing_rounds;
			merged.statistics.region_range_updates += slot.statistics.region_range_updates;
			merged.statistics.smt_queries += slot.statistics.smt_queries;
			merged.statistics.smt_proved += slot.statistics.smt_proved;
			merged.statistics.smt_counterexamples += slot.statistics.smt_counterexamples;
			merged.statistics.smt_cache_hits += slot.statistics.smt_cache_hits;
			merged.statistics.smt_unknowns += slot.statistics.smt_unknowns;
			merged.statistics.terms_interned =
				std::max(merged.statistics.terms_interned, slot.statistics.terms_interned);
			merged.statistics.peak_fact_chunks =
				std::max(merged.statistics.peak_fact_chunks, slot.statistics.peak_fact_chunks);
			merged.statistics.fact_arena_pages =
				std::max(merged.statistics.fact_arena_pages, slot.statistics.fact_arena_pages);
		}
		if (persist_disk && local_cache.Dirty()
		    && !local_cache.SaveToFile(options.cache_path))
		{
			merged.diagnostics.push_back(Diagnostic{
				DiagnosticSeverity::Warning,
				DiagnosticPhase::Prover,
				SourceSpan{},
				"failed to write proof cache `" + options.cache_path + "`",
				"verification succeeded, but the proof cache could not be persisted",
			});
		}
		merged.complete = !merged.cancelled && merged.supported && merged.unresolved_count == 0;
		const bool pre_kernel_complete = merged.complete;
		FinalizeAndVerifyKernelCertificate(module, options, merged);
		// Fail-closed recovery: if any disk-cached function proof failed live ProofKernel
		// verification (e.g. tampered or stale `.rhfn` entry), discard all disk-cached entries
		// used in this module and re-prove cleanly from scratch!
		if (any_disk_hit && pre_kernel_complete && !merged.kernel_result.ok)
		{
			for (std::size_t si = 0; si < disk_hit.size(); ++si)
				if (disk_hit[si])
				{
					const auto path =
						DiskFunctionCachePath(options.function_cache_dir, disk_keys[si]);
					std::error_code ec;
					std::filesystem::remove(path, ec);
				}
			ProofOptions fresh_opts = options;
			fresh_opts.function_cache_dir.clear();
			return ProveVerificationIR(module, fresh_opts);
		}
		if (options.collect_explain)
		{
			// Reconcile per-function proved vs rejected counts strictly against final
			// ProofKernel outcomes so individually verified elementary obligations are
			// preserved while rejected or unverified candidates are never reported as proved.
			const KernelVerifyResult& kr        = merged.kernel_result;
			const bool                kernel_ok = merged.complete && kr.ok;
			const bool                exact_strict_domain_rejections =
				pre_kernel_complete && options.strict_kernel
				&& kr.rejected_obligations == kr.domain_step_present
				&& kr.elementary_verified + kr.domain_step_present == kr.total_obligations;
			const bool                all_cert_obligations_verified =
				pre_kernel_complete && !options.strict_kernel && kr.rejected_obligations == 0
				&& kr.elementary_verified + kr.domain_step_accepted == kr.total_obligations;
			for (FunctionProofExplain& fn_rep: merged.function_reports)
			{
				if (kernel_ok || all_cert_obligations_verified)
				{
					fn_rep.proved_obligations   = fn_rep.candidate_obligations;
					fn_rep.rejected_obligations = 0;
				}
				else if (exact_strict_domain_rejections)
				{
					fn_rep.rejected_obligations = fn_rep.witness_domain_step;
					fn_rep.proved_obligations =
						fn_rep.candidate_obligations > fn_rep.witness_domain_step
							? (fn_rep.candidate_obligations - fn_rep.witness_domain_step)
							: 0u;
				}
				else
				{
					fn_rep.proved_obligations   = 0;
					fn_rep.rejected_obligations = 0;
				}
			}
		}
		// Persist newly proved function certificates ONLY AFTER live ProofKernel verification
		// has succeeded on the complete module.
		if (use_disk_cache && merged.complete && merged.kernel_result.ok
		    && !disk_save_slices.empty())
		{
			bool any_write_failed = false;
			for (const DiskSaveSlice& s: disk_save_slices)
			{
				const auto path =
					DiskFunctionCachePath(options.function_cache_dir, disk_keys[s.slot]);
				const VerificationObligationOutcome* out_ptr =
					s.out_count > 0 ? (merged.outcomes.data() + s.out_begin) : nullptr;
				const ObligationCertificate* ob_ptr =
					s.ob_count > 0 ? (merged.certificate.obligations.data() + s.ob_begin) : nullptr;
				const VerificationFunction& fn_save = module.functions[work[s.slot]];
				const SourceSpan            fn_save_span =
					InRange(fn_save.origin, module.origins.size())
						? module.origins[fn_save.origin.value].span
						: SourceSpan{};
				if (!SaveDiskFunctionProof(
						path,
						disk_keys[s.slot],
						module.String(module.name),
						fn_save_span,
						out_ptr,
						s.out_count,
						ob_ptr,
						s.ob_count
					))
					any_write_failed = true;
			}
			if (any_write_failed)
			{
				merged.diagnostics.push_back(Diagnostic{
					DiagnosticSeverity::Warning,
					DiagnosticPhase::Prover,
					SourceSpan{},
					"failed to write function proof cache directory `"
						+ options.function_cache_dir + "`",
					"verification succeeded, but one or more function proofs could not be persisted",
				});
			}
		}
		return merged;
	}

	VerificationProofResult ProveVerificationIR(
		const VerificationModule& module,
		unsigned                  max_threads
	)
	{
		ProofOptions options;
		options.max_threads = max_threads;
		return ProveVerificationIR(module, options);
	}

	namespace
	{
		struct ProofReportTotals
		{
			std::size_t total_proved     = 0;
			std::size_t total_candidates = 0;
			std::size_t total_rejected   = 0;
			std::size_t total_unresolved = 0;
			std::size_t total_cached     = 0;
			std::size_t tot_interval     = 0;
			std::size_t tot_farkas       = 0;
			std::size_t tot_rup          = 0;
			std::size_t tot_float        = 0;
			std::size_t tot_enum         = 0;
			std::size_t tot_const        = 0;
			std::size_t tot_domain       = 0;
			std::size_t tot_smt_queries  = 0;
			std::size_t tot_smt_proved   = 0;
			std::size_t tot_smt_hits     = 0;
		};

		ProofReportTotals SummarizeProofReport(const ProofExplainReport& report)
		{
			ProofReportTotals t;
			for (const FunctionProofExplain& f: report.functions)
			{
				t.total_proved += f.proved_obligations;
				t.total_candidates += f.candidate_obligations;
				t.total_rejected += f.rejected_obligations;
				t.total_unresolved += f.unresolved_obligations;
				if (f.cache_hit != FunctionCacheHitKind::Miss)
					++t.total_cached;
				t.tot_interval += f.witness_interval;
				t.tot_farkas += f.witness_farkas;
				t.tot_rup += f.witness_rup;
				t.tot_float += f.witness_float;
				t.tot_enum += f.witness_enum;
				t.tot_const += f.witness_const;
				t.tot_domain += f.witness_domain_step;
				t.tot_smt_queries += f.smt_queries;
				t.tot_smt_proved += f.smt_proved;
				t.tot_smt_hits += f.smt_cache_hits;
			}
			return t;
		}
	}  // namespace

	std::string FormatProofExplainText(const ProofExplainReport& report)
	{
		const ProofReportTotals t                   = SummarizeProofReport(report);
		const std::size_t       elementary_verified = report.kernel_elementary_verified;
		const std::size_t       module_proved =
			report.kernel_elementary_verified + report.kernel_domain_step_accepted;
		const std::size_t       rejected_total =
			std::max(report.rejected_obligations, t.total_rejected);
		const std::size_t       unverified_candidates =
			t.total_candidates > (module_proved + rejected_total)
				? (t.total_candidates - (module_proved + rejected_total))
				: 0u;
		const bool              codegen_emitted_ok =
			report.codegen_attempted && report.codegen_succeeded;

		std::ostringstream out;
		out.imbue(std::locale::classic());
		out << "[rhenium:explain-proof] module="
		    << (report.module_name.empty() ? "<unnamed>" : report.module_name)
		    << " status=" << (report.proved ? "PROVED" : "FAILED") << " minimal_tcb=";
		if (report.minimal_tcb_requested)
		{
			if (report.minimal_tcb_passed)
				out << "PASS (0 prover-trusted steps)";
			else
				out << "FAIL (" << report.prover_trusted_steps << " prover-trusted steps, "
				    << rejected_total << " rejected)";
		}
		else if (report.proved && report.prover_trusted_steps == 0)
		{
			out << "ready (0 prover-trusted steps)";
		}
		else
		{
			out << "not-enforced (" << report.prover_trusted_steps << " prover-trusted steps)";
		}
		if (codegen_emitted_ok)
		{
			out << " runtime_bounds_checks=0";
			if (report.checked_exports)
				out << " (checked_exports=enabled)";
		}
		else if (report.codegen_attempted && !report.codegen_succeeded)
		{
			out << " codegen=failed";
		}
		else if (report.codegen_eligible)
		{
			out << " codegen=not-run";
		}
		else
		{
			out << " codegen=refused";
		}
		out << '\n';

		for (const FunctionProofExplain& f: report.functions)
		{
			out << "  fn " << (f.name.empty() ? "<unnamed>" : f.name);
			if (f.is_global_initializer)
				out << " [global_init]";
			out << "  obligations=" << f.proved_obligations << " proved";
			if (f.candidate_obligations > f.proved_obligations)
				out << " (" << f.candidate_obligations << " candidate)";
			if (f.rejected_obligations > 0)
				out << " (" << f.rejected_obligations << " rejected)";
			if (f.unresolved_obligations > 0)
				out << " (" << f.unresolved_obligations << " unresolved)";
			out << "  cache=" << CacheHitKindName(f.cache_hit);
			if (f.uses_secret_types)
				out << "  secret_flow=typechecked";
			out << '\n';

			out << "    kinds:     ";
			bool any_kind = false;
			auto emit_kv  = [&](const char* label, std::size_t val)
			{
				if (val == 0)
					return;
				if (any_kind)
					out << ' ';
				out << label << '=' << val;
				any_kind = true;
			};
			emit_kv("bounds", f.kind_bounds);
			emit_kv("overflow", f.kind_overflow);
			emit_kv("shift", f.kind_shift);
			emit_kv("div_zero", f.kind_div_zero);
			emit_kv("float_to_int", f.kind_float_to_int);
			emit_kv("enum", f.kind_enum);
			emit_kv("requires", f.kind_requires);
			emit_kv("ensures", f.kind_ensures);
			emit_kv("assert", f.kind_assert);
			emit_kv("invariant", f.kind_invariant);
			emit_kv("decreases", f.kind_decreases);
			emit_kv("other", f.kind_other);
			if (!any_kind)
				out << "none";
			out << '\n';

			out << "    witnesses: interval=" << f.witness_interval
			    << " farkas=" << f.witness_farkas;
			if (f.witness_rup > 0)
				out << " rup=" << f.witness_rup;
			if (f.witness_float > 0)
				out << " float=" << f.witness_float;
			if (f.witness_enum > 0)
				out << " enum=" << f.witness_enum;
			out << " const=" << f.witness_const
			    << " domain_step=" << f.witness_domain_step
			    << " smt=" << f.smt_proved << '/' << f.smt_queries;
			if (f.smt_cache_hits > 0)
				out << " (vc_cache_hits=" << f.smt_cache_hits << ')';
			out << '\n';
		}

		out << "[rhenium:explain-proof] total: " << report.functions.size() << " functions ("
		    << t.total_cached << " cached), " << module_proved << " proved obligations";
		if (unverified_candidates > 0)
			out << " (" << unverified_candidates << " unverified candidates)";
		if (rejected_total > 0)
			out << " (" << rejected_total << " rejected)";
		if (t.total_unresolved > 0)
			out << " (" << t.total_unresolved << " unresolved)";
		out << ", elementary_verified=" << elementary_verified
		    << " [interval=" << t.tot_interval
		    << ", farkas=" << t.tot_farkas
		    << ", rup=" << t.tot_rup
		    << ", float=" << t.tot_float
		    << ", enum=" << t.tot_enum
		    << ", const=" << t.tot_const
		    << "], domain_step=" << t.tot_domain
		    << ", smt=" << t.tot_smt_proved << '/' << t.tot_smt_queries;
		if (t.tot_smt_hits > 0)
			out << " (vc_cache_hits=" << t.tot_smt_hits << ')';
		if (codegen_emitted_ok)
		{
			out << "; 0 compiler-inserted runtime bounds checks";
			if (report.checked_exports)
				out << " in proved kernel bodies (--checked-exports C-boundary wrappers enabled)";
		}
		else if (report.codegen_attempted && !report.codegen_succeeded)
		{
			out << "; codegen failed";
		}
		else if (report.codegen_eligible)
		{
			out << "; 0 compiler-inserted runtime bounds checks required by proof (check-only; "
			       "codegen not run)";
		}
		else
		{
			out << "; codegen refused";
		}
		out << '\n';
		return out.str();
	}

	std::string FormatProofExplainJson(const ProofExplainReport& report)
	{
		const ProofReportTotals t                   = SummarizeProofReport(report);
		const std::size_t       elementary_verified = report.kernel_elementary_verified;
		const std::size_t       module_proved =
			report.kernel_elementary_verified + report.kernel_domain_step_accepted;
		const std::size_t       rejected_total =
			std::max(report.rejected_obligations, t.total_rejected);
		const bool              codegen_emitted_ok =
			report.codegen_attempted && report.codegen_succeeded;

		std::ostringstream out;
		out.imbue(std::locale::classic());
		out << "{\"kind\":\"explain-proof\",\"module\":";
		AppendJsonString(out, report.module_name.empty() ? "<unnamed>" : report.module_name);
		out << ",\"status\":\"" << (report.proved ? "proved" : "failed")
		    << "\",\"codegen_eligible\":" << (report.codegen_eligible ? "true" : "false")
		    << ",\"codegen_succeeded\":";
		if (!report.codegen_attempted)
			out << "null";
		else
			out << (report.codegen_succeeded ? "true" : "false");
		out << ",\"checked_exports\":" << (report.checked_exports ? "true" : "false")
		    << ",\"kernel_verified\":" << (report.kernel_verified ? "true" : "false")
		    << ",\"minimal_tcb_requested\":" << (report.minimal_tcb_requested ? "true" : "false")
		    << ",\"minimal_tcb_passed\":" << (report.minimal_tcb_passed ? "true" : "false")
		    << ",\"prover_trusted_steps\":" << report.prover_trusted_steps
		    << ",\"rejected_obligations\":" << rejected_total
		    << ",\"proof_requires_runtime_bounds_checks\":"
		    << (report.codegen_eligible ? "false" : "null")
		    << ",\"kernel_runtime_bounds_checks\":"
		    << (codegen_emitted_ok ? "0" : "null")
		    << ",\"totals\":{\"functions\":" << report.functions.size()
		    << ",\"functions_cached\":" << t.total_cached
		    << ",\"obligations_proved\":" << module_proved
		    << ",\"obligations_candidate\":" << t.total_candidates
		    << ",\"obligations_rejected\":" << rejected_total
		    << ",\"obligations_unresolved\":" << t.total_unresolved
		    << ",\"elementary_verified\":" << elementary_verified
		    << ",\"witnesses\":{\"interval\":" << t.tot_interval
		    << ",\"farkas\":" << t.tot_farkas
		    << ",\"rup\":" << t.tot_rup
		    << ",\"float\":" << t.tot_float
		    << ",\"enum\":" << t.tot_enum
		    << ",\"const\":" << t.tot_const
		    << ",\"domain_step\":" << t.tot_domain << "}"
		    << ",\"smt\":{\"queries\":" << t.tot_smt_queries
		    << ",\"proved\":" << t.tot_smt_proved
		    << ",\"cache_hits\":" << t.tot_smt_hits << "}}"
		    << ",\"functions\":[";
		for (std::size_t i = 0; i < report.functions.size(); ++i)
		{
			const FunctionProofExplain& f = report.functions[i];
			if (i != 0)
				out << ',';
			out << "{\"name\":";
			AppendJsonString(out, f.name.empty() ? "<unnamed>" : f.name);
			out << ",\"is_global_initializer\":" << (f.is_global_initializer ? "true" : "false")
			    << ",\"cache\":\"" << CacheHitKindName(f.cache_hit)
			    << "\",\"uses_secret_types\":" << (f.uses_secret_types ? "true" : "false")
			    << ",\"obligations_proved\":" << f.proved_obligations
			    << ",\"obligations_candidate\":" << f.candidate_obligations
			    << ",\"obligations_rejected\":" << f.rejected_obligations
			    << ",\"obligations_unresolved\":" << f.unresolved_obligations
			    << ",\"kinds\":{\"bounds\":" << f.kind_bounds
			    << ",\"overflow\":" << f.kind_overflow
			    << ",\"shift\":" << f.kind_shift
			    << ",\"div_zero\":" << f.kind_div_zero
			    << ",\"float_to_int\":" << f.kind_float_to_int
			    << ",\"enum\":" << f.kind_enum
			    << ",\"requires\":" << f.kind_requires
			    << ",\"ensures\":" << f.kind_ensures
			    << ",\"assert\":" << f.kind_assert
			    << ",\"invariant\":" << f.kind_invariant
			    << ",\"decreases\":" << f.kind_decreases
			    << ",\"other\":" << f.kind_other << "}"
			    << ",\"witnesses\":{\"interval\":" << f.witness_interval
			    << ",\"farkas\":" << f.witness_farkas
			    << ",\"rup\":" << f.witness_rup
			    << ",\"float\":" << f.witness_float
			    << ",\"enum\":" << f.witness_enum
			    << ",\"const\":" << f.witness_const
			    << ",\"domain_step\":" << f.witness_domain_step << "}"
			    << ",\"smt\":{\"queries\":" << f.smt_queries
			    << ",\"proved\":" << f.smt_proved
			    << ",\"cache_hits\":" << f.smt_cache_hits << "}}";
		}
		out << "]}";
		return out.str();
	}
}  // namespace Rhenium
