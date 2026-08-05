#include "VerificationProver.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <optional>
#include <queue>
#include <string>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		using TermId = std::uint32_t;
		constexpr TermId InvalidTerm = 0;

		struct Interval
		{
			bool          known = false;
			std::uint64_t lower = 0;
			std::uint64_t upper = 0;

			static Interval Unknown() { return {}; }
			static Interval Exact(std::uint64_t value) { return Interval{true, value, value}; }
		};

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

		bool FitsPositiveBits(std::uint64_t value, std::uint32_t bits)
		{
			if (bits >= 64)
				return true;
			if (bits == 0)
				return value == 0;
			return value <= (std::uint64_t{1} << bits) - 1;
		}

		Interval DeclaredInterval(const VerificationType& type)
		{
			if (type.kind == VerificationTypeKind::Bool)
				return Interval{true, 0, 1};
			if ((type.kind == VerificationTypeKind::Integer
			     || type.kind == VerificationTypeKind::Enum)
			    && !type.is_signed && type.bit_width <= 64)
				return Interval{true, 0, UnsignedMaximum(type.bit_width)};
			return Interval::Unknown();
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
				case VerificationTypeKind::Pointer: return 8;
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
				case VerificationTypeKind::Void:
				case VerificationTypeKind::DynamicArray:
				case VerificationTypeKind::Slice: return std::nullopt;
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
			const std::uint64_t lower = std::max(left.lower, right.lower);
			const std::uint64_t upper = std::min(left.upper, right.upper);
			return lower <= upper ? Interval{true, lower, upper} : Interval::Unknown();
		}

		Interval NonnegativeDifferenceInterval(
			const Interval& left,
			const Interval& right,
			bool            right_is_at_most_left
		)
		{
			if (!left.known || !right.known || right.lower > left.upper)
				return Interval::Unknown();
			if (!right_is_at_most_left && left.lower < right.upper)
				return Interval::Unknown();
			const std::uint64_t lower = left.lower >= right.upper ? left.lower - right.upper : 0;
			const std::uint64_t upper = left.upper - right.lower;
			return lower <= upper ? Interval{true, lower, upper} : Interval::Unknown();
		}

		bool NonnegativeBinaryResultFits(
			VerificationOperation operation,
			const VerificationType& type,
			const Interval&         left,
			const Interval&         right
		)
		{
			if (!left.known || !right.known)
				return false;
			const std::uint32_t bits = PositiveValueBits(type);
			if (!FitsPositiveBits(left.upper, bits))
				return false;
			if (operation == VerificationOperation::CheckedShiftLeft)
			{
				if (left.upper == 0)
					return true;
				return right.upper <= std::numeric_limits<std::uint32_t>::max()
				    && BitLength(left.upper) + static_cast<std::uint32_t>(right.upper) <= bits;
			}
			if (!FitsPositiveBits(right.upper, bits))
				return false;
			if (operation == VerificationOperation::CheckedAdd)
			{
				if (std::numeric_limits<std::uint64_t>::max() - left.upper >= right.upper)
					return FitsPositiveBits(left.upper + right.upper, bits);
				return bits >= 65;
			}
			if (operation == VerificationOperation::CheckedSubtract)
				return left.lower >= right.upper;
			if (operation == VerificationOperation::CheckedMultiply)
			{
				if (left.upper == 0 || right.upper == 0)
					return true;
				if (left.upper <= std::numeric_limits<std::uint64_t>::max() / right.upper)
					return FitsPositiveBits(left.upper * right.upper, bits);
				return BitLength(left.upper) + BitLength(right.upper) <= bits;
			}
			return true;
		}

		template<typename T, std::size_t InlineCapacity>
		class SmallVector
		{
		public:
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

		template<typename T, std::size_t ChunkSize = 64>
		class CowTable
		{
		private:
			using Chunk = std::array<std::optional<T>, ChunkSize>;

		public:
			const T* Get(TermId id) const
			{
				const std::size_t chunk = id / ChunkSize;
				const std::size_t slot  = id % ChunkSize;
				if (chunk >= m_chunks.size() || !m_chunks[chunk]
				    || !(*m_chunks[chunk])[slot])
					return nullptr;
				return &*(*m_chunks[chunk])[slot];
			}

			void Set(TermId id, T value)
			{
				const std::size_t chunk = id / ChunkSize;
				const std::size_t slot  = id % ChunkSize;
				if (chunk >= m_chunks.size())
					m_chunks.resize(chunk + 1);
				if (!m_chunks[chunk])
					m_chunks[chunk] = std::make_shared<Chunk>();
				else if (!m_chunks[chunk].unique())
					m_chunks[chunk] = std::make_shared<Chunk>(*m_chunks[chunk]);
				(*m_chunks[chunk])[slot] = std::move(value);
			}

			void Erase(TermId id)
			{
				const std::size_t chunk = id / ChunkSize;
				const std::size_t slot  = id % ChunkSize;
				if (chunk >= m_chunks.size() || !m_chunks[chunk]
				    || !(*m_chunks[chunk])[slot])
					return;
				if (!m_chunks[chunk].unique())
					m_chunks[chunk] = std::make_shared<Chunk>(*m_chunks[chunk]);
				(*m_chunks[chunk])[slot].reset();
			}

			SmallVector<TermId, 64> Keys() const
			{
				SmallVector<TermId, 64> result;
				for (std::size_t chunk = 0; chunk < m_chunks.size(); ++chunk)
				{
					if (!m_chunks[chunk])
						continue;
					for (std::size_t slot = 0; slot < ChunkSize; ++slot)
						if ((*m_chunks[chunk])[slot])
							result.push_back(static_cast<TermId>(chunk * ChunkSize + slot));
				}
				return result;
			}

		private:
			std::vector<std::shared_ptr<Chunk>> m_chunks;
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
		};

		struct Term
		{
			TermOperation       operation = TermOperation::Invalid;
			TermId              left      = InvalidTerm;
			TermId              right     = InvalidTerm;
			VerificationTypeId  type;
			FunctionId          function;
			PlaceId             place;
			std::uint64_t        value      = 0;
			bool                 is_wrapping = false;

			bool operator==(const Term& other) const
			{
				return operation == other.operation && left == other.left && right == other.right
				    && type == other.type && function == other.function && place == other.place
				    && value == other.value && is_wrapping == other.is_wrapping;
			}
		};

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
			std::size_t size = 0;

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
				m_terms.reserve(1 + value_count + place_count);
				m_terms.push_back(Term{});
				Rehash(2 * (1 + value_count + place_count));
			}

			TermId Intern(const Term& term)
			{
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

			bool DependsOn(TermId id, FunctionId function, PlaceId place) const
			{
				const Term* term = Get(id);
				if (!term)
					return false;
				if (term->operation == TermOperation::Place)
					return term->function == function && term->place == place;
				return DependsOn(term->left, function, place)
				    || DependsOn(term->right, function, place);
			}

			bool IsStableExpression(TermId id) const
			{
				const Term* term = Get(id);
				if (!term || term->operation == TermOperation::Invalid
				    || term->operation == TermOperation::Opaque)
					return false;
				if (term->left != InvalidTerm && !IsStableExpression(term->left))
					return false;
				if (term->right != InvalidTerm && !IsStableExpression(term->right))
					return false;
				return true;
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
					case VerificationOperation::RawPointer:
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
					case VerificationOperation::Phi:
						{
							if (instruction.phi_input_count == 2)
							{
								const VerificationPhiInput& first =
									function.phi_inputs[instruction.first_phi_input];
								const VerificationPhiInput& second =
									function.phi_inputs[instruction.first_phi_input + 1];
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
					case VerificationOperation::LoopInvariant:
					case VerificationOperation::Discard:
					case VerificationOperation::Invalid: return InvalidTerm;
					case VerificationOperation::AllocateAutomatic:
					case VerificationOperation::Index:
					case VerificationOperation::BitExtract:
					case VerificationOperation::Member:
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
				    || term.operation == TermOperation::GreaterEqual)
				{
					term.left  = operand(0);
					term.right = operand(1);
				}
				memo = Intern(term);
				return memo;
			}

			const VerificationModule& m_module;
			std::vector<Term>          m_terms;
			std::vector<TermId>        m_term_buckets;
			std::vector<std::size_t>   m_value_offsets;
			std::vector<TermId>        m_value_terms;
			std::vector<TermId>        m_substitution_terms;
			std::vector<std::uint32_t> m_substitution_generations;
			std::uint32_t              m_substitution_generation = 0;
		};

		struct Facts
		{
			CowTable<Interval>      intervals;
			CowTable<TermId>        less_than_length;
			SmallVector<std::pair<TermId, TermId>, 32> less_equal;
			SmallVector<std::pair<TermId, TermId>, 16> less_than;
			CowTable<std::uint64_t> minimum_lengths;
			CowTable<Interval>      length_intervals;
			CowTable<TermId>        length_sources;
			SmallVector<TermId, 32> nonzero;
		};

		struct ProofQueryCache
		{
			std::uint32_t generation = 0;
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

		struct FunctionSummary
		{
			Interval            interval;
			std::vector<PlaceId> upper_bound_parameters;
			ValueId             expression_result;
			bool                has_result = false;
			bool                supported  = true;
		};

		class IRProver
		{
		public:
			explicit IRProver(const VerificationModule& module)
				: m_module(module)
				, m_terms(module)
			{
				m_function_summaries.resize(module.functions.size());
				m_function_summary_states.resize(module.functions.size(), 0);
				std::size_t term_capacity = 1;
				for (const VerificationFunction& function: module.functions)
					term_capacity += function.values.size() + function.places.size();
				m_query_intervals.reserve(term_capacity);
				m_query_relations.reserve(term_capacity);
			}

			VerificationProofResult Run();

		private:
			struct BlockInput
			{
				std::optional<Facts> facts;
				std::size_t          changes = 0;
			};

			struct TransferResult
			{
				Facts facts;
				std::vector<std::pair<BlockId, Facts>> successors;
			};

			const VerificationType* Type(VerificationTypeId id) const;
			const VerificationType* Type(TermId term) const { return m_terms.Type(term); }
			SourceSpan Span(OriginId origin) const;
			ProofQueryCache BeginProofQuery() const;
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
			Interval EvaluateLength(TermId sequence, const Facts& facts) const;
			bool ProvesTermLessEqual(TermId left, TermId right, const Facts& facts) const;
			bool ProvesTermLessEqual(
				TermId          left,
				TermId          right,
				const Facts&    facts,
				ProofQueryCache& cache
			) const;
			bool ProvesTermBelowLength(TermId index, TermId sequence, const Facts& facts) const;
			bool IsKnownNonzero(TermId term, const Facts& facts) const;
			bool ProveCondition(TermId condition, const Facts& facts) const;
			void RefineTrue(TermId condition, Facts& facts) const;
			void RefineFalse(TermId condition, Facts& facts) const;
			void RefineComparison(
				TermId        left,
				TermId        right,
				TermOperation operation,
				Facts&        facts
			) const;
			void ReduceFacts(Facts& facts) const;
			Facts JoinFacts(Facts left, const Facts& right) const;
			Facts WidenFacts(const Facts& previous, Facts next) const;
			bool FactsEqual(const Facts& left, const Facts& right) const;
			void ForgetPlace(Facts& facts, FunctionId function, PlaceId place) const;
			Facts InitialFacts(const VerificationFunction& function);
			void ProcessInstruction(
				const VerificationFunction&    function,
				const VerificationInstruction& instruction,
				Facts&                         facts,
				bool                           emit
			);
			TransferResult TransferBlock(
				const VerificationFunction& function,
				BlockId                    block,
				Facts                      facts,
				bool                       emit
			);
			std::vector<BlockInput> ComputeBlockInputs(const VerificationFunction& function);
			std::vector<BlockInput> ComputeBlockInputs(
				const VerificationFunction& function,
				Facts                       entry_facts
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
			const FunctionSummary& GetFunctionSummary(
				const VerificationFunction& function
			);
			void CheckCallContracts(
				const VerificationFunction&    caller,
				const VerificationInstruction& call,
				const VerificationFunction&    callee,
				const Facts&                   caller_facts
			);
			Substitution BuildCallSubstitution(
				const VerificationFunction&    caller,
				const VerificationInstruction& call,
				const VerificationFunction&    callee
			);
			bool IsInstantiableResult(
				TermId                       term,
				FunctionId                   function,
				const std::vector<PlaceId>& stable_parameters
			) const;
			void ProcessCall(
				const VerificationFunction&    function,
				const VerificationInstruction& instruction,
				Facts&                         facts,
				bool                           emit
			);
			void Obligation(
				VerificationObligationKind kind,
				OriginId                     origin,
				bool                         proved,
				std::string                  message,
				std::string                  detail = {}
			);

			const VerificationModule& m_module;
			TermArena                    m_terms;
			VerificationProofResult      m_result;
			std::vector<FunctionSummary> m_function_summaries;
			std::vector<std::uint8_t>    m_function_summary_states;
			mutable std::vector<ProofIntervalCacheEntry> m_query_intervals;
			mutable std::vector<ProofRelationCacheEntry> m_query_relations;
			mutable std::uint32_t                    m_query_generation = 0;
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

		ProofQueryCache IRProver::BeginProofQuery() const
		{
			if (++m_query_generation == 0)
			{
				for (ProofIntervalCacheEntry& entry: m_query_intervals)
					entry.generation = 0;
				m_query_generation = 1;
			}
			if (m_query_intervals.size() < m_terms.Size())
				m_query_intervals.resize(m_terms.Size());
			m_query_relations.clear();
			return ProofQueryCache{m_query_generation};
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

		Interval IRProver::EvaluateLength(TermId sequence, const Facts& facts) const
		{
			Interval result = Interval::Unknown();
			if (const Interval* length = facts.length_intervals.Get(sequence))
				result = *length;
			if (const TermId* source = facts.length_sources.Get(sequence))
				if (const Interval* value = facts.intervals.Get(*source))
					result = IntersectIntervals(result, *value);
			if (const std::uint64_t* minimum = facts.minimum_lengths.Get(sequence))
				result = IntersectIntervals(
					result,
					Interval{true, *minimum, std::numeric_limits<std::uint64_t>::max()}
				);
			const Term* term = m_terms.Get(sequence);
			if (!term)
				return result;
			if (term->operation == TermOperation::Sequence)
				return IntersectIntervals(result, Interval::Exact(term->value));
			const VerificationType* type = Type(sequence);
			if (type && type->kind == VerificationTypeKind::Array)
				return IntersectIntervals(result, Interval::Exact(type->array_length));
			return result;
		}

		Interval IRProver::EvaluateTerm(TermId term_id, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery();
			return EvaluateTerm(term_id, facts, cache);
		}

		Interval IRProver::EvaluateTerm(
			TermId          term_id,
			const Facts&    facts,
			ProofQueryCache& cache
		) const
		{
			if (term_id >= m_query_intervals.size() && term_id < m_terms.Size())
				m_query_intervals.resize(m_terms.Size());
			if (term_id < m_query_intervals.size())
			{
				ProofIntervalCacheEntry& entry = m_query_intervals[term_id];
				if (entry.generation == cache.generation && entry.state == 2)
					return entry.value;
				if (entry.generation == cache.generation && entry.state == 1)
					return Interval::Unknown();
				entry.generation = cache.generation;
				entry.state      = 1;
			}
			const Interval result = [&]() -> Interval
			{
			const Term* term = m_terms.Get(term_id);
			if (!term)
				return Interval::Unknown();
			auto fit_domain = [&](Interval value)
			{
				if (!value.known || term->operation == TermOperation::Constant)
					return value;
				const VerificationType* type = Type(term_id);
				const Interval domain = type ? DeclaredInterval(*type) : Interval::Unknown();
				return domain.known && value.upper > domain.upper ? Interval::Unknown() : value;
			};
			if (term->operation == TermOperation::Length)
			{
				Interval value = EvaluateLength(term->left, facts);
				if (const Interval* known = facts.intervals.Get(term_id))
					value = IntersectIntervals(value, *known);
				return fit_domain(value);
			}
			if (const Interval* known = facts.intervals.Get(term_id))
				if (known->known)
					return fit_domain(*known);
			if (term->operation == TermOperation::Constant)
				return Interval::Exact(term->value);
			if (term->operation == TermOperation::Place || term->operation == TermOperation::Opaque)
			{
				const VerificationType* type = Type(term_id);
				return type ? DeclaredInterval(*type) : Interval::Unknown();
			}
			if (term->operation == TermOperation::Sequence)
				return Interval::Unknown();
			if (term->operation == TermOperation::Convert)
				return fit_domain(EvaluateTerm(term->left, facts, cache));
			if (term->operation == TermOperation::LogicalNot)
			{
				const Interval operand = EvaluateTerm(term->left, facts, cache);
				return operand.known && operand.lower == operand.upper
				         ? Interval::Exact(operand.lower == 0 ? 1 : 0)
				         : Interval{true, 0, 1};
			}
			if (term->operation == TermOperation::LogicalAnd
			    || term->operation == TermOperation::LogicalOr)
			{
				const Interval left  = EvaluateTerm(term->left, facts, cache);
				const Interval right = EvaluateTerm(term->right, facts, cache);
				if (term->operation == TermOperation::LogicalAnd)
				{
					if ((left.known && left.upper == 0) || (right.known && right.upper == 0))
						return Interval::Exact(0);
					if (left.known && left.lower == 1 && right.known && right.lower == 1)
						return Interval::Exact(1);
				}
				else
				{
					if ((left.known && left.lower == 1) || (right.known && right.lower == 1))
						return Interval::Exact(1);
					if (left.known && left.upper == 0 && right.known && right.upper == 0)
						return Interval::Exact(0);
				}
				return Interval{true, 0, 1};
			}
			if (term->left == InvalidTerm || term->right == InvalidTerm)
				return Interval::Unknown();
			const Interval left  = EvaluateTerm(term->left, facts, cache);
			const Interval right = EvaluateTerm(term->right, facts, cache);
			const bool left_le_right = ProvesTermLessEqual(term->left, term->right, facts, cache);
			const bool right_le_left = ProvesTermLessEqual(term->right, term->left, facts, cache);
			if (term->operation == TermOperation::Less && right_le_left)
				return Interval::Exact(0);
			if (term->operation == TermOperation::LessEqual && left_le_right)
				return Interval::Exact(1);
			if (term->operation == TermOperation::Greater && left_le_right)
				return Interval::Exact(0);
			if (term->operation == TermOperation::GreaterEqual && right_le_left)
				return Interval::Exact(1);
			if (term->operation == TermOperation::Equal && left_le_right && right_le_left)
				return Interval::Exact(1);
			if (term->operation == TermOperation::NotEqual && left_le_right && right_le_left)
				return Interval::Exact(0);
			if (!left.known || !right.known)
				return Interval::Unknown();
			switch (term->operation)
			{
				case TermOperation::Add:
					if (left.upper > std::numeric_limits<std::uint64_t>::max() - right.upper)
						return Interval::Unknown();
					return fit_domain(
						Interval{true, left.lower + right.lower, left.upper + right.upper}
					);
				case TermOperation::Subtract:
					return fit_domain(NonnegativeDifferenceInterval(
						left,
						right,
						right_le_left
					));
				case TermOperation::Multiply:
					if (right.upper != 0
					    && left.upper > std::numeric_limits<std::uint64_t>::max() / right.upper)
						return Interval::Unknown();
					return fit_domain(
						Interval{true, left.lower * right.lower, left.upper * right.upper}
					);
				case TermOperation::Divide:
					return right.lower == 0
					         ? Interval::Unknown()
					         : fit_domain(
							   Interval{true, left.lower / right.upper, left.upper / right.lower}
						   );
				case TermOperation::Remainder:
					return right.lower == 0 ? Interval::Unknown()
					                        : fit_domain(Interval{true, 0, right.upper - 1});
				case TermOperation::BitAnd:
					return fit_domain(Interval{true, 0, std::min(left.upper, right.upper)});
				case TermOperation::BitOr:
				case TermOperation::BitXor:
					{
						const std::uint32_t bits = std::max(BitLength(left.upper), BitLength(right.upper));
						const std::uint64_t maximum =
							bits >= 64 ? std::numeric_limits<std::uint64_t>::max()
							: bits == 0 ? 0
							            : (std::uint64_t{1} << bits) - 1;
						return fit_domain(Interval{true, 0, maximum});
					}
				case TermOperation::ShiftRight:
					return right.upper >= 64
					         ? Interval::Unknown()
					         : fit_domain(Interval{true, 0, left.upper >> right.lower});
				case TermOperation::ShiftLeft:
					if (right.upper >= 64
					    || left.upper > std::numeric_limits<std::uint64_t>::max() >> right.upper)
						return Interval::Unknown();
					return fit_domain(
						Interval{true, left.lower << right.lower, left.upper << right.upper}
					);
				case TermOperation::Less:
					if (left.upper < right.lower) return Interval::Exact(1);
					if (left.lower >= right.upper) return Interval::Exact(0);
					return Interval{true, 0, 1};
				case TermOperation::LessEqual:
					if (left.upper <= right.lower) return Interval::Exact(1);
					if (left.lower > right.upper) return Interval::Exact(0);
					return Interval{true, 0, 1};
				case TermOperation::Greater:
					if (left.lower > right.upper) return Interval::Exact(1);
					if (left.upper <= right.lower) return Interval::Exact(0);
					return Interval{true, 0, 1};
				case TermOperation::GreaterEqual:
					if (left.lower >= right.upper) return Interval::Exact(1);
					if (left.upper < right.lower) return Interval::Exact(0);
					return Interval{true, 0, 1};
				case TermOperation::Equal:
					if (left.lower == left.upper && right.lower == right.upper
					    && left.lower == right.lower)
						return Interval::Exact(1);
					if (left.upper < right.lower || right.upper < left.lower)
						return Interval::Exact(0);
					return Interval{true, 0, 1};
				case TermOperation::NotEqual:
					if (left.upper < right.lower || right.upper < left.lower)
						return Interval::Exact(1);
					if (left.lower == left.upper && right.lower == right.upper
					    && left.lower == right.lower)
						return Interval::Exact(0);
					return Interval{true, 0, 1};
				default: return Interval::Unknown();
			}
			}();
			if (term_id < m_query_intervals.size())
			{
				ProofIntervalCacheEntry& entry = m_query_intervals[term_id];
				entry.value      = result;
				entry.generation = cache.generation;
				entry.state      = 2;
			}
			return result;
		}

		bool IRProver::ProvesTermLessEqual(TermId left, TermId right, const Facts& facts) const
		{
			ProofQueryCache cache = BeginProofQuery();
			return ProvesTermLessEqual(left, right, facts, cache);
		}

		bool IRProver::ProvesTermLessEqual(
			TermId          left,
			TermId          right,
			const Facts&    facts,
			ProofQueryCache& cache
		) const
		{
			if (left == InvalidTerm || right == InvalidTerm)
				return false;
			for (const ProofRelationCacheEntry& relation: m_query_relations)
				if (relation.left == left && relation.right == right)
					return relation.state == 2 && relation.result;
			const std::size_t cache_index = m_query_relations.size();
			m_query_relations.push_back(
				ProofRelationCacheEntry{left, right, 1, false}
			);
			const bool result = [&]()
			{
			struct AffineTerm
			{
				TermId        base   = InvalidTerm;
				int           sign   = 0;
				std::uint64_t offset = 0;
			};
			auto wrapping_operation_is_exact = [&](const Term& term)
			{
				if (!term.is_wrapping)
					return true;
				const Interval left_value  = EvaluateTerm(term.left, facts, cache);
				const Interval right_value = EvaluateTerm(term.right, facts, cache);
				if (!left_value.known || !right_value.known)
					return false;
				if (term.operation == TermOperation::Subtract)
					return left_value.lower >= right_value.upper;
				if (term.operation != TermOperation::Add)
					return false;
				const VerificationType* type = Type(term.type);
				const Interval domain = type ? DeclaredInterval(*type) : Interval::Unknown();
				return domain.known && right_value.upper <= domain.upper
				    && left_value.upper <= domain.upper - right_value.upper;
			};
			auto split_offset = [&](TermId id)
			{
				AffineTerm result{id, 0, 0};
				const Term* term = m_terms.Get(id);
				if (!term || !wrapping_operation_is_exact(*term)
				    || (term->operation != TermOperation::Add
				        && term->operation != TermOperation::Subtract))
					return result;
				const Term* offset = m_terms.Get(term->right);
				if (!offset || offset->operation != TermOperation::Constant)
					return result;
				result.base   = term->left;
				result.offset = offset->value;
				result.sign = result.offset == 0 ? 0 : term->operation == TermOperation::Add ? 1 : -1;
				return result;
			};
			auto same_base_less_equal = [&](TermId candidate_left, TermId candidate_right)
			{
				const AffineTerm lhs = split_offset(candidate_left);
				const AffineTerm rhs = split_offset(candidate_right);
				if (lhs.base != rhs.base)
					return false;
				if (lhs.sign < rhs.sign)
					return true;
				if (lhs.sign > rhs.sign)
					return false;
				if (lhs.sign < 0)
					return lhs.offset >= rhs.offset;
				return lhs.offset <= rhs.offset;
			};

			const Interval left_value  = EvaluateTerm(left, facts, cache);
			const Interval right_value = EvaluateTerm(right, facts, cache);
			if (left_value.known && right_value.known && left_value.upper <= right_value.lower)
				return true;
			std::vector<TermId> pending{left};
			std::vector<TermId> visited;
			while (!pending.empty())
			{
				const TermId current = pending.back();
				pending.pop_back();
				if (same_base_less_equal(current, right))
					return true;
				if (std::find(visited.begin(), visited.end(), current) != visited.end())
					continue;
				visited.push_back(current);
				for (const auto& relation: facts.less_equal)
					if (same_base_less_equal(current, relation.first))
						pending.push_back(relation.second);
				for (const auto& relation: facts.less_than)
					if (same_base_less_equal(current, relation.first))
						pending.push_back(relation.second);
			}
			return false;
			}();
			m_query_relations[cache_index].result = result;
			m_query_relations[cache_index].state  = 2;
			return result;
		}

		bool IRProver::ProvesTermBelowLength(
			TermId index,
			TermId sequence,
			const Facts& facts
		) const
		{
			if (index == InvalidTerm || sequence == InvalidTerm)
				return false;
			if (const TermId* direct = facts.less_than_length.Get(index))
				if (*direct == sequence)
					return true;
			for (TermId bounded: facts.less_than_length.Keys())
				if (const TermId* length = facts.less_than_length.Get(bounded))
					if (*length == sequence && ProvesTermLessEqual(index, bounded, facts))
						return true;
			const Interval index_value = EvaluateTerm(index, facts);
			const Interval length      = EvaluateLength(sequence, facts);
			if (index_value.known && length.known && index_value.upper < length.lower)
				return true;
			const std::uint64_t* minimum = facts.minimum_lengths.Get(sequence);
			return index_value.known && minimum && index_value.upper < *minimum;
		}

		bool IRProver::IsKnownNonzero(TermId term, const Facts& facts) const
		{
			const Interval value = EvaluateTerm(term, facts);
			return (value.known && value.lower > 0)
			    || std::find(facts.nonzero.begin(), facts.nonzero.end(), term) != facts.nonzero.end();
		}

		bool IRProver::ProveCondition(TermId condition, const Facts& facts) const
		{
			const Term* term = m_terms.Get(condition);
			if (!term)
				return false;
			if (term->operation == TermOperation::LogicalAnd)
			{
				if (!ProveCondition(term->left, facts))
					return false;
				Facts right_facts = facts;
				RefineTrue(term->left, right_facts);
				return ProveCondition(term->right, right_facts);
			}
			if (term->operation == TermOperation::LogicalOr)
			{
				if (ProveCondition(term->left, facts))
					return true;
				Facts right_facts = facts;
				RefineFalse(term->left, right_facts);
				return ProveCondition(term->right, right_facts);
			}
			if (term->operation == TermOperation::NotEqual
			    && EvaluateTerm(term->right, facts).known
			    && EvaluateTerm(term->right, facts).lower == 0
			    && EvaluateTerm(term->right, facts).upper == 0
			    && IsKnownNonzero(term->left, facts))
				return true;
			if (term->operation == TermOperation::LessEqual
			    && ProvesTermLessEqual(term->left, term->right, facts))
				return true;
			if (term->operation == TermOperation::GreaterEqual
			    && ProvesTermLessEqual(term->right, term->left, facts))
				return true;
			if (term->operation == TermOperation::Equal
			    && ProvesTermLessEqual(term->left, term->right, facts)
			    && ProvesTermLessEqual(term->right, term->left, facts))
				return true;
			const Interval value = EvaluateTerm(condition, facts);
			return value.known && value.lower == 1 && value.upper == 1;
		}

		void IRProver::RefineTrue(TermId condition, Facts& facts) const
		{
			const Term* term = m_terms.Get(condition);
			if (!term)
				return;
			if (term->operation == TermOperation::LogicalNot)
			{
				RefineFalse(term->left, facts);
				return;
			}
			if (term->operation == TermOperation::LogicalAnd)
			{
				RefineTrue(term->left, facts);
				RefineTrue(term->right, facts);
				return;
			}
			if (term->operation == TermOperation::Equal || term->operation == TermOperation::NotEqual
			    || term->operation == TermOperation::Less
			    || term->operation == TermOperation::LessEqual
			    || term->operation == TermOperation::Greater
			    || term->operation == TermOperation::GreaterEqual)
				RefineComparison(term->left, term->right, term->operation, facts);
		}

		void IRProver::RefineFalse(TermId condition, Facts& facts) const
		{
			const Term* term = m_terms.Get(condition);
			if (!term)
				return;
			if (term->operation == TermOperation::LogicalNot)
			{
				RefineTrue(term->left, facts);
				return;
			}
			if (term->operation == TermOperation::LogicalOr)
			{
				RefineFalse(term->left, facts);
				RefineFalse(term->right, facts);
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
				RefineComparison(term->left, term->right, inverse, facts);
		}

		void IRProver::RefineComparison(
			TermId left,
			TermId right,
			TermOperation operation,
			Facts& facts
		) const
		{
			const Interval right_value = EvaluateTerm(right, facts);
			auto record_less_equal = [&](TermId relation_left, TermId relation_right)
			{
				if (relation_left == InvalidTerm || relation_right == InvalidTerm)
					return;
				const std::pair<TermId, TermId> relation{relation_left, relation_right};
				if (std::find(facts.less_equal.begin(), facts.less_equal.end(), relation)
				    == facts.less_equal.end())
					facts.less_equal.push_back(relation);
			};
			if (operation == TermOperation::Less || operation == TermOperation::LessEqual)
				record_less_equal(left, right);
			else if (operation == TermOperation::Greater || operation == TermOperation::GreaterEqual)
				record_less_equal(right, left);
			else if (operation == TermOperation::Equal)
			{
				record_less_equal(left, right);
				record_less_equal(right, left);
			}
			auto record_less_than = [&](TermId relation_left, TermId relation_right)
			{
				if (relation_left == InvalidTerm || relation_right == InvalidTerm)
					return;
				const std::pair<TermId, TermId> relation{relation_left, relation_right};
				if (std::find(facts.less_than.begin(), facts.less_than.end(), relation)
				    == facts.less_than.end())
					facts.less_than.push_back(relation);
			};
			if (operation == TermOperation::Less)
				record_less_than(left, right);
			else if (operation == TermOperation::Greater)
				record_less_than(right, left);
			if (right_value.known && right_value.lower == 0 && right_value.upper == 0)
			{
				const auto known = std::find(facts.nonzero.begin(), facts.nonzero.end(), left);
				if ((operation == TermOperation::NotEqual || operation == TermOperation::Less
				     || operation == TermOperation::Greater)
				    && known == facts.nonzero.end())
					facts.nonzero.push_back(left);
				else if (operation == TermOperation::Equal && known != facts.nonzero.end())
					facts.nonzero.erase(known);
			}
			if (right_value.known)
			{
				Interval value = facts.intervals.Get(left) ? *facts.intervals.Get(left)
				                                           : Interval::Unknown();
				const VerificationType* left_type = Type(left);
				if (!value.known && left_type
				    && (left_type->kind == VerificationTypeKind::Integer
				        || left_type->kind == VerificationTypeKind::Enum)
				    && !left_type->is_signed && left_type->bit_width <= 64)
					value = DeclaredInterval(*left_type);
				if (value.known && operation == TermOperation::Less && right_value.upper > 0)
					value.upper = std::min(value.upper, right_value.upper - 1);
				else if (value.known && operation == TermOperation::LessEqual)
					value.upper = std::min(value.upper, right_value.upper);
				else if (value.known && operation == TermOperation::Greater
				         && right_value.lower < std::numeric_limits<std::uint64_t>::max())
					value.lower = std::max(value.lower, right_value.lower + 1);
				else if (value.known && operation == TermOperation::GreaterEqual)
					value.lower = std::max(value.lower, right_value.lower);
				else if (value.known && operation == TermOperation::Equal)
				{
					value.lower = std::max(value.lower, right_value.lower);
					value.upper = std::min(value.upper, right_value.upper);
				}
				else if (value.known && operation == TermOperation::NotEqual
				         && right_value.lower == 0 && right_value.upper == 0)
					value.lower = std::max<std::uint64_t>(value.lower, 1);
				if (value.known && value.lower <= value.upper)
					facts.intervals.Set(left, value);
			}

			const Term* right_term = m_terms.Get(right);
			const TermId right_length = right_term && right_term->operation == TermOperation::Length
			                          ? right_term->left
			                          : InvalidTerm;
			const Interval left_value = EvaluateTerm(left, facts);
			if (right_length != InvalidTerm && operation == TermOperation::Less && left_value.known)
				facts.less_than_length.Set(left, right_length);
			if (right_length != InvalidTerm && left_value.known
			    && (operation == TermOperation::Less || operation == TermOperation::LessEqual))
			{
				const std::uint64_t addition = operation == TermOperation::Less ? 1 : 0;
				if (left_value.lower <= std::numeric_limits<std::uint64_t>::max() - addition)
				{
					const std::uint64_t minimum = left_value.lower + addition;
					const std::uint64_t old = facts.minimum_lengths.Get(right_length)
					                        ? *facts.minimum_lengths.Get(right_length)
					                        : 0;
					facts.minimum_lengths.Set(right_length, std::max(old, minimum));
					Interval length = facts.length_intervals.Get(right_length)
					                    ? *facts.length_intervals.Get(right_length)
					                    : Interval{
						  true,
						  0,
						  std::numeric_limits<std::uint64_t>::max(),
					  };
					length.lower = std::max(length.lower, minimum);
					facts.length_intervals.Set(right_length, length);
				}
			}
			const Term* left_term = m_terms.Get(left);
			const TermId left_length = left_term && left_term->operation == TermOperation::Length
			                         ? left_term->left
			                         : InvalidTerm;
			if (left_length != InvalidTerm && right_value.known)
			{
				Interval length = facts.length_intervals.Get(left_length)
				                    ? *facts.length_intervals.Get(left_length)
				                    : Interval{
					  true,
					  0,
					  std::numeric_limits<std::uint64_t>::max(),
				  };
				if (operation == TermOperation::Greater
				    && right_value.lower < std::numeric_limits<std::uint64_t>::max())
					length.lower = std::max(length.lower, right_value.lower + 1);
				else if (operation == TermOperation::GreaterEqual)
					length.lower = std::max(length.lower, right_value.lower);
				else if (operation == TermOperation::Less && right_value.upper > 0)
					length.upper = std::min(length.upper, right_value.upper - 1);
				else if (operation == TermOperation::LessEqual)
					length.upper = std::min(length.upper, right_value.upper);
				else if (operation == TermOperation::Equal)
				{
					length.lower = std::max(length.lower, right_value.lower);
					length.upper = std::min(length.upper, right_value.upper);
				}
				facts.length_intervals.Set(left_length, length);
				const std::uint64_t old = facts.minimum_lengths.Get(left_length)
				                        ? *facts.minimum_lengths.Get(left_length)
				                        : 0;
				facts.minimum_lengths.Set(left_length, std::max(old, length.lower));
			}
			ReduceFacts(facts);
		}

		void IRProver::ReduceFacts(Facts& facts) const
		{
			// Facts are sets.  Loop fixed points revisit the same stores and guards;
			// retaining duplicate relations makes every later graph query scan an
			// ever-growing vector even though the abstract state has not changed.
			// Keep the compact representation canonical at every reduction boundary.
			auto canonicalize = [](auto& values)
			{
				std::sort(values.begin(), values.end());
				values.erase(std::unique(values.begin(), values.end()), values.end());
			};
			canonicalize(facts.less_equal);
			canonicalize(facts.less_than);
			canonicalize(facts.nonzero);

			bool changed = false;
			do
			{
				changed = false;
				for (const auto& relation: facts.less_equal)
				{
					const Interval* left_known  = facts.intervals.Get(relation.first);
					const Interval* right_known = facts.intervals.Get(relation.second);
					if (!left_known || !right_known || !left_known->known || !right_known->known)
						continue;
					Interval left  = *left_known;
					Interval right = *right_known;
					const std::uint64_t left_upper = std::min(left.upper, right.upper);
					if (left.lower <= left_upper && left_upper < left.upper)
					{
						left.upper = left_upper;
						facts.intervals.Set(relation.first, left);
						changed = true;
					}
					const std::uint64_t right_lower = std::max(right.lower, left.lower);
					if (right_lower <= right.upper && right_lower > right.lower)
					{
						right.lower = right_lower;
						facts.intervals.Set(relation.second, right);
						changed = true;
					}
				}
			}
			while (changed);
			for (TermId term: facts.intervals.Keys())
				if (const Interval* interval = facts.intervals.Get(term))
					if (interval->known && interval->lower > 0
					    && std::find(facts.nonzero.begin(), facts.nonzero.end(), term)
					           == facts.nonzero.end())
						facts.nonzero.push_back(term);
		}

		Facts IRProver::JoinFacts(Facts left, const Facts& right) const
		{
			std::vector<std::pair<TermId, TermId>> common_length_bounds;
			for (TermId index: left.less_than_length.Keys())
				if (const TermId* sequence = left.less_than_length.Get(index))
					if (ProvesTermBelowLength(index, *sequence, right))
						common_length_bounds.emplace_back(index, *sequence);
			for (TermId index: right.less_than_length.Keys())
				if (const TermId* sequence = right.less_than_length.Get(index))
				{
					const std::pair<TermId, TermId> relation{index, *sequence};
					if (ProvesTermBelowLength(index, *sequence, left)
					    && std::find(
						   common_length_bounds.begin(),
						   common_length_bounds.end(),
						   relation
					   ) == common_length_bounds.end())
						common_length_bounds.push_back(relation);
				}
			for (TermId term: left.intervals.Keys())
			{
				const Interval* first  = left.intervals.Get(term);
				const Interval* second = right.intervals.Get(term);
				if (!first || !first->known || !second || !second->known)
					left.intervals.Erase(term);
				else
					left.intervals.Set(term, JoinIntervals(*first, *second));
			}
			for (TermId term: left.less_than_length.Keys())
			{
				const TermId* first  = left.less_than_length.Get(term);
				const TermId* second = right.less_than_length.Get(term);
				if (!first || !second || *first != *second)
					left.less_than_length.Erase(term);
			}
			for (auto relation = left.less_equal.begin(); relation != left.less_equal.end();)
				if (std::find(right.less_equal.begin(), right.less_equal.end(), *relation)
				    == right.less_equal.end())
					relation = left.less_equal.erase(relation);
				else
					++relation;
			for (auto relation = left.less_than.begin(); relation != left.less_than.end();)
				if (std::find(right.less_than.begin(), right.less_than.end(), *relation)
				    == right.less_than.end())
					relation = left.less_than.erase(relation);
				else
					++relation;
			for (TermId term: left.minimum_lengths.Keys())
			{
				const std::uint64_t* first  = left.minimum_lengths.Get(term);
				const std::uint64_t* second = right.minimum_lengths.Get(term);
				if (!first || !second)
					left.minimum_lengths.Erase(term);
				else
					left.minimum_lengths.Set(term, std::min(*first, *second));
			}
			for (TermId term: left.length_intervals.Keys())
			{
				const Interval* first  = left.length_intervals.Get(term);
				const Interval* second = right.length_intervals.Get(term);
				if (!first || !first->known || !second || !second->known)
					left.length_intervals.Erase(term);
				else
					left.length_intervals.Set(term, JoinIntervals(*first, *second));
			}
			for (TermId term: left.length_sources.Keys())
			{
				const TermId* first  = left.length_sources.Get(term);
				const TermId* second = right.length_sources.Get(term);
				if (!first || !second || *first != *second)
					left.length_sources.Erase(term);
			}
			for (auto nonzero = left.nonzero.begin(); nonzero != left.nonzero.end();)
				if (std::find(right.nonzero.begin(), right.nonzero.end(), *nonzero)
				    == right.nonzero.end())
					nonzero = left.nonzero.erase(nonzero);
				else
					++nonzero;
			for (const auto& relation: common_length_bounds)
				left.less_than_length.Set(relation.first, relation.second);
			ReduceFacts(left);
			return left;
		}

		template<typename T, typename Equal>
		bool TablesEqual(const CowTable<T>& left, const CowTable<T>& right, Equal equal)
		{
			const auto left_keys  = left.Keys();
			const auto right_keys = right.Keys();
			if (left_keys.size() != right_keys.size()
			    || !std::equal(left_keys.begin(), left_keys.end(), right_keys.begin()))
				return false;
			for (TermId key: left_keys)
				if (!equal(*left.Get(key), *right.Get(key)))
					return false;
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
				return std::all_of(
					first.begin(),
					first.end(),
					[&](const auto& value)
					{ return std::find(second.begin(), second.end(), value) != second.end(); }
				) && std::all_of(
					second.begin(),
					second.end(),
					[&](const auto& value)
					{ return std::find(first.begin(), first.end(), value) != first.end(); }
				);
			};
			return TablesEqual(left.intervals, right.intervals, interval_equal)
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
			    && set_equal(left.nonzero, right.nonzero);
		}

		Facts IRProver::WidenFacts(const Facts& previous, Facts next) const
		{
			next = JoinFacts(previous, std::move(next));
			for (TermId term: previous.intervals.Keys())
			{
				const Interval* old_interval = previous.intervals.Get(term);
				const Interval* current      = next.intervals.Get(term);
				if (old_interval && current
				    && (current->lower < old_interval->lower || current->upper > old_interval->upper))
					next.intervals.Erase(term);
			}
			for (TermId term: previous.length_intervals.Keys())
			{
				const Interval* old_interval = previous.length_intervals.Get(term);
				const Interval* current      = next.length_intervals.Get(term);
				if (old_interval && current
				    && (current->lower < old_interval->lower || current->upper > old_interval->upper))
					next.length_intervals.Erase(term);
			}
			for (TermId term: previous.minimum_lengths.Keys())
			{
				const std::uint64_t* old_minimum = previous.minimum_lengths.Get(term);
				const std::uint64_t* current     = next.minimum_lengths.Get(term);
				if (old_minimum && current && *current < *old_minimum)
					next.minimum_lengths.Erase(term);
			}
			ReduceFacts(next);
			return next;
		}

		void IRProver::ForgetPlace(Facts& facts, FunctionId function, PlaceId place) const
		{
			auto depends = [&](TermId term) { return m_terms.DependsOn(term, function, place); };
			for (TermId term: facts.intervals.Keys())
				if (depends(term))
					facts.intervals.Erase(term);
			for (TermId term: facts.less_than_length.Keys())
			{
				const TermId* sequence = facts.less_than_length.Get(term);
				if (depends(term) || (sequence && depends(*sequence)))
					facts.less_than_length.Erase(term);
			}
			for (auto relation = facts.less_equal.begin(); relation != facts.less_equal.end();)
				if (depends(relation->first) || depends(relation->second))
					relation = facts.less_equal.erase(relation);
				else
					++relation;
			for (auto relation = facts.less_than.begin(); relation != facts.less_than.end();)
				if (depends(relation->first) || depends(relation->second))
					relation = facts.less_than.erase(relation);
				else
					++relation;
			for (TermId term: facts.minimum_lengths.Keys())
				if (depends(term))
					facts.minimum_lengths.Erase(term);
			for (TermId term: facts.length_intervals.Keys())
				if (depends(term))
					facts.length_intervals.Erase(term);
			for (TermId term: facts.length_sources.Keys())
			{
				const TermId* source = facts.length_sources.Get(term);
				if (depends(term) || (source && depends(*source)))
					facts.length_sources.Erase(term);
			}
			for (auto nonzero = facts.nonzero.begin(); nonzero != facts.nonzero.end();)
				if (depends(*nonzero))
					nonzero = facts.nonzero.erase(nonzero);
				else
					++nonzero;
		}

		Facts IRProver::InitialFacts(const VerificationFunction& function)
		{
			Facts facts;
			for (const VerificationSymbol& symbol: function.symbols)
			{
				if (symbol.kind != VerificationSymbolKind::Parameter
				    && symbol.kind != VerificationSymbolKind::Global)
					continue;
				const TermId term = m_terms.Place(function.id, symbol.place);
				const VerificationType* type = Type(symbol.type);
				if (!type)
					continue;
				const Interval domain = DeclaredInterval(*type);
				if (domain.known)
					facts.intervals.Set(term, domain);
				if (type->kind == VerificationTypeKind::Slice)
					facts.length_intervals.Set(
						term,
						Interval{true, 0, std::numeric_limits<std::uint64_t>::max()}
					);
				else if (type->kind == VerificationTypeKind::Array)
					facts.length_intervals.Set(term, Interval::Exact(type->array_length));
			}
			ReduceFacts(facts);
			return facts;
		}

		void IRProver::Obligation(
			VerificationObligationKind kind,
			OriginId                  origin,
			bool                      proved,
			std::string               message,
			std::string               detail
		)
		{
			m_result.outcomes.push_back(
				VerificationObligationOutcome{kind, Span(origin), proved}
			);
			if (proved)
				return;
			++m_result.unresolved_count;
			m_result.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Prover,
					Span(origin),
					std::move(message),
					std::move(detail),
				}
			);
		}

		Facts IRProver::BindCallFacts(
			const VerificationFunction&    caller,
			const VerificationInstruction& call,
			const VerificationFunction&    callee,
			const Facts&                   caller_facts
		)
		{
			Facts bound;
			std::vector<TermId> actual_terms;
			std::vector<TermId> formal_terms;
			std::uint32_t parameter_index = 0;
			for (const VerificationSymbol& symbol: callee.symbols)
			{
				if (symbol.kind != VerificationSymbolKind::Parameter)
					continue;
				if (parameter_index >= call.operand_count)
					break;
				const ValueId argument = caller.operands[call.first_operand + parameter_index++];
				const TermId actual = m_terms.ForValue(caller.id, argument);
				const TermId formal = m_terms.Place(callee.id, symbol.place);
				actual_terms.push_back(actual);
				formal_terms.push_back(formal);

				Interval value = EvaluateTerm(actual, caller_facts);
				const VerificationType* parameter_type = Type(symbol.type);
				if (!value.known && parameter_type)
					value = DeclaredInterval(*parameter_type);
				if (value.known)
					bound.intervals.Set(formal, value);
				if (IsKnownNonzero(actual, caller_facts))
					bound.nonzero.push_back(formal);

				if (!parameter_type
				    || (parameter_type->kind != VerificationTypeKind::Slice
				        && parameter_type->kind != VerificationTypeKind::Array
				        && parameter_type->kind != VerificationTypeKind::DynamicArray))
					continue;
				const Interval length = EvaluateLength(actual, caller_facts);
				if (length.known)
					bound.length_intervals.Set(formal, length);
				if (const std::uint64_t* minimum = caller_facts.minimum_lengths.Get(actual))
					bound.minimum_lengths.Set(formal, *minimum);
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
						bound.less_equal.emplace_back(formal_terms[left], formal_terms[right]);
					if (left != right
					    && std::find(
						   caller_facts.less_than.begin(),
						   caller_facts.less_than.end(),
						   std::pair<TermId, TermId>{actual_terms[left], actual_terms[right]}
					   ) != caller_facts.less_than.end())
						bound.less_than.emplace_back(formal_terms[left], formal_terms[right]);
					if (actual_terms[left] == InvalidTerm || actual_terms[right] == InvalidTerm)
						continue;
					for (TermId candidate: caller_facts.less_than_length.Keys())
						if (const TermId* sequence = caller_facts.less_than_length.Get(candidate))
							if (*sequence == actual_terms[right]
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
						if (*source == actual_terms[scalar])
						{
							bound.length_sources.Set(formal_terms[sequence], formal_terms[scalar]);
							break;
						}
			ReduceFacts(bound);
			return bound;
		}

		bool IRProver::IsInstantiableResult(
			TermId                       term_id,
			FunctionId                   function,
			const std::vector<PlaceId>& stable_parameters
		) const
		{
			const Term* term = m_terms.Get(term_id);
			if (!term)
				return false;
			if (term->operation == TermOperation::Constant
			    || term->operation == TermOperation::Sequence)
				return true;
			if (term->operation == TermOperation::Place)
				return term->function == function
				    && std::find(stable_parameters.begin(), stable_parameters.end(), term->place)
			           != stable_parameters.end();
			if (term->operation == TermOperation::Invalid
			    || term->operation == TermOperation::Opaque)
				return false;
			if (term->left != InvalidTerm
			    && !IsInstantiableResult(term->left, function, stable_parameters))
				return false;
			if (term->right != InvalidTerm
			    && !IsInstantiableResult(term->right, function, stable_parameters))
				return false;
			return term->left != InvalidTerm || term->right != InvalidTerm;
		}

		FunctionSummary IRProver::ComputeFunctionSummary(
			const VerificationFunction& function,
			const std::vector<BlockInput>& inputs
		)
		{
			++m_result.statistics.function_summaries_computed;
			FunctionSummary summary;
			std::vector<PlaceId> stable_parameters;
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
					summary_eligible = false;

			bool first_return = true;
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

				if (!summary_eligible
				    || block.terminator.kind != VerificationTerminatorKind::Return
				    || !block.terminator.value)
					continue;
				const TermId result_term = m_terms.ForValue(function.id, block.terminator.value);
				const Interval value = EvaluateTerm(result_term, facts);
				if (first_return)
				{
					summary.interval               = value;
					summary.upper_bound_parameters = stable_parameters;
					summary.expression_result      = block.terminator.value;
					first_return                    = false;
				}
				else
				{
					summary.interval = JoinIntervals(summary.interval, value);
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
			if (summary.expression_result)
			{
				const TermId expression = m_terms.ForValue(function.id, summary.expression_result);
				if (!IsInstantiableResult(expression, function.id, stable_parameters))
					summary.expression_result = ValueId::Invalid();
			}
			summary.has_result = summary_eligible && !first_return;
			summary.supported  = summary_eligible;
			return summary;
		}

		const FunctionSummary& IRProver::GetFunctionSummary(
			const VerificationFunction& function
		)
		{
			if (!InRange(function.id, m_function_summaries.size()))
			{
				static const FunctionSummary unsupported{
					Interval::Unknown(), {}, ValueId::Invalid(), false, false
				};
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
			std::size_t remaining = static_cast<std::size_t>(std::count_if(
				callee.instructions.begin(),
				callee.instructions.end(),
				[](const VerificationInstruction& instruction)
				{ return instruction.operation == VerificationOperation::Assume; }
			));
			if (remaining == 0 || !InRange(callee.entry, callee.blocks.size()))
				return;
			++m_result.statistics.call_contracts_checked;
			Facts facts = BindCallFacts(caller, call, callee, caller_facts);
			const VerificationBlock& entry = callee.blocks[callee.entry.value];
			for (InstructionId instruction_id = entry.first_instruction;
			     instruction_id && remaining != 0;
			     instruction_id = callee.instructions[instruction_id.value].next)
			{
				const VerificationInstruction& instruction =
					callee.instructions[instruction_id.value];
				if (instruction.operation == VerificationOperation::Assume
				    && instruction.operand_count == 1)
				{
					const TermId condition = OperandTerm(callee, instruction, 0);
					Obligation(
						VerificationObligationKind::RequiresClause,
						call.origin,
						ProveCondition(condition, facts),
						"cannot establish contract for call to `"
							+ std::string(m_module.String(callee.name)) + "`",
						"required expression begins at line "
							+ std::to_string(Span(instruction.origin).begin.line)
					);
					--remaining;
				}
				ProcessInstruction(callee, instruction, facts, false);
			}
			if (remaining != 0)
				m_result.supported = false;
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
					    == VerificationEffectKind::UnknownWrite)
						m_result.supported = false;
				return;
			}
			const VerificationFunction& callee = m_module.functions[instruction.callee.value];
			const TermId call_term = instruction.result
			                       ? m_terms.ForValue(function.id, instruction.result)
			                       : InvalidTerm;
			const FunctionSummary& summary = GetFunctionSummary(callee);
			if (emit)
				CheckCallContracts(function, instruction, callee, facts);
			TermId instantiated_result = InvalidTerm;
			if (summary.expression_result)
			{
				const Substitution substitution =
					BuildCallSubstitution(function, instruction, callee);
				instantiated_result = m_terms.ForValue(
					callee.id,
					summary.expression_result,
					substitution
				);
			}
			if (call_term != InvalidTerm && summary.has_result)
			{
				const Interval instantiated_interval = instantiated_result == InvalidTerm
				                                           ? Interval::Unknown()
				                                           : EvaluateTerm(instantiated_result, facts);
				if (instantiated_interval.known)
					facts.intervals.Set(call_term, instantiated_interval);
				else if (summary.interval.known)
					facts.intervals.Set(call_term, summary.interval);
				if (instantiated_result != InvalidTerm)
				{
					facts.less_equal.emplace_back(call_term, instantiated_result);
					facts.less_equal.emplace_back(instantiated_result, call_term);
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
						facts.less_equal.emplace_back(call_term, argument);
				}
			}

			for (std::uint32_t effect_index = instruction.first_effect;
			     effect_index < instruction.first_effect + instruction.effect_count;
			     ++effect_index)
			{
				const VerificationEffect& effect = function.effects[effect_index];
				if (effect.kind == VerificationEffectKind::WritePlace && effect.place)
					ForgetPlace(facts, function.id, effect.place);
				else if (effect.kind == VerificationEffectKind::UnknownWrite)
					m_result.supported = false;
			}
			ReduceFacts(facts);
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
			if (instruction.operation == VerificationOperation::CheckedAdd
			    || instruction.operation == VerificationOperation::CheckedSubtract
			    || instruction.operation == VerificationOperation::CheckedMultiply
			    || instruction.operation == VerificationOperation::CheckedShiftLeft)
			{
				const TermId left_term  = OperandTerm(function, instruction, 0);
				const TermId right_term = OperandTerm(function, instruction, 1);
				const VerificationType* type = Type(instruction.type);
				const Interval amount = EvaluateTerm(right_term, facts);
				const bool shift_defined =
					instruction.operation != VerificationOperation::CheckedShiftLeft
					|| (type && amount.known && amount.upper < type->bit_width);
				const bool relational_subtraction =
					instruction.operation == VerificationOperation::CheckedSubtract && type
					&& !type->is_signed && ProvesTermLessEqual(right_term, left_term, facts);
				bool relational_successor = false;
				if (instruction.operation == VerificationOperation::CheckedAdd && type
				    && amount.known && amount.lower == 1 && amount.upper == 1)
				{
					const Interval domain = DeclaredInterval(*type);
					for (const auto& relation: facts.less_than)
					{
						const Interval upper = EvaluateTerm(relation.second, facts);
						if (domain.known && upper.known && upper.upper <= domain.upper
						    && ProvesTermLessEqual(left_term, relation.first, facts))
						{
							relational_successor = true;
							break;
						}
					}
				}
				// Shift-count definedness has its own, more useful obligation.  As
				// with the original prover, avoid a cascading overflow diagnostic
				// until that prerequisite is known.
				const bool proved = !shift_defined
				                  || (type
				                      && (relational_subtraction || relational_successor
				                          || NonnegativeBinaryResultFits(
							  instruction.operation,
							  *type,
							  EvaluateTerm(left_term, facts),
							  amount
						  )));
				if (emit)
				{
					auto describe = [](const Interval& interval)
					{
						if (!interval.known)
							return std::string("unknown");
						if (interval.lower == interval.upper)
							return std::to_string(interval.lower);
						return std::to_string(interval.lower) + ".."
						     + std::to_string(interval.upper);
					};
					const Interval left_value = EvaluateTerm(left_term, facts);
					Obligation(
						VerificationObligationKind::ArithmeticFits,
						instruction.origin,
						proved,
						"cannot establish that `" + std::string(operation_name())
							+ "` does not overflow",
						"ordinary arithmetic must fit its declared type; establish a bound with "
						"`requires` or a terminating `if`, or use `wrapping { ... }` for intentional "
						"modulo arithmetic; inferred operand ranges are " + describe(left_value)
							+ " and " + describe(amount)
					);
				}
			}
			if (instruction.operation == VerificationOperation::CheckedNegate)
			{
				const VerificationType* type = Type(instruction.type);
				const Interval operand = EvaluateTerm(OperandTerm(function, instruction, 0), facts);
				const bool proved = type && operand.known && (type->is_signed || operand.upper == 0);
				if (emit)
					Obligation(
						VerificationObligationKind::ArithmeticFits,
						instruction.origin,
						proved,
						"cannot establish that unary `-` does not overflow",
						"unsigned negation requires zero and signed negation must exclude the minimum "
						"value; use `wrapping { ... }` for intentional two's-complement negation"
					);
			}
			if (instruction.operation == VerificationOperation::Divide
			    || instruction.operation == VerificationOperation::Remainder)
			{
				const TermId divisor = OperandTerm(function, instruction, 1);
				if (emit)
					Obligation(
						VerificationObligationKind::DivisorNonzero,
						instruction.origin,
						IsKnownNonzero(divisor, facts),
						"cannot establish that divisor is nonzero"
					);
				const VerificationType* type = Type(instruction.type);
				if (emit && instruction.operation == VerificationOperation::Divide && type
				    && type->is_signed && !instruction.in_wrapping)
				{
					const Interval dividend = EvaluateTerm(OperandTerm(function, instruction, 0), facts);
					const Interval divisor_value = EvaluateTerm(divisor, facts);
					Obligation(
						VerificationObligationKind::SignedDivisionFits,
						instruction.origin,
						dividend.known || divisor_value.known,
						"cannot establish that signed division does not overflow",
						"exclude the minimum-value divided by -1 case, or use `wrapping { ... }`"
					);
				}
			}
			if (instruction.operation == VerificationOperation::CheckedShiftLeft
			    || instruction.operation == VerificationOperation::WrappingShiftLeft
			    || instruction.operation == VerificationOperation::ShiftRight)
			{
				const VerificationType* left_type = Type(OperandTerm(function, instruction, 0));
				const Interval amount = EvaluateTerm(OperandTerm(function, instruction, 1), facts);
				if (emit)
					Obligation(
						VerificationObligationKind::ShiftCountInRange,
						instruction.origin,
						left_type && amount.known && amount.upper < left_type->bit_width,
						"cannot establish that shift count is below the left operand width"
					);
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
					      || (value.known && value.upper <= 1);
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
					proved = value.known && FitsPositiveBits(value.upper, PositiveValueBits(*target));
				}
				if (emit)
				{
					const std::string name = target && target->name
					                         ? std::string(m_module.String(target->name))
					                         : "destination type";
					Obligation(
						VerificationObligationKind::ConversionPreservesValue,
						instruction.origin,
						proved,
						"cannot establish that conversion to `" + name + "` preserves the value",
						"ordinary conversions may not truncate or change signedness outside `wrapping "
						"{ ... }`"
					);
				}
			}
			if (instruction.operation == VerificationOperation::Convert)
			{
				const TermId source_term = OperandTerm(function, instruction, 0);
				const VerificationType* source = Type(source_term);
				const VerificationType* target = Type(instruction.type);
				if (target && target->kind == VerificationTypeKind::Enum)
				{
					bool proved = source && source->kind == VerificationTypeKind::Enum
					           && source->name == target->name;
					Interval value = EvaluateTerm(source_term, facts);
					if (!proved && value.known && value.lower == value.upper)
					{
						std::uint64_t candidate = value.lower;
						if (instruction.in_wrapping && target->bit_width < 64)
							candidate &= UnsignedMaximum(target->bit_width);
						for (const VerificationEnum& enumeration: m_module.enums)
						{
							if (enumeration.type != instruction.type)
								continue;
							for (std::uint32_t index = enumeration.first_case;
							     index < enumeration.first_case + enumeration.case_count;
							     ++index)
								proved = proved || m_module.enum_case_values[index] == candidate;
						}
					}
					if (emit)
					{
						const std::string name = target->name
						                           ? std::string(m_module.String(target->name))
						                           : std::string("<enum>");
						Obligation(
							VerificationObligationKind::ConversionProducesValidEnum,
							instruction.origin,
							proved,
							"cannot establish that conversion to enum `" + name
								+ "` produces a declared case",
							"enum values are closed; prove one case value even inside `wrapping { ... }`"
						);
					}
				}
			}
			if (instruction.operation == VerificationOperation::RawPointer && emit)
				Obligation(
					VerificationObligationKind::RawPointerSafety,
					instruction.origin,
					false,
					"raw pointer operation is outside the proved safe subset",
					"raw pointer provenance and lifetime proofs are not implemented yet"
				);
			if (instruction.operation == VerificationOperation::Index)
			{
				const TermId sequence = OperandTerm(function, instruction, 0);
				const TermId index    = OperandTerm(function, instruction, 1);
				const VerificationType* sequence_type = Type(sequence);
				const Interval index_value = EvaluateTerm(index, facts);
				const bool proved = sequence_type
				                  && (sequence_type->kind == VerificationTypeKind::Array
				                        ? index_value.known
				                            && index_value.upper < sequence_type->array_length
				                        : ProvesTermBelowLength(index, sequence, facts));
				if (emit)
					Obligation(
						VerificationObligationKind::IndexInBounds,
						instruction.origin,
						proved,
						"cannot establish that this index is in bounds",
						"add a `requires` clause, a terminating branch, or a loop invariant that proves "
						"the index is below `.len`"
					);
			}
			if (instruction.operation == VerificationOperation::Phi && instruction.result)
			{
				Interval joined = Interval::Unknown();
				bool first = true;
				for (std::uint32_t index = instruction.first_phi_input;
				     index < instruction.first_phi_input + instruction.phi_input_count;
				     ++index)
				{
					const TermId input = m_terms.ForValue(function.id, function.phi_inputs[index].value);
					const Interval value = EvaluateTerm(input, facts);
					joined = first ? value : JoinIntervals(joined, value);
					first = false;
				}
				if (joined.known)
					facts.intervals.Set(m_terms.ForValue(function.id, instruction.result), joined);
			}
			if (instruction.operation == VerificationOperation::AllocateAutomatic)
			{
				const TermId extent = OperandTerm(function, instruction, 0);
				const TermId place  = m_terms.Place(function.id, instruction.place);
				const Interval value = EvaluateTerm(extent, facts);
				if (value.known)
					facts.length_intervals.Set(place, value);
				facts.length_sources.Set(place, extent);
				const Term* extent_term = m_terms.Get(extent);
				if (extent_term && extent_term->operation == TermOperation::Add)
				{
					const Interval addition = EvaluateTerm(extent_term->right, facts);
					if (addition.known && addition.lower > 0)
						facts.less_than_length.Set(extent_term->left, place);
				}
				const VerificationType* array_type = Type(instruction.type);
				const auto element_size = array_type
				                               ? AutomaticElementSizeUpperBound(
								 array_type->element,
								 m_module
							 )
				                               : std::nullopt;
				const bool allocation_fits = value.known && element_size
				                          && (*element_size == 0
				                              || value.upper
				                                     <= std::numeric_limits<std::uint64_t>::max()
				                                            / *element_size);
				if (emit)
					Obligation(
						VerificationObligationKind::AutomaticAllocationFits,
						ValueOrigin(
							function,
							function.operands[instruction.first_operand]
						),
						allocation_fits,
						"cannot establish that runtime array allocation size fits usize",
						"bound the extent so extent * element storage size is at most usize.max"
					);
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
				const Interval value = EvaluateTerm(source, facts);
				const bool nonzero   = IsKnownNonzero(source, facts);
				std::vector<TermId> preserved_upper_bounds;
				for (const auto& relation: facts.less_equal)
					if (m_terms.IsStableExpression(relation.second)
					    && !m_terms.DependsOn(relation.second, function.id, instruction.place)
					    && ProvesTermLessEqual(source, relation.second, facts))
						preserved_upper_bounds.push_back(relation.second);
				std::optional<TermId> preserved_length;
				for (TermId bounded: facts.less_than_length.Keys())
					if (const TermId* sequence = facts.less_than_length.Get(bounded))
						if (!m_terms.DependsOn(*sequence, function.id, instruction.place)
						    && ProvesTermLessEqual(source, bounded, facts))
							preserved_length = *sequence;
				ForgetPlace(facts, function.id, instruction.place);
				if (value.known)
					facts.intervals.Set(target, value);
				if (nonzero)
					facts.nonzero.push_back(target);
				if (source != InvalidTerm && m_terms.IsStableExpression(source)
				    && !m_terms.DependsOn(source, function.id, instruction.place))
				{
					facts.less_equal.emplace_back(target, source);
					facts.less_equal.emplace_back(source, target);
				}
				for (TermId upper: preserved_upper_bounds)
					facts.less_equal.emplace_back(target, upper);
				if (preserved_length)
					facts.less_than_length.Set(target, *preserved_length);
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
							"this term cannot be true for any value allowed by the types and reaching "
							"control-flow facts"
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
			if (instruction.operation == VerificationOperation::LoopInvariant
			    && instruction.operand_count == 1)
			{
				const TermId condition = OperandTerm(function, instruction, 0);
				if (emit)
					Obligation(
						VerificationObligationKind::LoopInvariant,
						instruction.origin,
						ProveCondition(condition, facts),
						"cannot establish loop invariant on every incoming edge"
					);
				RefineTrue(condition, facts);
			}
			if (instruction.operation == VerificationOperation::Call)
				ProcessCall(function, instruction, facts, emit);
		}

		IRProver::TransferResult IRProver::TransferBlock(
			const VerificationFunction& function,
			BlockId                    block_id,
			Facts                      facts,
			bool                       emit
		)
		{
			++m_result.statistics.block_transfers;
			TransferResult result;
			if (!InRange(block_id, function.blocks.size()))
			{
				result.facts = std::move(facts);
				return result;
			}
			const VerificationBlock& block = function.blocks[block_id.value];
			for (InstructionId instruction = block.first_instruction;
			     instruction;
			     instruction = function.instructions[instruction.value].next)
				ProcessInstruction(function, function.instructions[instruction.value], facts, emit);
			result.facts = facts;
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
						"this term cannot be true for any value allowed by the types and reaching "
						"control-flow facts"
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
					edge_facts.intervals.Set(
						condition,
						Interval{true, edge.case_lower, edge.case_upper}
					);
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
			Facts                       entry_facts
		)
		{
			std::vector<BlockInput> inputs(function.blocks.size());
			if (!InRange(function.entry, function.blocks.size()))
				return inputs;
			inputs[function.entry.value].facts = std::move(entry_facts);
			std::queue<BlockId> work;
			std::vector<bool> queued(function.blocks.size(), false);
			work.push(function.entry);
			queued[function.entry.value] = true;
			std::size_t transfers = 0;
			const std::size_t maximum_transfers = std::max<std::size_t>(
				4096,
				function.blocks.size() * 128
			);
			while (!work.empty() && transfers++ < maximum_transfers)
			{
				const BlockId block = work.front();
				work.pop();
				queued[block.value] = false;
				if (!inputs[block.value].facts)
					continue;
				TransferResult transferred = TransferBlock(
					function,
					block,
					*inputs[block.value].facts,
					false
				);
				for (auto& successor: transferred.successors)
				{
					BlockInput& target = inputs[successor.first.value];
					Facts merged;
					if (!target.facts)
						merged = std::move(successor.second);
					// Widen only loop-header/backward-edge inputs.  Widening every
					// repeatedly updated block destroys guard facts on forward edges
					// (for example, index < length before a canonical for increment).
					else if (target.changes >= 8
					         && successor.first.value <= block.value)
						merged = WidenFacts(*target.facts, std::move(successor.second));
					else
						merged = JoinFacts(*target.facts, successor.second);
					if (target.facts && FactsEqual(*target.facts, merged))
						continue;
					target.facts = std::move(merged);
					++target.changes;
					if (!queued[successor.first.value])
					{
						work.push(successor.first);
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
						input.facts = Facts{};
			}
			return inputs;
		}

		void IRProver::AnalyzeFunction(const VerificationFunction& function, bool emit)
		{
			if (!function.entry)
				return;
			++m_result.statistics.functions_analyzed;
			const bool owns_summary = InRange(function.id, m_function_summary_states.size())
			                       && m_function_summary_states[function.id.value] == 0;
			if (owns_summary)
				m_function_summary_states[function.id.value] = 1;
			std::vector<BlockInput> inputs = ComputeBlockInputs(function);
			if (owns_summary)
			{
				m_function_summaries[function.id.value] =
					ComputeFunctionSummary(function, inputs);
				m_function_summary_states[function.id.value] = 2;
			}
			if (!emit)
				return;
			for (std::size_t block = 0; block < inputs.size(); ++block)
				if (inputs[block].facts)
					TransferBlock(
						function,
						BlockId::FromIndex(static_cast<std::uint32_t>(block)),
						*inputs[block].facts,
						true
					);
		}

		VerificationProofResult IRProver::Run()
		{
			m_result.checked   = true;
			m_result.supported = true;
			for (const VerificationFunction& function: m_module.functions)
				AnalyzeFunction(function, true);
			m_result.complete = m_result.supported && m_result.unresolved_count == 0;
			return std::move(m_result);
		}
	}  // namespace

	VerificationProofResult ProveVerificationIR(const VerificationModule& module)
	{
		const std::vector<VerificationIRIssue> issues = VerifyVerificationIR(module);
		if (issues.empty())
			return IRProver(module).Run();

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
		result.supported = issues.empty();
		result.complete  = false;
		return result;
	}
}  // namespace Rhenium
