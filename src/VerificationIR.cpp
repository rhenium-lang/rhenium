#include "VerificationIR.h"

#include "AST.h"
#include "Literals.h"
#include "Semantics.h"
#include "StandardLibrary.h"

#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <functional>
#include <limits>
#include <sstream>
#include <string>
#include <utility>

namespace Rhenium
{
	namespace
	{
		template<typename Id>
		bool InRange(Id id, std::size_t size)
		{
			return id.IsValid() && id.value < size;
		}

		struct SignedMag
		{
			std::uint64_t mag = 0;
			bool          neg = false;
		};

		bool IsBuiltinPureIntrinsicName(std::string_view name)
		{
#define RHN_INTRINSIC(id, iname, category, sig, is_pure, is_unsafe, summary) \
			if ((is_pure) && name == (iname))                                 \
				return true;
#include "BuiltinsCatalog.inc"
			return false;
		}

		bool IsBuiltinTypeConversionName(const std::string& name)
		{
			if (name == "usize" || name == "isize" || name == "bool" || name == "float8"
			    || name == "float16" || name == "float32" || name == "float64"
			    || name == "float128" || name == "c_char" || name == "c_schar"
			    || name == "c_uchar" || name == "c_short" || name == "c_ushort"
			    || name == "c_int" || name == "c_uint" || name == "c_long" || name == "c_ulong"
			    || name == "c_longlong" || name == "c_ulonglong" || name == "c_size_t"
			    || name == "c_ssize_t" || name == "c_ptrdiff_t" || name == "c_intptr_t"
			    || name == "c_uintptr_t" || Type::ParseBuiltinVectorTypeName(name).has_value())
				return true;
			if (name.size() >= 2 && (name[0] == 'u' || name[0] == 'i'))
			{
				bool all_digits = true;
				for (std::size_t i = 1; i < name.size(); ++i)
					if (name[i] < '0' || name[i] > '9')
					{
						all_digits = false;
						break;
					}
				if (all_digits)
					return true;
			}
			return false;
		}

		bool TypeContainsSliceOrPointer(const Type& root, const SemanticModel& model)
		{
			std::unordered_set<std::string> visited;
			auto walk = [&](const auto& self, const Type& t) -> bool
			{
				if (t.kind == Type::Kind::Slice || t.kind == Type::Kind::Pointer)
					return true;
				if ((t.kind == Type::Kind::Array || t.kind == Type::Kind::DynamicArray)
				    && t.element)
					return self(self, *t.element);
				if (t.kind == Type::Kind::Struct)
				{
					if (!visited.insert("S:" + t.name).second)
						return false;
					const auto it = model.structs.find(t.name);
					if (it == model.structs.end())
						return false;
					for (const StructFieldSymbol& f: it->second.fields)
						if (self(self, f.type))
							return true;
					return false;
				}
				if (t.kind == Type::Kind::Union)
				{
					if (!visited.insert("U:" + t.name).second)
						return false;
					const auto it = model.unions.find(t.name);
					if (it == model.unions.end())
						return false;
					for (const UnionVariantSymbol& v: it->second.variants)
						if (self(self, v.type))
							return true;
					return false;
				}
				return false;
			};
			return walk(walk, root);
		}

		bool TypeContainsMutableViewOrPointer(const Type& root, const SemanticModel& model)
		{
			std::unordered_set<std::string> visited;
			auto walk = [&](const auto& self, const Type& t) -> bool
			{
				if (t.kind == Type::Kind::Slice || t.kind == Type::Kind::Pointer)
				{
					if (!t.is_const)
						return true;
					return t.element ? self(self, *t.element) : false;
				}
				if ((t.kind == Type::Kind::Array || t.kind == Type::Kind::DynamicArray)
				    && t.element)
					return self(self, *t.element);
				if (t.kind == Type::Kind::Struct)
				{
					if (!visited.insert("S:" + t.name).second)
						return false;
					const auto it = model.structs.find(t.name);
					if (it == model.structs.end())
						return false;
					for (const StructFieldSymbol& f: it->second.fields)
						if (self(self, f.type))
							return true;
					return false;
				}
				if (t.kind == Type::Kind::Union)
				{
					if (!visited.insert("U:" + t.name).second)
						return false;
					const auto it = model.unions.find(t.name);
					if (it == model.unions.end())
						return false;
					for (const UnionVariantSymbol& v: it->second.variants)
						if (self(self, v.type))
							return true;
					return false;
				}
				return false;
			};
			return walk(walk, root);
		}

		bool TypeContainsMutablePointer(const Type& root, const SemanticModel& model)
		{
			std::unordered_set<std::string> visited;
			auto walk = [&](const auto& self, const Type& t) -> bool
			{
				if (t.kind == Type::Kind::Pointer)
					return !t.is_const || (t.element && self(self, *t.element));
				if ((t.kind == Type::Kind::Slice || t.kind == Type::Kind::Array
				     || t.kind == Type::Kind::DynamicArray)
				    && t.element)
					return self(self, *t.element);
				if (t.kind == Type::Kind::Struct)
				{
					if (!visited.insert("S:" + t.name).second)
						return false;
					const auto it = model.structs.find(t.name);
					if (it == model.structs.end())
						return false;
					for (const StructFieldSymbol& f: it->second.fields)
						if (self(self, f.type))
							return true;
					return false;
				}
				if (t.kind == Type::Kind::Union)
				{
					if (!visited.insert("U:" + t.name).second)
						return false;
					const auto it = model.unions.find(t.name);
					if (it == model.unions.end())
						return false;
					for (const UnionVariantSymbol& v: it->second.variants)
						if (self(self, v.type))
							return true;
					return false;
				}
				return false;
			};
			return walk(walk, root);
		}

		bool TypeHasNestedMutableViewOrPointer(const Type& root, const SemanticModel& model)
		{
			std::unordered_set<std::string> visited;
			auto walk = [&](const auto& self, const Type& t) -> bool
			{
				if (t.kind == Type::Kind::Slice || t.kind == Type::Kind::Pointer)
				{
					if (t.element && TypeContainsMutableViewOrPointer(*t.element, model))
						return true;
					return false;
				}
				if ((t.kind == Type::Kind::Array || t.kind == Type::Kind::DynamicArray)
				    && t.element)
					return self(self, *t.element);
				if (t.kind == Type::Kind::Struct)
				{
					if (!visited.insert("S:" + t.name).second)
						return false;
					const auto it = model.structs.find(t.name);
					if (it == model.structs.end())
						return false;
					for (const StructFieldSymbol& f: it->second.fields)
						if (self(self, f.type))
							return true;
					return false;
				}
				if (t.kind == Type::Kind::Union)
				{
					if (!visited.insert("U:" + t.name).second)
						return false;
					const auto it = model.unions.find(t.name);
					if (it == model.unions.end())
						return false;
					for (const UnionVariantSymbol& v: it->second.variants)
						if (self(self, v.type))
							return true;
					return false;
				}
				return false;
			};
			return walk(walk, root);
		}

		bool SignedMagLess(SignedMag a, SignedMag b)
		{
			if (a.neg != b.neg)
				return a.neg;
			return a.neg ? (a.mag > b.mag) : (a.mag < b.mag);
		}

		struct ConstElementRange
		{
			bool          known   = false;
			std::uint64_t min_mag = 0;
			bool          min_neg = false;
			std::uint64_t max_mag = 0;
			bool          max_neg = false;
		};

		std::optional<SignedMag> EvaluateConstIntegerExpr(
			const Expr*          expr,
			const SemanticModel& model,
			unsigned             depth = 0
		)
		{
			if (!expr || depth > 16)
				return std::nullopt;
			if (const ExpressionInfo* info = model.Get(expr))
			{
				if (info->signed_constant.known)
				{
					const std::int64_t v = info->signed_constant.value;
					if (v < 0)
						return SignedMag{
							static_cast<std::uint64_t>(-(v + 1)) + 1,
							true
						};
					return SignedMag{static_cast<std::uint64_t>(v), false};
				}
				if (info->interval.known && info->interval.lower == info->interval.upper)
					return SignedMag{info->interval.lower, false};
			}
			if (expr->kind == Expr::Kind::Integer)
				return SignedMag{expr->integer_value, false};
			if (expr->kind == Expr::Kind::Unary && expr->text == "-" && expr->first)
			{
				if (auto inner = EvaluateConstIntegerExpr(expr->first.get(), model, depth + 1))
				{
					if (inner->mag == 0)
						return SignedMag{0, false};
					return SignedMag{inner->mag, !inner->neg};
				}
			}
			if (expr->kind == Expr::Kind::Unary && expr->text == "+" && expr->first)
				return EvaluateConstIntegerExpr(expr->first.get(), model, depth + 1);
			if (expr->kind == Expr::Kind::Call && expr->arguments.size() == 1)
			{
				const ExpressionInfo* info = model.Get(expr);
				if (info && info->type.IsConcreteInteger())
					return EvaluateConstIntegerExpr(expr->arguments[0].get(), model, depth + 1);
			}
			return std::nullopt;
		}

		ConstElementRange ComputeConstArrayElementRange(
			const Type&          array_type,
			const Expr*          initializer,
			const SemanticModel& model
		)
		{
			ConstElementRange out;
			if (!initializer || array_type.kind != Type::Kind::Array || array_type.array_length == 0
			    || !array_type.element || !array_type.element->IsConcreteInteger())
				return out;
			bool      have_any = false;
			SignedMag lo{0, false};
			SignedMag hi{0, false};
			auto      include = [&](SignedMag v)
			{
				if (v.mag == 0)
					v.neg = false;
				if (!have_any)
				{
					lo       = v;
					hi       = v;
					have_any = true;
				}
				else
				{
					if (SignedMagLess(v, lo))
						lo = v;
					if (SignedMagLess(hi, v))
						hi = v;
				}
			};
			if (initializer->kind == Expr::Kind::CompoundLiteral)
			{
				if (initializer->initializers.empty())
					return out;
				for (const Expr::InitializerItem& item: initializer->initializers)
				{
					if (!item.field_name.empty() || !item.value)
						return out;
					auto val = EvaluateConstIntegerExpr(item.value.get(), model);
					if (!val)
						return out;
					include(*val);
				}
				if (initializer->initializers.size() < array_type.array_length)
					include(SignedMag{0, false});
			}
			else if (initializer->kind == Expr::Kind::ByteString)
			{
				DecodedByteLiteral decoded = DecodeByteLiteral(initializer->text);
				if (!decoded.valid)
					return out;
				for (std::uint8_t b: decoded.bytes)
					include(SignedMag{static_cast<std::uint64_t>(b), false});
				if (decoded.bytes.size() < array_type.array_length)
					include(SignedMag{0, false});
			}
			else
			{
				return out;
			}
			if (!have_any)
				return out;
			out.known   = true;
			out.min_mag = lo.mag;
			out.min_neg = lo.neg;
			out.max_mag = hi.mag;
			out.max_neg = hi.neg;
			return out;
		}

		// Lowering maps are append-only and short-lived.  A flat open-addressed
		// table keeps their storage contiguous and performs one allocation per
		// growth instead of one allocation for every declaration, symbol, or label.
		template<typename Key, typename Value, typename Hash = std::hash<Key>>
		class FlatMap
		{
		public:
			void Reserve(std::size_t entries)
			{
				if (entries == 0)
					return;
				std::size_t capacity = 16;
				while (entries * 10 >= capacity * 7)
					capacity *= 2;
				if (capacity > m_slots.size())
					Rehash(capacity);
			}

			const Value* Find(const Key& key) const
			{
				if (m_slots.empty())
					return nullptr;
				const std::size_t mask = m_slots.size() - 1;
				std::size_t index = Hash{}(key) & mask;
				for (;;)
				{
					const Slot& slot = m_slots[index];
					if (!slot.occupied)
						return nullptr;
					if (slot.key == key)
						return &slot.value;
					index = (index + 1) & mask;
				}
			}

			void Insert(const Key& key, const Value& value)
			{
				if (m_slots.empty() || (m_size + 1) * 10 >= m_slots.size() * 7)
					Rehash(m_slots.empty() ? 16 : m_slots.size() * 2);
				InsertWithoutGrowth(key, value);
			}

		private:
			struct Slot
			{
				Key   key{};
				Value value{};
				bool  occupied = false;
			};

			void InsertWithoutGrowth(const Key& key, const Value& value)
			{
				const std::size_t mask = m_slots.size() - 1;
				std::size_t index = Hash{}(key) & mask;
				while (m_slots[index].occupied && !(m_slots[index].key == key))
					index = (index + 1) & mask;
				Slot& slot = m_slots[index];
				if (!slot.occupied)
				{
					slot.occupied = true;
					slot.key      = key;
					++m_size;
				}
				slot.value = value;
			}

			void Rehash(std::size_t capacity)
			{
				std::vector<Slot> old;
				old.swap(m_slots);
				m_slots.resize(capacity);
				m_size = 0;
				for (const Slot& slot: old)
					if (slot.occupied)
						InsertWithoutGrowth(slot.key, slot.value);
			}

			std::vector<Slot> m_slots;
			std::size_t       m_size = 0;
		};

		VerificationTypeKind LowerTypeKind(Type::Kind kind)
		{
			switch (kind)
			{
				case Type::Kind::Error: return VerificationTypeKind::Error;
				case Type::Kind::UntypedInteger: return VerificationTypeKind::UntypedInteger;
				case Type::Kind::UntypedFloat: return VerificationTypeKind::UntypedFloat;
				case Type::Kind::Null: return VerificationTypeKind::Pointer;
				case Type::Kind::Void: return VerificationTypeKind::Void;
				case Type::Kind::Bool: return VerificationTypeKind::Bool;
				case Type::Kind::Integer: return VerificationTypeKind::Integer;
				case Type::Kind::Float: return VerificationTypeKind::Float;
				case Type::Kind::Vector: return VerificationTypeKind::Vector;
				case Type::Kind::VectorMask: return VerificationTypeKind::VectorMask;
				case Type::Kind::Array: return VerificationTypeKind::Array;
				case Type::Kind::DynamicArray: return VerificationTypeKind::DynamicArray;
				case Type::Kind::Slice: return VerificationTypeKind::Slice;
				case Type::Kind::Pointer: return VerificationTypeKind::Pointer;
				case Type::Kind::Enum: return VerificationTypeKind::Enum;
				case Type::Kind::Struct: return VerificationTypeKind::Struct;
				case Type::Kind::Union: return VerificationTypeKind::Union;
			}
			return VerificationTypeKind::Error;
		}

		bool ProducesValue(VerificationOperation operation)
		{
			switch (operation)
			{
				case VerificationOperation::Invalid:
				case VerificationOperation::Store:
				case VerificationOperation::WideStore:
				case VerificationOperation::VectorStore:
				case VerificationOperation::Prefetch:
				case VerificationOperation::Assume:
				case VerificationOperation::Assert:
				case VerificationOperation::EnsuresCheck:
				case VerificationOperation::EnsuresClause:
				case VerificationOperation::TerminationCheck:
				case VerificationOperation::LoopInvariant:
				case VerificationOperation::StructInvariant:
				case VerificationOperation::RefinementCheck:
				case VerificationOperation::LemmaCall:
				case VerificationOperation::Discard: return false;
				default: return true;
			}
		}

		bool IsCheckedOperation(VerificationOperation operation)
		{
			return operation == VerificationOperation::CheckedNegate
			    || operation == VerificationOperation::CheckedAdd
			    || operation == VerificationOperation::CheckedSubtract
			    || operation == VerificationOperation::CheckedMultiply
			    || operation == VerificationOperation::CheckedShiftLeft;
		}

		bool IsWrappingOperation(VerificationOperation operation)
		{
			return operation == VerificationOperation::WrappingNegate
			    || operation == VerificationOperation::WrappingAdd
			    || operation == VerificationOperation::WrappingSubtract
			    || operation == VerificationOperation::WrappingMultiply
			    || operation == VerificationOperation::WrappingShiftLeft;
		}

		VerificationOperation FloatingBinaryOperation(std::string_view operation)
		{
			if (operation == "+")
				return VerificationOperation::FloatingAdd;
			if (operation == "-")
				return VerificationOperation::FloatingSubtract;
			if (operation == "*")
				return VerificationOperation::FloatingMultiply;
			if (operation == "/")
				return VerificationOperation::FloatingDivide;
			if (operation == "==")
				return VerificationOperation::FloatingEqual;
			if (operation == "!=")
				return VerificationOperation::FloatingNotEqual;
			if (operation == "<")
				return VerificationOperation::FloatingLess;
			if (operation == "<=")
				return VerificationOperation::FloatingLessEqual;
			if (operation == ">")
				return VerificationOperation::FloatingGreater;
			if (operation == ">=")
				return VerificationOperation::FloatingGreaterEqual;
			return VerificationOperation::Invalid;
		}

		const char* OperationName(VerificationOperation operation)
		{
			switch (operation)
			{
				case VerificationOperation::Invalid: return "invalid";
				case VerificationOperation::Parameter: return "parameter";
				case VerificationOperation::IntegerConstant: return "integer.constant";
				case VerificationOperation::FloatConstant: return "float.constant";
				case VerificationOperation::BoolConstant: return "bool.constant";
				case VerificationOperation::NullConstant: return "null.constant";
				case VerificationOperation::ByteStringConstant: return "bytes.constant";
				case VerificationOperation::StringConstant: return "string.constant";
				case VerificationOperation::Load: return "load";
				case VerificationOperation::Store: return "store";
				case VerificationOperation::AllocateAutomatic: return "automatic.allocate";
				case VerificationOperation::AllocationFailed: return "allocation.failed";
				case VerificationOperation::Length: return "length";
				case VerificationOperation::Index: return "index";
				case VerificationOperation::SubSlice: return "subslice";
				case VerificationOperation::BitExtract: return "bit.extract";
				case VerificationOperation::Member: return "member";
				case VerificationOperation::Convert: return "convert";
				case VerificationOperation::FloatingConvert: return "float.convert";
				case VerificationOperation::FloatToInt: return "float.to_int";
				case VerificationOperation::FloatingIsFinite: return "float.is_finite";
				case VerificationOperation::FloatingTrunc: return "float.trunc";
				case VerificationOperation::FloatingFloor: return "float.floor";
				case VerificationOperation::FloatingCeil: return "float.ceil";
				case VerificationOperation::FloatingRound: return "float.round";
				case VerificationOperation::RawPointer: return "raw_pointer";
				case VerificationOperation::WideLoad: return "wide.load";
				case VerificationOperation::WideStore: return "wide.store";
				case VerificationOperation::CountTrailingZeros: return "bit.ctz";
				case VerificationOperation::CountLeadingZeros: return "bit.clz";
				case VerificationOperation::PopCount: return "bit.popcnt";
				case VerificationOperation::ByteSwap: return "bit.bswap";
				case VerificationOperation::BitReverse: return "bit.reverse";
				case VerificationOperation::RotateLeft: return "bit.rotl";
				case VerificationOperation::RotateRight: return "bit.rotr";
				case VerificationOperation::BitExtractBits: return "bit.pext";
				case VerificationOperation::BitDeposit: return "bit.pdep";
				case VerificationOperation::CarrylessMul: return "bit.clmul";
				case VerificationOperation::AddWithCarry: return "arith.addc";
				case VerificationOperation::SubWithBorrow: return "arith.subb";
				case VerificationOperation::MulWide: return "arith.mul_wide";
				case VerificationOperation::MulHigh: return "arith.mul_high";
				case VerificationOperation::ConstantTimeSelect: return "ct.select";
				case VerificationOperation::Prefetch: return "mem.prefetch";
				case VerificationOperation::CpuHas: return "cpu.has";
				case VerificationOperation::Declassify: return "secret.declassify";
				case VerificationOperation::SimdMismatch16: return "simd.mismatch16";
				case VerificationOperation::SimdMismatch32: return "simd.mismatch32";
				case VerificationOperation::VectorSplat: return "vec.splat";
				case VerificationOperation::VectorConstruct: return "vec.construct";
				case VerificationOperation::VectorExtract: return "vec.extract";
				case VerificationOperation::VectorInsert: return "vec.insert";
				case VerificationOperation::VectorLoad: return "vec.load";
				case VerificationOperation::VectorStore: return "vec.store";
				case VerificationOperation::VectorSaturatingAdd: return "vec.add_sat";
				case VerificationOperation::VectorSaturatingSub: return "vec.sub_sat";
				case VerificationOperation::VectorMin: return "vec.min";
				case VerificationOperation::VectorMax: return "vec.max";
				case VerificationOperation::VectorAbs: return "vec.abs";
				case VerificationOperation::VectorAbsDiff: return "vec.abs_diff";
				case VerificationOperation::VectorAvg: return "vec.avg";
				case VerificationOperation::VectorFma: return "vec.fma";
				case VerificationOperation::VectorCast: return "vec.cast";
				case VerificationOperation::VectorWidenLo: return "vec.widen_lo";
				case VerificationOperation::VectorWidenHi: return "vec.widen_hi";
				case VerificationOperation::VectorNarrowSat: return "vec.narrow_sat";
				case VerificationOperation::VectorNarrowTrunc: return "vec.narrow_trunc";
				case VerificationOperation::VectorBitcast: return "vec.bitcast";
				case VerificationOperation::VectorSelect: return "vec.select";
				case VerificationOperation::VectorMoveMask: return "vec.movemask";
				case VerificationOperation::VectorAny: return "vec.any";
				case VerificationOperation::VectorAll: return "vec.all";
				case VerificationOperation::VectorMaskFirst: return "vec.mask_first";
				case VerificationOperation::VectorMaskFromBits: return "vec.mask_from_bits";
				case VerificationOperation::VectorShuffle: return "vec.shuffle";
				case VerificationOperation::VectorTableLookup: return "vec.pshufb";
				case VerificationOperation::VectorZipLo: return "vec.zip_lo";
				case VerificationOperation::VectorZipHi: return "vec.zip_hi";
				case VerificationOperation::VectorUnzipLo: return "vec.unzip_lo";
				case VerificationOperation::VectorUnzipHi: return "vec.unzip_hi";
				case VerificationOperation::VectorShiftLanesLeft: return "vec.shift_lanes_left";
				case VerificationOperation::VectorShiftLanesRight: return "vec.shift_lanes_right";
				case VerificationOperation::VectorHorizontalSum: return "vec.hsum";
				case VerificationOperation::VectorHorizontalSumWide: return "vec.hsum_wide";
				case VerificationOperation::VectorHorizontalMin: return "vec.hmin";
				case VerificationOperation::VectorHorizontalMax: return "vec.hmax";
				case VerificationOperation::VectorSad: return "vec.sad";
				case VerificationOperation::VectorDot: return "vec.dot";
				case VerificationOperation::FloatingNegate: return "float.negate";
				case VerificationOperation::FloatingAdd: return "float.add";
				case VerificationOperation::FloatingSubtract: return "float.subtract";
				case VerificationOperation::FloatingMultiply: return "float.multiply";
				case VerificationOperation::FloatingDivide: return "float.divide";
				case VerificationOperation::FloatingEqual: return "float.equal";
				case VerificationOperation::FloatingNotEqual: return "float.not_equal";
				case VerificationOperation::FloatingLess: return "float.less";
				case VerificationOperation::FloatingLessEqual: return "float.less_equal";
				case VerificationOperation::FloatingGreater: return "float.greater";
				case VerificationOperation::FloatingGreaterEqual: return "float.greater_equal";
				case VerificationOperation::LogicalNot: return "logical.not";
				case VerificationOperation::BitNot: return "bit.not";
				case VerificationOperation::CheckedNegate: return "checked.negate";
				case VerificationOperation::WrappingNegate: return "wrapping.negate";
				case VerificationOperation::CheckedAdd: return "checked.add";
				case VerificationOperation::WrappingAdd: return "wrapping.add";
				case VerificationOperation::CheckedSubtract: return "checked.subtract";
				case VerificationOperation::WrappingSubtract: return "wrapping.subtract";
				case VerificationOperation::CheckedMultiply: return "checked.multiply";
				case VerificationOperation::WrappingMultiply: return "wrapping.multiply";
				case VerificationOperation::Divide: return "divide";
				case VerificationOperation::Remainder: return "remainder";
				case VerificationOperation::BitAnd: return "bit.and";
				case VerificationOperation::BitOr: return "bit.or";
				case VerificationOperation::BitXor: return "bit.xor";
				case VerificationOperation::CheckedShiftLeft: return "checked.shift_left";
				case VerificationOperation::WrappingShiftLeft: return "wrapping.shift_left";
				case VerificationOperation::ShiftRight: return "shift_right";
				case VerificationOperation::Equal: return "equal";
				case VerificationOperation::NotEqual: return "not_equal";
				case VerificationOperation::Less: return "less";
				case VerificationOperation::LessEqual: return "less_equal";
				case VerificationOperation::Greater: return "greater";
				case VerificationOperation::GreaterEqual: return "greater_equal";
				case VerificationOperation::SpecCall: return "spec.call";
				case VerificationOperation::LemmaCall: return "lemma.call";
				case VerificationOperation::Forall: return "spec.forall";
				case VerificationOperation::Call: return "call";
				case VerificationOperation::Phi: return "phi";
				case VerificationOperation::Assume: return "assume";
				case VerificationOperation::Assert: return "assert";
				case VerificationOperation::EnsuresCheck: return "ensures.check";
				case VerificationOperation::ReturnResult: return "return.result";
				case VerificationOperation::EnsuresClause: return "ensures.clause";
				case VerificationOperation::TerminationCheck: return "termination.check";
				case VerificationOperation::LoopInvariant: return "loop.invariant";
				case VerificationOperation::RangeHasNext: return "range.has_next";
				case VerificationOperation::RangeElement: return "range.element";
				case VerificationOperation::LookupTable: return "lookup_table";
				case VerificationOperation::ConstructAggregate: return "aggregate.construct";
				case VerificationOperation::ConstructUnion: return "union.construct";
				case VerificationOperation::UnionTag: return "union.tag";
				case VerificationOperation::UnionPayload: return "union.payload";
				case VerificationOperation::StructInvariant: return "struct.invariant";
				case VerificationOperation::RefinementCheck: return "refinement.check";
				case VerificationOperation::Discard: return "discard";
			}
			return "invalid";
		}

		const char* EdgeName(VerificationEdgeKind kind)
		{
			switch (kind)
			{
				case VerificationEdgeKind::Normal: return "normal";
				case VerificationEdgeKind::True: return "true";
				case VerificationEdgeKind::False: return "false";
				case VerificationEdgeKind::Case: return "case";
				case VerificationEdgeKind::Default: return "default";
				case VerificationEdgeKind::Break: return "break";
				case VerificationEdgeKind::Continue: return "continue";
				case VerificationEdgeKind::Goto: return "goto";
			}
			return "normal";
		}

		const char* InvariantRoleName(VerificationInvariantRole role)
		{
			switch (role)
			{
				case VerificationInvariantRole::None: return "none";
				case VerificationInvariantRole::Assume: return "assume";
				case VerificationInvariantRole::Entry: return "entry";
				case VerificationInvariantRole::BackEdge: return "back-edge";
				case VerificationInvariantRole::ContinueEdge: return "continue-edge";
				case VerificationInvariantRole::StructCheck: return "struct-check";
				case VerificationInvariantRole::RefinementCheck: return "refinement-check";
			}
			return "invalid";
		}

		struct TypeKey
		{
			VerificationTypeKind kind;
			VerificationTypeId   element;
			VerificationStringId name;
			std::uint64_t         array_length;
			std::uint64_t         byte_size;
			std::uint32_t         bit_width;
			bool                  is_signed;
			bool                  is_const;
			bool                  is_secret;

			bool operator==(const TypeKey& other) const
			{
				return kind == other.kind && element == other.element && name == other.name
				    && array_length == other.array_length && byte_size == other.byte_size
				    && bit_width == other.bit_width && is_signed == other.is_signed
				    && is_const == other.is_const && is_secret == other.is_secret;
			}
		};

		struct TypeKeyHash
		{
			std::size_t operator()(const TypeKey& key) const
			{
				std::size_t value = static_cast<std::size_t>(key.kind);
				auto mix = [&](std::uint64_t part)
				{
					value ^= static_cast<std::size_t>(part) + 0x9e3779b97f4a7c15ull
					       + (value << 6) + (value >> 2);
				};
				mix(key.element.value);
				mix(key.name.value);
				mix(key.array_length);
				mix(key.byte_size);
				mix(key.bit_width);
				mix(key.is_signed);
				mix(key.is_const);
				mix(key.is_secret);
				return value;
			}
		};

		class ModuleBuilder;

		class FunctionBuilder
		{
		public:
			FunctionBuilder(
				ModuleBuilder&        owner,
				const SemanticModel&  model,
				const FunctionDecl&   declaration,
				VerificationFunction& function,
				std::string           symbol_key = {}
			);
			FunctionBuilder(
				ModuleBuilder&        owner,
				const SemanticModel&  model,
				const GlobalDecl&     declaration,
				VerificationFunction& function,
				std::string           symbol_key = {}
			);

			void Build();

		private:
			struct LoopTargets
			{
				BlockId                                   break_target;
				BlockId                                   continue_target;
				const std::vector<std::unique_ptr<Expr>>* invariants = nullptr;
				const Expr*                               decreases  = nullptr;
				PlaceId                                   decreases_place;
				bool                                      check_invariant_on_continue = false;
				bool                                      check_decreases_on_continue = false;
				std::size_t                               defer_scope_depth           = 0;
			};

			struct DeferEntry
			{
				const Stmt*   body               = nullptr;
				std::size_t   declaration_offset = 0;
				std::uint32_t wrapping_depth     = 0;
				std::uint32_t unsafe_depth       = 0;
			};

			struct DeferScope
			{
				SourceSpan              span;
				std::vector<DeferEntry> entries;
			};

			class LoopStack
			{
			public:
				bool empty() const { return m_size == 0; }
				LoopTargets& back()
				{
					return m_size <= m_inline.size() ? m_inline[m_size - 1]
					                                 : m_overflow.back();
				}
				void push_back(const LoopTargets& targets)
				{
					if (m_size < m_inline.size())
						m_inline[m_size] = targets;
					else
						m_overflow.push_back(targets);
					++m_size;
				}
				void pop_back()
				{
					if (m_size > m_inline.size())
						m_overflow.pop_back();
					--m_size;
				}

			private:
				std::array<LoopTargets, 8> m_inline{};
				std::vector<LoopTargets>   m_overflow;
				std::size_t                m_size = 0;
			};

			OriginId NewOrigin(const SourceSpan& span, OriginKind kind, OriginId parent);
			BlockId  NewBlock(std::string_view prefix, OriginId origin);
			void     SetCurrent(BlockId block) { m_current = block; }
			void     EnsureCurrent(OriginId origin);
			bool     HasCurrent() const { return InRange(m_current, m_function.blocks.size()); }
			InstructionId Emit(
				VerificationOperation operation,
				VerificationTypeId    type,
				OriginId              origin,
				const ValueId*         operands = nullptr,
				std::size_t            operand_count = 0
			);
			ValueId EmitValue(
				VerificationOperation operation,
				VerificationTypeId    type,
				OriginId              origin,
				const ValueId*         operands = nullptr,
				std::size_t            operand_count = 0
			);
			ValueId EmitPhi(
				VerificationTypeId                    type,
				OriginId                              origin,
				const VerificationPhiInput*           inputs,
				std::size_t                           input_count
			);
			void AddEffect(InstructionId instruction, const VerificationEffect& effect);
			void EmitInvariant(
				const Expr&                 invariant,
				VerificationInvariantRole role,
				OriginId                    edge_origin
			);
			void EmitInvariants(
				const std::vector<std::unique_ptr<Expr>>& invariants,
				VerificationInvariantRole                 role,
				OriginId                                  edge_origin
			);
			void CollectDecreasesVariables(
				const Expr*               expression,
				std::vector<const void*>& symbols
			) const;
			PlaceId EmitDecreasesEntry(const Expr& measure, OriginId origin);
			void EmitDecreasesCheck(const Expr& measure, PlaceId entry_place, OriginId origin);
			void TerminateJump(BlockId target, VerificationEdgeKind kind, OriginId origin);
			void TerminateBranch(
				ValueId condition,
				BlockId if_true,
				BlockId if_false,
				OriginId origin,
				bool diagnose_impossible = false
			);
			void TerminateSwitch(
				ValueId       subject,
				std::uint32_t first_edge,
				OriginId      origin
			);
			void TerminateReturn(ValueId value, OriginId origin);
			void TerminateUnreachable(OriginId origin);

			VerificationTypeId TypeFor(const Type& type);
			VerificationTypeId TypeFor(const Expr& expression);
			VerificationTypeId TypeFor(const Stmt& statement);
			VerificationStringId String(std::string_view text);
			FunctionId FunctionFor(const FunctionDecl* declaration) const;
			SymbolId EnsureSymbol(
				const void*             identity,
				std::string_view        name,
				const Type&             type,
				VerificationSymbolKind kind,
				OriginId                origin,
				bool                    is_mutable,
				bool                    noalias = false,
				bool                    out = false
			);
			SymbolId SymbolForExpression(const Expr& expression, OriginId origin);
			bool     IsDirectPlaceChain(const Expr& expression) const;
			void     CreateStructFieldPlaces(
				SymbolId    symbol,
				PlaceId     parent_place,
				RegionId    parent_region,
				const Type& type,
				OriginId    origin,
				bool        parent_mutable
			);
			void     CreateUnionSubPlaces(
				SymbolId    symbol,
				PlaceId     parent_place,
				RegionId    parent_region,
				const Type& type,
				OriginId    origin,
				bool        parent_mutable
			);
			PlaceId  FieldPlace(PlaceId parent, std::uint32_t field_index) const;
			PlaceId  PlaceForExpression(const Expr& expression, OriginId origin);
			RegionId RegionForExpression(const Expr& expression, OriginId origin);
			RegionId TargetWriteRegion(const Expr& expression, OriginId origin);
			bool     ConditionMayHaveSideEffects(const Expr* expression) const;
			RegionId UnknownRegion(OriginId origin);
			ValueId  LoadExpressionPlace(const Expr& expression, OriginId origin);
			ValueId  LowerConstantStructExpr(
				const Type& type,
				const Expr& expr,
				OriginId    origin,
				unsigned    depth = 0
			);
			ValueId  LowerGlobalStructConstant(
				const GlobalSymbol& global,
				OriginId            origin,
				unsigned            depth = 0
			);
			void     StoreStructPlace(
				const Type& type,
				PlaceId     target_place,
				ValueId     source_value,
				const Expr* source_expr,
				OriginId    origin
			);
			void     StoreUnionPlace(
				const Type& type,
				PlaceId     target_place,
				ValueId     source_value,
				const Expr* source_expr,
				PlaceId     explicit_source_place,
				OriginId    origin
			);
			void     CopyAggregatePlace(
				const Type& type,
				PlaceId     dst_place,
				PlaceId     src_place,
				OriginId    origin
			);
			void     EmitStructInvariantsForValues(
				const StructSymbol&         structure,
				const std::vector<ValueId>& field_values,
				VerificationInvariantRole   role,
				OriginId                    origin
			);
			void     EmitStructInvariantsForPlace(
				const Type&               type,
				PlaceId                   place,
				VerificationInvariantRole role,
				OriginId                  origin,
				bool                      recursive
			);
			void     EmitRefinementForValue(
				const Type&               type,
				ValueId                   value,
				VerificationInvariantRole role,
				OriginId                  origin
			);
			void     EmitEnclosingStructInvariantChecks(const Expr& target, OriginId origin);
			void     AddRecursivePlaceWriteEffects(
				InstructionId instruction,
				PlaceId       place,
				RegionId      region
			);
			void      RegisterParameters();
			bool      FunctionUsesOldOrEnsures() const;
			void      RegisterEntrySnapshots();
			void      EmitEnsuresChecks(ValueId return_value, OriginId origin);
			void      EmitEnsuresContractBlock();
			void      RegisterLabels(const Stmt* statement);
			void      LowerStatement(const Stmt& statement, OriginId parent);
			ValueId   LowerExpression(const Expr& expression, OriginId parent);
			ValueId   LowerCondition(const Expr& expression, OriginId parent);
			ValueId   LowerShortCircuit(const Expr& expression, OriginId origin);
			ValueId   LowerConditional(const Expr& expression, OriginId origin);
			ValueId   LowerCall(const Expr& expression, OriginId origin);
			VerificationOperation UnaryOperation(const Expr& expression) const;
			VerificationOperation BinaryOperation(const Expr& expression) const;
			void AddCallEffects(
				InstructionId        instruction,
				const Expr&          expression,
				const FunctionSymbol* callee,
				OriginId             origin
			);
			void EmitDefersToDepth(std::size_t depth, OriginId origin);
			void EmitGotoDefers(std::size_t target_offset, OriginId origin);

			ModuleBuilder&                  m_owner;
			const SemanticModel&            m_model;
			const FunctionDecl*             m_declaration = nullptr;
			const GlobalDecl*               m_global      = nullptr;
			std::string                     m_symbol_key;
			VerificationFunction&           m_function;
			BlockId                         m_current;
			OriginId                        m_function_origin;
			std::uint32_t                   m_block_counter  = 0;
			std::uint32_t                   m_wrapping_depth = 0;
			std::uint32_t                   m_unsafe_depth   = 0;
			std::vector<PlaceId>            m_address_taken_places;
			std::unordered_set<const void*> m_ast_address_taken_symbols;
			std::uint32_t                   m_condition_depth = 0;
			RegionId                       m_unknown_region;
			FlatMap<const void*, SymbolId>                m_symbols;
			FlatMap<std::uint64_t, PlaceId>               m_field_places;
			FlatMap<std::uint32_t, PlaceId>               m_entry_snapshots;
			FlatMap<const Stmt*, BlockId>                 m_labels;
			std::vector<std::pair<const void*, ValueId>>  m_invariant_bindings;
			std::vector<DeferScope>                       m_defer_scopes;
			LoopStack                                     m_loops;
			bool                                          m_in_old          = false;
			bool                                          m_in_ensures_body = false;
			ValueId                                       m_ensures_result_value;
			PlaceId                                       m_fn_decreases_place;
		};

		class ModuleBuilder
		{
		public:
			void RefineOutStructCallEffects(const SemanticModel& model)
			{
				VerificationModule& module = m_result.module;
				const std::size_t   fn_count = module.functions.size();

				struct ParamMeta
				{
					PlaceId       place;
					RegionId      region;
					bool          is_out        = false;
					bool          is_out_struct = false;
					std::uint32_t field_count   = 0;
				};
				struct FnMeta
				{
					bool                   defined = false;
					std::vector<ParamMeta> params;
					std::vector<bool>      exact;
					std::vector<std::uint64_t> mask;
				};

				std::vector<FnMeta> metas(fn_count);

				auto top_level_field_of = [](const VerificationFunction& fn,
				                             PlaceId                     place,
				                             PlaceId                     root_place) -> int
				{
					if (!place || !root_place || !InRange(place, fn.places.size()))
						return -2;
					if (place == root_place)
						return -1;
					PlaceId  cur   = place;
					unsigned depth = 0;
					while (cur && InRange(cur, fn.places.size()) && depth++ < 64)
					{
						const VerificationPlace& vp = fn.places[cur.value];
						if (vp.parent == root_place)
							return vp.field_index < 64 ? static_cast<int>(vp.field_index) : -1;
						cur = vp.parent;
					}
					return -2;
				};

				auto operand_place = [](const VerificationFunction& fn, ValueId val) -> PlaceId
				{
					if (!val || !InRange(val, fn.values.size()))
						return PlaceId::Invalid();
					const InstructionId def_id = fn.values[val.value].definition;
					if (!def_id || !InRange(def_id, fn.instructions.size()))
						return PlaceId::Invalid();
					const VerificationInstruction& def = fn.instructions[def_id.value];
					if (def.place)
						return def.place;
					return PlaceId::Invalid();
				};

				// Step A: initialize per-function parameter metadata & initial masks.
				for (std::size_t fi = 0; fi < fn_count; ++fi)
				{
					const VerificationFunction& fn = module.functions[fi];
					FnMeta&                     fm = metas[fi];
					fm.defined = !fn.blocks.empty() && !fn.is_extern && !fn.is_global_initializer;

					const std::string fn_name(module.String(fn.name));
					const auto        sym_it = model.functions.find(fn_name);

					for (const VerificationSymbol& vs: fn.symbols)
					{
						if (vs.kind != VerificationSymbolKind::Parameter)
							continue;
						ParamMeta pm;
						pm.place  = vs.place;
						pm.region = InRange(vs.place, fn.places.size())
						              ? fn.places[vs.place.value].region
						              : RegionId::Invalid();
						pm.is_out = vs.out;
						if (vs.out && InRange(vs.type, module.types.size())
						    && module.types[vs.type.value].kind == VerificationTypeKind::Struct)
						{
							pm.is_out_struct = true;
							std::uint32_t max_fields = 0;
							for (const VerificationPlace& vp: fn.places)
								if (vp.parent == vs.place)
									++max_fields;
							pm.field_count = max_fields;
						}
						fm.params.push_back(pm);
					}

					// For imported functions without lowered bodies, pull param count/masks
					// from `SemanticModel` (populated from `.rhi` interfaces).
					if (fm.params.empty() && sym_it != model.functions.end())
					{
						for (const ParameterSymbol& ps: sym_it->second.parameters)
						{
							ParamMeta pm;
							pm.is_out = ps.out;
							pm.is_out_struct =
								ps.out && ps.type.kind == Type::Kind::Struct;
							fm.params.push_back(pm);
						}
					}

					const std::size_t pcount = fm.params.size();
					fm.exact.assign(pcount, false);
					fm.mask.assign(pcount, ~std::uint64_t{0});

					for (std::size_t pi = 0; pi < pcount; ++pi)
					{
						if (!fm.params[pi].is_out_struct)
							continue;
						if (fm.defined)
						{
							if (fm.params[pi].field_count <= 64)
							{
								fm.exact[pi] = true;
								fm.mask[pi]  = 0;
							}
						}
						else if (sym_it != model.functions.end()
						         && pi < sym_it->second.parameters.size()
						         && sym_it->second.parameters[pi].out_fields_known)
						{
							fm.exact[pi] = true;
							fm.mask[pi]  = sym_it->second.parameters[pi].out_written_field_mask;
						}
					}
				}

				// Step B: fixed-point propagation of written top-level struct fields.
				bool changed = true;
				for (std::size_t iter = 0; iter < 64 && changed; ++iter)
				{
					changed = false;
					for (std::size_t fi = 0; fi < fn_count; ++fi)
					{
						const VerificationFunction& fn = module.functions[fi];
						FnMeta&                     fm = metas[fi];
						if (!fm.defined)
							continue;

						bool any_out_struct = false;
						for (std::size_t pi = 0; pi < fm.params.size(); ++pi)
							if (fm.params[pi].is_out_struct && fm.exact[pi])
								any_out_struct = true;
						if (!any_out_struct)
							continue;

						auto mark_all = [&](std::size_t pi)
						{
							if (fm.exact[pi] || fm.mask[pi] != ~std::uint64_t{0})
							{
								fm.exact[pi] = false;
								fm.mask[pi]  = ~std::uint64_t{0};
								changed      = true;
							}
						};
						auto mark_mask = [&](std::size_t pi, std::uint64_t bits)
						{
							if (fm.exact[pi] && (fm.mask[pi] | bits) != fm.mask[pi])
							{
								fm.mask[pi] |= bits;
								changed = true;
							}
						};

						for (const VerificationInstruction& inst: fn.instructions)
						{
							if (inst.operation == VerificationOperation::Store)
							{
								// Skip the entry-block Parameter->Store initialization.
								if (inst.operand_count == 1
								    && inst.first_operand < fn.operands.size())
								{
									const ValueId src_val = fn.operands[inst.first_operand];
									if (src_val && InRange(src_val, fn.values.size()))
									{
										const InstructionId def_id =
											fn.values[src_val.value].definition;
										if (def_id && InRange(def_id, fn.instructions.size())
										    && fn.instructions[def_id.value].operation
										           == VerificationOperation::Parameter)
											continue;
									}
								}
								for (std::size_t pi = 0; pi < fm.params.size(); ++pi)
								{
									if (!fm.params[pi].is_out_struct || !fm.exact[pi])
										continue;
									const int f = top_level_field_of(
										fn,
										inst.place,
										fm.params[pi].place
									);
									if (f == -1)
										mark_all(pi);
									else if (f >= 0)
										mark_mask(pi, std::uint64_t{1} << f);
								}
							}
							else if (inst.operation == VerificationOperation::RawPointer)
							{
								for (std::size_t pi = 0; pi < fm.params.size(); ++pi)
								{
									if (!fm.params[pi].is_out_struct || !fm.exact[pi])
										continue;
									if (top_level_field_of(fn, inst.place, fm.params[pi].place)
									    != -2)
										mark_all(pi);
									for (std::uint32_t oi = 0; oi < inst.operand_count; ++oi)
									{
										const PlaceId op_p = operand_place(
											fn,
											fn.operands[inst.first_operand + oi]
										);
										if (top_level_field_of(fn, op_p, fm.params[pi].place) != -2)
											mark_all(pi);
									}
								}
							}
							else if (inst.operation == VerificationOperation::Call)
							{
								const bool has_callee = InRange(inst.callee, fn_count);
								// Identify caller `out` struct params forwarded wholesale as `out`
								// arguments to `callee` so we use `callee`'s exact field mask
								// instead of the conservative pre-refined WritePlace effects.
								std::vector<bool> handled_by_exact_forward(fm.params.size(), false);
								if (has_callee)
								{
									const FnMeta& cm = metas[inst.callee.value];
									const std::size_t argc =
										std::min<std::size_t>(inst.operand_count, cm.params.size());
									for (std::size_t ci = 0; ci < argc; ++ci)
									{
										if (!cm.params[ci].is_out)
											continue;
										const PlaceId arg_p = operand_place(
											fn,
											fn.operands[inst.first_operand + ci]
										);
										if (!arg_p)
											continue;
										for (std::size_t pi = 0; pi < fm.params.size(); ++pi)
										{
											if (!fm.params[pi].is_out_struct || !fm.exact[pi])
												continue;
											const int f = top_level_field_of(
												fn,
												arg_p,
												fm.params[pi].place
											);
											if (f == -1)
											{
												if (cm.params[ci].is_out_struct && cm.exact[ci])
												{
													mark_mask(pi, cm.mask[ci]);
													handled_by_exact_forward[pi] = true;
												}
												else
													mark_all(pi);
											}
											else if (f >= 0)
											{
												mark_mask(pi, std::uint64_t{1} << f);
											}
										}
									}
								}
								for (std::uint32_t ei = inst.first_effect;
								     ei < inst.first_effect + inst.effect_count;
								     ++ei)
								{
									const VerificationEffect& ef = fn.effects[ei];
									if (ef.kind == VerificationEffectKind::UnknownWrite)
									{
										for (std::size_t pi = 0; pi < fm.params.size(); ++pi)
											if (fm.params[pi].is_out_struct && fm.exact[pi])
												mark_all(pi);
									}
									else if (ef.kind == VerificationEffectKind::WritePlace)
									{
										for (std::size_t pi = 0; pi < fm.params.size(); ++pi)
										{
											if (!fm.params[pi].is_out_struct || !fm.exact[pi]
											    || handled_by_exact_forward[pi])
												continue;
											const int f = top_level_field_of(
												fn,
												ef.place,
												fm.params[pi].place
											);
											if (f == -1)
												mark_all(pi);
											else if (f >= 0)
												mark_mask(pi, std::uint64_t{1} << f);
										}
									}
									else if (ef.kind == VerificationEffectKind::WriteRegion)
									{
										for (std::size_t pi = 0; pi < fm.params.size(); ++pi)
										{
											if (!fm.params[pi].is_out_struct || !fm.exact[pi]
											    || handled_by_exact_forward[pi])
												continue;
											const int f = top_level_field_of(
												fn,
												ef.place,
												fm.params[pi].place
											);
											if (f >= 0)
												mark_mask(pi, std::uint64_t{1} << f);
											else if (ef.region == fm.params[pi].region)
												mark_all(pi);
										}
									}
								}
							}
						}
					}
				}

				// Step C: persist converged masks on every `VerificationFunction`.
				for (std::size_t fi = 0; fi < fn_count; ++fi)
				{
					module.functions[fi].out_param_fields_known  = metas[fi].exact;
					module.functions[fi].out_param_written_masks = metas[fi].mask;
				}

				// Step D: refine `Call` `WritePlace` effects to keep only written fields.
				for (std::size_t fi = 0; fi < fn_count; ++fi)
				{
					VerificationFunction& fn = module.functions[fi];
					if (fn.blocks.empty())
						continue;
					for (VerificationInstruction& inst: fn.instructions)
					{
						if (inst.operation != VerificationOperation::Call
						    || !InRange(inst.callee, fn_count) || inst.effect_count == 0)
							continue;
						const FnMeta& cm = metas[inst.callee.value];
						struct ExactOutArg
						{
							PlaceId       root_place;
							std::uint64_t written_mask          = 0;
							bool          any_aggregate_written = false;
						};
						std::vector<ExactOutArg> exact_args;
						const std::size_t        argc =
							std::min<std::size_t>(inst.operand_count, cm.params.size());
						for (std::size_t ci = 0; ci < argc; ++ci)
						{
							if (!cm.params[ci].is_out_struct || !cm.exact[ci])
								continue;
							const PlaceId arg_p = operand_place(
								fn,
								fn.operands[inst.first_operand + ci]
							);
							if (!arg_p)
								continue;
							bool agg_written = false;
							for (const VerificationPlace& vp: fn.places)
							{
								if (vp.parent == arg_p && vp.field_index < 64
								    && ((cm.mask[ci] & (std::uint64_t{1} << vp.field_index)) != 0)
								    && vp.kind != VerificationPlaceKind::Scalar)
								{
									agg_written = true;
									break;
								}
							}
							exact_args.push_back(ExactOutArg{arg_p, cm.mask[ci], agg_written});
						}
						if (exact_args.empty())
							continue;

						std::vector<VerificationEffect> refined;
						refined.reserve(inst.effect_count);
						for (std::uint32_t ei = inst.first_effect;
						     ei < inst.first_effect + inst.effect_count;
						     ++ei)
						{
							VerificationEffect ef = fn.effects[ei];
							if (ef.kind != VerificationEffectKind::WritePlace)
							{
								refined.push_back(ef);
								continue;
							}
							bool matched_exact = false;
							bool keep_effect   = true;
							for (const ExactOutArg& ea: exact_args)
							{
								const int f = top_level_field_of(fn, ef.place, ea.root_place);
								if (f == -2)
									continue;
								matched_exact = true;
								if (f == -1)
								{
									if (ea.written_mask == 0)
										keep_effect = false;
									else if (!ea.any_aggregate_written)
										ef.region = RegionId::Invalid();
								}
								else if ((ea.written_mask & (std::uint64_t{1} << f)) == 0)
								{
									keep_effect = false;
								}
								break;
							}
							if (!matched_exact || keep_effect)
								refined.push_back(ef);
						}
						inst.first_effect = static_cast<std::uint32_t>(fn.effects.size());
						inst.effect_count = static_cast<std::uint32_t>(refined.size());
						for (const VerificationEffect& ef: refined)
							fn.effects.push_back(ef);
					}
				}
			}

			VerificationBuildResult Build(const Module& ast_module, const SemanticModel& model)
			{
				m_model = &model;
				m_result.module.origin = Origin(
					ast_module.span,
					OriginKind::Module,
					OriginId::Invalid()
				);
				m_result.module.name = String(ast_module.name);
				auto register_enum = [&](const EnumDecl& enumeration, const std::string& key)
				{
					const auto symbol = model.enums.find(key);
					if (symbol == model.enums.end())
						return;
					VerificationEnum lowered;
					lowered.name       = String(key);
					lowered.type       = TypeFor(symbol->second.type);
					lowered.origin     = Origin(
						enumeration.span,
						OriginKind::Global,
						m_result.module.origin
					);
					lowered.first_case = static_cast<std::uint32_t>(
						m_result.module.enum_case_values.size()
					);
					for (const EnumCase& item: enumeration.cases)
					{
						const auto value = symbol->second.cases.find(item.name);
						if (value != symbol->second.cases.end())
							m_result.module.enum_case_values.push_back(value->second);
					}
					lowered.case_count = static_cast<std::uint32_t>(
						m_result.module.enum_case_values.size() - lowered.first_case
					);
					m_result.module.enums.push_back(lowered);
				};
				for (const auto& iface: model.imported_modules)
					if (iface && iface->module)
						for (const auto& declaration: iface->module->declarations)
							if (declaration->kind == Decl::Kind::Enum && declaration->enumeration)
								register_enum(
									*declaration->enumeration,
									iface->alias + "." + declaration->enumeration->name
								);
				for (const auto& declaration: ast_module.declarations)
					if (declaration->kind == Decl::Kind::Enum && declaration->enumeration)
						register_enum(*declaration->enumeration, declaration->enumeration->name);

				std::size_t function_count = 0;
				for (const auto& iface: model.imported_modules)
					if (iface && iface->module)
						for (const auto& declaration: iface->module->declarations)
							if (declaration->kind == Decl::Kind::Function && declaration->function)
								++function_count;
				for (const auto& declaration: ast_module.declarations)
					if ((declaration->kind == Decl::Kind::Function && declaration->function)
					    || (declaration->kind == Decl::Kind::Global && declaration->global
					        && declaration->global->value))
						++function_count;
				m_result.module.functions.resize(function_count);
				m_declaration_ids.Reserve(function_count);

				std::uint32_t index = 0;
				for (const auto& iface: model.imported_modules)
				{
					if (!iface || !iface->module)
						continue;
					for (const auto& declaration: iface->module->declarations)
					{
						if (declaration->kind != Decl::Kind::Function || !declaration->function)
							continue;
						const FunctionDecl&   function = *declaration->function;
						const std::string     key      = iface->alias + "." + function.name;
						const FunctionId      id       = FunctionId::FromIndex(index++);
						VerificationFunction& lowered  = m_result.module.functions[id.value];
						lowered.id                     = id;
						m_declaration_ids.Insert(&function, id);
						lowered.name        = String(key);
						lowered.is_imported = true;
						lowered.is_extern   = !function.is_spec && !function.is_lemma;
						lowered.is_export   = function.export_linkage != ExportLinkage::None;
						lowered.is_spec     = function.is_spec;
						lowered.is_lemma    = function.is_lemma;
						const auto symbol   = model.functions.find(key);
						lowered.is_contract_pure = symbol != model.functions.end()
						                        && symbol->second.contract_purity
						                               == FunctionSymbol::ContractPurity::Pure;
						if (symbol != model.functions.end())
						{
							lowered.has_explicit_modifies = symbol->second.has_modifies;
							lowered.modifies_params       = symbol->second.modifies_params;
							lowered.target_features = symbol->second.target_features;
						}
					}
				}
				for (const auto& declaration: ast_module.declarations)
				{
					const bool is_function =
						declaration->kind == Decl::Kind::Function && declaration->function;
					const bool is_global = declaration->kind == Decl::Kind::Global
					                    && declaration->global && declaration->global->value;
					if (!is_function && !is_global)
						continue;
					const FunctionId id = FunctionId::FromIndex(index++);
					VerificationFunction& lowered = m_result.module.functions[id.value];
					lowered.id        = id;
					if (is_function)
					{
						const FunctionDecl& function = *declaration->function;
						m_declaration_ids.Insert(&function, id);
						lowered.name      = String(function.name);
						lowered.is_extern = function.is_extern;
						lowered.is_export = function.export_linkage != ExportLinkage::None;
						lowered.is_spec   = function.is_spec;
						lowered.is_lemma  = function.is_lemma;
						const auto symbol = model.functions.find(function.name);
						lowered.is_contract_pure = symbol != model.functions.end()
						                         && symbol->second.contract_purity
						                                == FunctionSymbol::ContractPurity::Pure;
						if (symbol != model.functions.end())
						{
							lowered.has_explicit_modifies = symbol->second.has_modifies;
							lowered.modifies_params       = symbol->second.modifies_params;
							lowered.target_features = symbol->second.target_features;
						}
					}
					else
					{
						m_declaration_ids.Insert(declaration->global.get(), id);
						lowered.name = String(std::string("$global.") + declaration->global->name);
						lowered.is_global_initializer = true;
					}
				}

				for (const auto& iface: model.imported_modules)
					if (iface && iface->module)
						for (const auto& declaration: iface->module->declarations)
							if (declaration->kind == Decl::Kind::Function && declaration->function)
							{
								const FunctionDecl& function = *declaration->function;
								const FunctionId*   id       = m_declaration_ids.Find(&function);
								if (!id)
									continue;
								FunctionBuilder(
									*this,
									model,
									function,
									m_result.module.functions[id->value],
									iface->alias + "." + function.name
								)
									.Build();
							}
				for (const auto& declaration: ast_module.declarations)
				{
					if (declaration->kind == Decl::Kind::Function && declaration->function)
					{
						const FunctionDecl& function = *declaration->function;
						const FunctionId* id = m_declaration_ids.Find(&function);
						if (!id)
							continue;
						FunctionBuilder(
							*this,
							model,
							function,
							m_result.module.functions[id->value],
							function.name
						)
							.Build();
					}
					else if (declaration->kind == Decl::Kind::Global && declaration->global
					         && declaration->global->value)
					{
						const FunctionId* id = m_declaration_ids.Find(declaration->global.get());
						if (!id)
							continue;
						FunctionBuilder(
							*this,
							model,
							*declaration->global,
							m_result.module.functions[id->value],
							declaration->global->name
						).Build();
					}
				}
				RefineOutStructCallEffects(model);
				return std::move(m_result);
			}

			VerificationStringId String(std::string_view text)
			{
				const std::size_t hash = std::hash<std::string_view>{}(text);
				if (m_string_slots.empty())
					RehashStrings(16);
				std::size_t mask = m_string_slots.size() - 1;
				std::size_t slot_index = hash & mask;
				while (m_string_slots[slot_index].occupied)
				{
					const StringSlot& slot = m_string_slots[slot_index];
					if (slot.hash == hash && m_result.module.String(slot.id) == text)
						return slot.id;
					slot_index = (slot_index + 1) & mask;
				}
				if ((m_string_count + 1) * 10 >= m_string_slots.size() * 7)
				{
					RehashStrings(m_string_slots.size() * 2);
					mask       = m_string_slots.size() - 1;
					slot_index = hash & mask;
					while (m_string_slots[slot_index].occupied)
						slot_index = (slot_index + 1) & mask;
				}
				if (m_result.module.strings.size()
				    >= std::numeric_limits<std::uint32_t>::max())
					return VerificationStringId::Invalid();
				const VerificationStringId id = VerificationStringId::FromIndex(
					static_cast<std::uint32_t>(m_result.module.strings.size())
				);
				const std::uint32_t offset = static_cast<std::uint32_t>(
					m_result.module.string_bytes.size()
				);
				m_result.module.string_bytes.insert(
					m_result.module.string_bytes.end(),
					text.begin(),
					text.end()
				);
				m_result.module.strings.push_back(
					VerificationString{offset, static_cast<std::uint32_t>(text.size())}
				);
				m_string_slots[slot_index] = StringSlot{hash, id, true};
				++m_string_count;
				return id;
			}

			VerificationTypeId TypeFor(const Type& type)
			{
				const VerificationTypeId element = type.element ? TypeFor(*type.element)
				                                                     : VerificationTypeId::Invalid();
				const VerificationStringId name = type.name.empty() ? VerificationStringId::Invalid()
				                                                        : String(type.name);
				std::uint64_t byte_size = 0;
				if (type.kind == Type::Kind::Struct && m_model)
				{
					const auto found = m_model->structs.find(type.name);
					if (found != m_model->structs.end() && found->second.layout_valid)
						byte_size = found->second.size;
				}
				else if (type.kind == Type::Kind::Union && m_model)
				{
					const auto found = m_model->unions.find(type.name);
					if (found != m_model->unions.end() && found->second.layout_valid)
						byte_size = found->second.size;
				}
				else if (type.kind == Type::Kind::Vector && type.element)
				{
					byte_size = (type.array_length * type.element->bit_width) / 8u;
				}
				else if (type.kind == Type::Kind::VectorMask)
				{
					byte_size = std::max<std::uint64_t>(1, (type.array_length + 7u) / 8u);
				}
				const TypeKey key{
					LowerTypeKind(type.kind),
					element,
					name,
					type.array_length,
					byte_size,
					type.bit_width,
					type.is_signed,
					type.is_const,
					type.is_secret,
				};
				if (const VerificationTypeId* found = m_type_ids.Find(key))
					return *found;
				if (m_result.module.types.size() >= std::numeric_limits<std::uint32_t>::max())
					return VerificationTypeId::Invalid();
				const VerificationTypeId id = VerificationTypeId::FromIndex(
					static_cast<std::uint32_t>(m_result.module.types.size())
				);
				m_result.module.types.push_back(
					VerificationType{
						key.kind,
						key.element,
						key.name,
						key.array_length,
						key.byte_size,
						key.bit_width,
						key.is_signed,
						key.is_const,
						key.is_secret,
					}
				);
				m_type_ids.Insert(key, id);
				return id;
			}

			OriginId Origin(const SourceSpan& span, OriginKind kind, OriginId parent)
			{
				if (m_result.module.origins.size()
				    >= std::numeric_limits<std::uint32_t>::max())
					return OriginId::Invalid();
				const OriginId id = OriginId::FromIndex(
					static_cast<std::uint32_t>(m_result.module.origins.size())
				);
				m_result.module.origins.push_back(VerificationOrigin{span, parent, kind});
				return id;
			}

			FunctionId FunctionFor(const FunctionDecl* declaration) const
			{
				const FunctionId* found = m_declaration_ids.Find(declaration);
				return found ? *found : FunctionId::Invalid();
			}

		private:
			struct StringSlot
			{
				std::size_t          hash = 0;
				VerificationStringId id;
				bool                 occupied = false;
			};

			void RehashStrings(std::size_t capacity)
			{
				std::vector<StringSlot> old;
				old.swap(m_string_slots);
				m_string_slots.resize(capacity);
				m_string_count = 0;
				const std::size_t mask = capacity - 1;
				for (const StringSlot& slot: old)
				{
					if (!slot.occupied)
						continue;
					std::size_t index = slot.hash & mask;
					while (m_string_slots[index].occupied)
						index = (index + 1) & mask;
					m_string_slots[index] = slot;
					++m_string_count;
				}
			}

			friend class FunctionBuilder;
			const SemanticModel*    m_model = nullptr;
			VerificationBuildResult m_result;
			std::vector<StringSlot> m_string_slots;
			std::size_t             m_string_count = 0;
			FlatMap<TypeKey, VerificationTypeId, TypeKeyHash> m_type_ids;
			FlatMap<const void*, FunctionId>                  m_declaration_ids;
		};

		FunctionBuilder::FunctionBuilder(
			ModuleBuilder&        owner,
			const SemanticModel&  model,
			const FunctionDecl&   declaration,
			VerificationFunction& function,
			std::string           symbol_key
		)
			: m_owner(owner)
			, m_model(model)
			, m_declaration(&declaration)
			, m_symbol_key(symbol_key.empty() ? declaration.name : std::move(symbol_key))
			, m_function(function)
		{}

		FunctionBuilder::FunctionBuilder(
			ModuleBuilder&        owner,
			const SemanticModel&  model,
			const GlobalDecl&     declaration,
			VerificationFunction& function,
			std::string           symbol_key
		)
			: m_owner(owner)
			, m_model(model)
			, m_global(&declaration)
			, m_symbol_key(symbol_key.empty() ? declaration.name : std::move(symbol_key))
			, m_function(function)
		{}

		OriginId FunctionBuilder::NewOrigin(
			const SourceSpan& span,
			OriginKind       kind,
			OriginId         parent
		)
		{
			return m_owner.Origin(span, kind, parent);
		}

		VerificationStringId FunctionBuilder::String(std::string_view text)
		{
			return m_owner.String(text);
		}

		VerificationTypeId FunctionBuilder::TypeFor(const Type& type)
		{
			return m_owner.TypeFor(type);
		}

		VerificationTypeId FunctionBuilder::TypeFor(const Expr& expression)
		{
			const ExpressionInfo* info = m_model.Get(&expression);
			return info ? TypeFor(info->type) : VerificationTypeId::Invalid();
		}

		VerificationTypeId FunctionBuilder::TypeFor(const Stmt& statement)
		{
			const auto found = m_model.statement_types.find(&statement);
			return found == m_model.statement_types.end() ? VerificationTypeId::Invalid()
			                                                 : TypeFor(found->second);
		}

		FunctionId FunctionBuilder::FunctionFor(const FunctionDecl* declaration) const
		{
			return m_owner.FunctionFor(declaration);
		}

		BlockId FunctionBuilder::NewBlock(std::string_view prefix, OriginId origin)
		{
			if (m_function.blocks.size() >= std::numeric_limits<std::uint32_t>::max())
				return BlockId::Invalid();
			const BlockId id = BlockId::FromIndex(
				static_cast<std::uint32_t>(m_function.blocks.size())
			);
			std::array<char, 64> name{};
			std::copy(prefix.begin(), prefix.end(), name.begin());
			name[prefix.size()] = '.';
			const auto converted = std::to_chars(
				name.data() + prefix.size() + 1,
				name.data() + name.size(),
				m_block_counter++
			);
			m_function.blocks.push_back(VerificationBlock{});
			m_function.blocks.back().name = String(
				std::string_view(name.data(), static_cast<std::size_t>(converted.ptr - name.data()))
			);
			m_function.blocks.back().origin = origin;
			return id;
		}

		void FunctionBuilder::EnsureCurrent(OriginId origin)
		{
			if (!HasCurrent())
				m_current = NewBlock("unreachable", origin);
		}

		InstructionId FunctionBuilder::Emit(
			VerificationOperation operation,
			VerificationTypeId    type,
			OriginId              origin,
			const ValueId*         operands,
			std::size_t            operand_count
		)
		{
			EnsureCurrent(origin);
			const InstructionId id = InstructionId::FromIndex(
				static_cast<std::uint32_t>(m_function.instructions.size())
			);
			VerificationInstruction instruction;
			instruction.operation     = operation;
			instruction.block         = m_current;
			instruction.type          = type;
			instruction.origin        = origin;
			instruction.in_wrapping   = m_wrapping_depth != 0;
			instruction.in_unsafe     = m_unsafe_depth != 0;
			instruction.first_operand = static_cast<std::uint32_t>(m_function.operands.size());
			instruction.operand_count = static_cast<std::uint32_t>(operand_count);
			if (operand_count != 0)
				m_function.operands.insert(
					m_function.operands.end(),
					operands,
					operands + operand_count
				);
			if (ProducesValue(operation))
			{
				instruction.result = ValueId::FromIndex(
					static_cast<std::uint32_t>(m_function.values.size())
				);
				m_function.values.push_back(VerificationValue{type, id, origin});
			}
			m_function.instructions.push_back(instruction);
			VerificationBlock& block = m_function.blocks[m_current.value];
			if (!block.first_instruction)
				block.first_instruction = id;
			if (block.last_instruction)
				m_function.instructions[block.last_instruction.value].next = id;
			block.last_instruction = id;
			return id;
		}

		ValueId FunctionBuilder::EmitValue(
			VerificationOperation operation,
			VerificationTypeId    type,
			OriginId              origin,
			const ValueId*         operands,
			std::size_t            operand_count
		)
		{
			return m_function.instructions[
				Emit(operation, type, origin, operands, operand_count).value
			]
				.result;
		}

		ValueId FunctionBuilder::EmitPhi(
			VerificationTypeId          type,
			OriginId                    origin,
			const VerificationPhiInput* inputs,
			std::size_t                 input_count
		)
		{
			const InstructionId id = Emit(VerificationOperation::Phi, type, origin);
			VerificationInstruction& instruction = m_function.instructions[id.value];
			instruction.first_phi_input = static_cast<std::uint32_t>(m_function.phi_inputs.size());
			instruction.phi_input_count = static_cast<std::uint32_t>(input_count);
			if (input_count != 0)
				m_function.phi_inputs.insert(
					m_function.phi_inputs.end(),
					inputs,
					inputs + input_count
				);
			return instruction.result;
		}

		void FunctionBuilder::AddEffect(
			InstructionId              instruction_id,
			const VerificationEffect& effect
		)
		{
			VerificationInstruction& instruction = m_function.instructions[instruction_id.value];
			if (instruction.effect_count == 0)
				instruction.first_effect = static_cast<std::uint32_t>(m_function.effects.size());
			m_function.effects.push_back(effect);
			++instruction.effect_count;
		}

		void FunctionBuilder::EmitInvariant(
			const Expr&                 invariant,
			VerificationInvariantRole role,
			OriginId                    edge_origin
		)
		{
			const ValueId value = LowerExpression(invariant, edge_origin);
			const OriginId diagnostic_origin = role == VerificationInvariantRole::ContinueEdge
			                                 ? edge_origin
			                                 : m_function.values[value.value].origin;
			const InstructionId instruction = Emit(
				VerificationOperation::LoopInvariant,
				VerificationTypeId::Invalid(),
				diagnostic_origin,
				&value,
				1
			);
			m_function.instructions[instruction.value].invariant_role = role;
		}

		void FunctionBuilder::EmitInvariants(
			const std::vector<std::unique_ptr<Expr>>& invariants,
			VerificationInvariantRole                 role,
			OriginId                                  edge_origin
		)
		{
			for (const auto& invariant: invariants)
				if (invariant && HasCurrent())
					EmitInvariant(*invariant, role, edge_origin);
		}

		void FunctionBuilder::CollectDecreasesVariables(
			const Expr*               expression,
			std::vector<const void*>& symbols
		) const
		{
			if (!expression)
				return;
			if (expression->kind == Expr::Kind::Name)
			{
				const ExpressionInfo* info = m_model.Get(expression);
				if (info && info->symbol
				    && (info->type.IsConcreteInteger() || info->type.kind == Type::Kind::Slice))
				{
					if (m_symbols.Find(info->symbol)
					    && std::find(symbols.begin(), symbols.end(), info->symbol) == symbols.end())
						symbols.push_back(info->symbol);
				}
				return;
			}
			CollectDecreasesVariables(expression->first.get(), symbols);
			CollectDecreasesVariables(expression->second.get(), symbols);
			CollectDecreasesVariables(expression->third.get(), symbols);
			for (const auto& arg: expression->arguments)
				CollectDecreasesVariables(arg.get(), symbols);
		}

		PlaceId FunctionBuilder::EmitDecreasesEntry(const Expr& measure, OriginId origin)
		{
			const OriginId           dec_origin = NewOrigin(measure.span, OriginKind::Contract, origin);
			std::vector<const void*> vars;
			CollectDecreasesVariables(&measure, vars);
			const std::size_t saved_bindings = m_invariant_bindings.size();
			for (const void* var_sym: vars)
			{
				const SymbolId* orig_sym = m_symbols.Find(var_sym);
				if (!orig_sym || !InRange(*orig_sym, m_function.symbols.size()))
					continue;
				const PlaceId orig_place = m_function.symbols[orig_sym->value].place;
				if (!InRange(orig_place, m_function.places.size()))
					continue;
				const VerificationTypeId var_type_id = m_function.symbols[orig_sym->value].type;
				const VerificationType&  vt          = m_owner.m_result.module.types[var_type_id.value];
				Type                     snap_type;
				if (vt.kind == VerificationTypeKind::Integer)
					snap_type = Type::Integer(
						vt.bit_width,
						vt.is_signed,
						std::string(m_owner.m_result.module.String(vt.name))
					);
				else if (vt.kind == VerificationTypeKind::Slice)
					snap_type = Type::Slice(Type::Integer(8, false, "u8"), vt.is_const);
				else
					continue;
				const std::string snap_name =
					"$dec_snap."
					+ std::string(m_owner.m_result.module.String(m_function.symbols[orig_sym->value].name));
				const SymbolId snap_sym = EnsureSymbol(
					nullptr,
					snap_name,
					snap_type,
					VerificationSymbolKind::Local,
					dec_origin,
					false
				);
				const PlaceId       snap_place = m_function.symbols[snap_sym.value].place;
				m_function.symbols[snap_sym.value].type = var_type_id;
				m_function.places[snap_place.value].type = var_type_id;
				const InstructionId load = Emit(VerificationOperation::Load, var_type_id, dec_origin);
				m_function.instructions[load.value].place  = orig_place;
				m_function.instructions[load.value].region = m_function.places[orig_place.value].region;
				const ValueId       loaded = m_function.instructions[load.value].result;
				const InstructionId store  = Emit(
                    VerificationOperation::Store,
                    VerificationTypeId::Invalid(),
                    dec_origin,
                    &loaded,
                    1
                );
				m_function.instructions[store.value].place  = snap_place;
				m_function.instructions[store.value].region = m_function.places[snap_place.value].region;
				AddEffect(
					store,
					VerificationEffect{
						VerificationEffectKind::WritePlace,
						snap_place,
						m_function.instructions[store.value].region,
					}
				);
				const InstructionId snap_load =
					Emit(VerificationOperation::Load, var_type_id, dec_origin);
				m_function.instructions[snap_load.value].place = snap_place;
				m_function.instructions[snap_load.value].region =
					m_function.places[snap_place.value].region;
				m_invariant_bindings.emplace_back(var_sym, m_function.instructions[snap_load.value].result);
			}
			const ValueId entry_val = LowerExpression(measure, dec_origin);
			m_invariant_bindings.resize(saved_bindings);
			if (!HasCurrent())
				return PlaceId::Invalid();
			const InstructionId nonneg = Emit(
				VerificationOperation::TerminationCheck,
				VerificationTypeId::Invalid(),
				dec_origin,
				&entry_val,
				1
			);
			m_function.instructions[nonneg.value].immediate = 0;
			const ExpressionInfo* measure_info = m_model.Get(&measure);
			const Type            measure_type =
				measure_info && !measure_info->type.IsError() ? measure_info->type
				                                              : Type::Integer(64, false, "usize");
			const SymbolId entry_sym = EnsureSymbol(
				nullptr,
				"$decreases.entry",
				measure_type,
				VerificationSymbolKind::Local,
				dec_origin,
				false
			);
			const PlaceId       entry_place = m_function.symbols[entry_sym.value].place;
			const InstructionId store       = Emit(
                VerificationOperation::Store,
                VerificationTypeId::Invalid(),
                dec_origin,
                &entry_val,
                1
            );
			m_function.instructions[store.value].place = entry_place;
			AddEffect(
				store,
				VerificationEffect{
					VerificationEffectKind::WritePlace,
					entry_place,
					RegionId::Invalid(),
				}
			);
			return entry_place;
		}

		void FunctionBuilder::EmitDecreasesCheck(
			const Expr& measure,
			PlaceId     entry_place,
			OriginId    origin
		)
		{
			if (!entry_place || !HasCurrent())
				return;
			const OriginId dec_origin = NewOrigin(measure.span, OriginKind::Contract, origin);
			const ValueId  next_val   = LowerExpression(measure, dec_origin);
			if (!HasCurrent())
				return;
			const InstructionId old_load =
				Emit(VerificationOperation::Load, TypeFor(measure), dec_origin);
			m_function.instructions[old_load.value].place = entry_place;
			const ValueId       operands[2]               = {
                next_val,
                m_function.instructions[old_load.value].result,
            };
			const InstructionId check = Emit(
				VerificationOperation::TerminationCheck,
				VerificationTypeId::Invalid(),
				dec_origin,
				operands,
				2
			);
			m_function.instructions[check.value].immediate = 1;
		}

		void FunctionBuilder::TerminateJump(
			BlockId              target,
			VerificationEdgeKind kind,
			OriginId             origin
		)
		{
			if (!HasCurrent())
				return;
			VerificationBlock& block = m_function.blocks[m_current.value];
			const std::uint32_t first = static_cast<std::uint32_t>(m_function.edges.size());
			m_function.edges.push_back(
				VerificationEdge{m_current, target, ValueId::Invalid(), origin, kind, 0, 0}
			);
			block.terminator = VerificationTerminator{
				VerificationTerminatorKind::Jump,
				ValueId::Invalid(),
				origin,
				first,
				1,
			};
			m_current = BlockId::Invalid();
		}

		void FunctionBuilder::TerminateBranch(
			ValueId condition,
			BlockId if_true,
			BlockId if_false,
			OriginId origin,
			bool diagnose_impossible
		)
		{
			if (!HasCurrent())
				return;
			VerificationBlock& block = m_function.blocks[m_current.value];
			const std::uint32_t first = static_cast<std::uint32_t>(m_function.edges.size());
			m_function.edges.push_back(
				VerificationEdge{
					m_current,
					if_true,
					condition,
					origin,
					VerificationEdgeKind::True,
					0,
					0,
				}
			);
			m_function.edges.push_back(
				VerificationEdge{
					m_current,
					if_false,
					condition,
					origin,
					VerificationEdgeKind::False,
					0,
					0,
				}
			);
			block.terminator = VerificationTerminator{
				VerificationTerminatorKind::Branch,
				condition,
				origin,
				first,
				2,
			};
			block.terminator.diagnose_impossible = diagnose_impossible || m_condition_depth != 0;
			m_current = BlockId::Invalid();
		}

		void FunctionBuilder::TerminateSwitch(
			ValueId       subject,
			std::uint32_t first_edge,
			OriginId      origin
		)
		{
			if (!HasCurrent())
				return;
			VerificationBlock& block = m_function.blocks[m_current.value];
			for (std::size_t index = first_edge; index < m_function.edges.size(); ++index)
			{
				m_function.edges[index].from      = m_current;
				m_function.edges[index].condition = subject;
			}
			block.terminator = VerificationTerminator{
				VerificationTerminatorKind::Switch,
				subject,
				origin,
				first_edge,
				static_cast<std::uint32_t>(m_function.edges.size() - first_edge),
			};
			m_current = BlockId::Invalid();
		}

		void FunctionBuilder::TerminateReturn(ValueId value, OriginId origin)
		{
			if (!HasCurrent())
				return;
			m_function.blocks[m_current.value].terminator = VerificationTerminator{
				VerificationTerminatorKind::Return,
				value,
				origin,
				static_cast<std::uint32_t>(m_function.edges.size()),
				0,
			};
			m_current = BlockId::Invalid();
		}

		void FunctionBuilder::TerminateUnreachable(OriginId origin)
		{
			if (!HasCurrent())
				return;
			m_function.blocks[m_current.value].terminator = VerificationTerminator{
				VerificationTerminatorKind::Unreachable,
				ValueId::Invalid(),
				origin,
				static_cast<std::uint32_t>(m_function.edges.size()),
				0,
			};
			m_current = BlockId::Invalid();
		}

		SymbolId FunctionBuilder::EnsureSymbol(
			const void*             identity,
			std::string_view        name,
			const Type&             type,
			VerificationSymbolKind kind,
			OriginId                origin,
			bool                    is_mutable,
			bool                    noalias,
			bool                    out
		)
		{
			if (identity)
			{
				if (const SymbolId* found = m_symbols.Find(identity))
					return *found;
			}
			const SymbolId symbol = SymbolId::FromIndex(
				static_cast<std::uint32_t>(m_function.symbols.size())
			);
			const VerificationTypeId type_id = TypeFor(type);
			VerificationPlaceKind place_kind = VerificationPlaceKind::Scalar;
			if (type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray
			    || type.kind == Type::Kind::Struct || type.kind == Type::Kind::Union)
				place_kind = VerificationPlaceKind::Aggregate;
			else if (type.kind == Type::Kind::Slice)
				place_kind = VerificationPlaceKind::Slice;
			else if (type.kind == Type::Kind::Pointer)
				place_kind = VerificationPlaceKind::Pointer;
			RegionId region;
			if (place_kind != VerificationPlaceKind::Scalar)
			{
				region = RegionId::FromIndex(static_cast<std::uint32_t>(m_function.regions.size()));
				VerificationRegionKind region_kind = VerificationRegionKind::Automatic;
				if (kind == VerificationSymbolKind::Global)
					region_kind = VerificationRegionKind::Global;
				else if (kind == VerificationSymbolKind::Parameter)
					region_kind = VerificationRegionKind::Parameter;
				VerificationRegion region_record{region_kind, symbol, RegionId::Invalid(), origin};
				if (kind == VerificationSymbolKind::Global && !is_mutable
				    && type.kind == Type::Kind::Array && identity)
				{
					for (const auto& [gname, global]: m_model.globals)
					{
						if (global.symbol == identity && global.declaration
						    && global.declaration->value)
						{
							const ConstElementRange range = ComputeConstArrayElementRange(
								type,
								global.declaration->value.get(),
								m_model
							);
							if (range.known)
							{
								region_record.has_const_element_range = true;
								region_record.const_element_min_mag   = range.min_mag;
								region_record.const_element_min_neg   = range.min_neg;
								region_record.const_element_max_mag   = range.max_mag;
								region_record.const_element_max_neg   = range.max_neg;
							}
							break;
						}
					}
				}
				m_function.regions.push_back(region_record);
			}
			const PlaceId place = PlaceId::FromIndex(
				static_cast<std::uint32_t>(m_function.places.size())
			);
			m_function.places.push_back(
				VerificationPlace{
					symbol,
					type_id,
					region,
					origin,
					PlaceId::Invalid(),
					std::numeric_limits<std::uint32_t>::max(),
					place_kind,
					is_mutable,
				}
			);
			m_function.symbols.push_back(
				VerificationSymbol{
					String(name),
					type_id,
					origin,
					place,
					PlaceId::Invalid(),
					kind,
					is_mutable,
					noalias,
					out,
				}
			);
			if (identity)
			{
				m_symbols.Insert(identity, symbol);
				if (m_ast_address_taken_symbols.count(identity) != 0)
				{
					if (std::find(
							m_address_taken_places.begin(),
							m_address_taken_places.end(),
							place
						) == m_address_taken_places.end())
						m_address_taken_places.push_back(place);
					if (std::find(
							m_function.address_taken_places.begin(),
							m_function.address_taken_places.end(),
							place
						) == m_function.address_taken_places.end())
						m_function.address_taken_places.push_back(place);
				}
			}
			if (type.kind == Type::Kind::Struct)
				CreateStructFieldPlaces(symbol, place, region, type, origin, is_mutable);
			else if (type.kind == Type::Kind::Union)
				CreateUnionSubPlaces(symbol, place, region, type, origin, is_mutable);
			return symbol;
		}

		void FunctionBuilder::CreateUnionSubPlaces(
			SymbolId    symbol,
			PlaceId     parent_place,
			RegionId    parent_region,
			const Type& type,
			OriginId    origin,
			bool        parent_mutable
		)
		{
			const auto found = m_model.unions.find(type.name);
			if (found == m_model.unions.end())
				return;
			const UnionSymbol& tagged = found->second;
			const Type tag_type =
				Type::Integer(tagged.tag_bit_width, false, "u" + std::to_string(tagged.tag_bit_width));
			const PlaceId tag_place =
				PlaceId::FromIndex(static_cast<std::uint32_t>(m_function.places.size()));
			m_function.places.push_back(
				VerificationPlace{
					symbol,
					TypeFor(tag_type),
					parent_region,
					origin,
					parent_place,
					0,
					VerificationPlaceKind::Scalar,
					parent_mutable,
				}
			);
			m_field_places.Insert(static_cast<std::uint64_t>(parent_place.value) << 32, tag_place);

			for (const UnionVariantSymbol& variant: tagged.variants)
			{
				if (variant.type.kind == Type::Kind::Void)
					continue;
				VerificationPlaceKind var_kind = VerificationPlaceKind::Scalar;
				if (variant.type.kind == Type::Kind::Array || variant.type.kind == Type::Kind::Struct
				    || variant.type.kind == Type::Kind::Union
				    || variant.type.kind == Type::Kind::DynamicArray)
					var_kind = VerificationPlaceKind::Aggregate;
				else if (variant.type.kind == Type::Kind::Slice)
					var_kind = VerificationPlaceKind::Slice;
				else if (variant.type.kind == Type::Kind::Pointer)
					var_kind = VerificationPlaceKind::Pointer;
				const std::uint32_t sub_index = 1u + variant.tag;
				const PlaceId       var_place =
					PlaceId::FromIndex(static_cast<std::uint32_t>(m_function.places.size()));
				m_function.places.push_back(
					VerificationPlace{
						symbol,
						TypeFor(variant.type),
						parent_region,
						origin,
						parent_place,
						sub_index,
						var_kind,
						parent_mutable,
					}
				);
				const std::uint64_t key =
					(static_cast<std::uint64_t>(parent_place.value) << 32) | sub_index;
				m_field_places.Insert(key, var_place);
				if (variant.type.kind == Type::Kind::Struct)
					CreateStructFieldPlaces(
						symbol,
						var_place,
						parent_region,
						variant.type,
						origin,
						parent_mutable
					);
				else if (variant.type.kind == Type::Kind::Union)
					CreateUnionSubPlaces(
						symbol,
						var_place,
						parent_region,
						variant.type,
						origin,
						parent_mutable
					);
			}
		}

		void FunctionBuilder::CreateStructFieldPlaces(
			SymbolId    symbol,
			PlaceId     parent_place,
			RegionId    parent_region,
			const Type& type,
			OriginId    origin,
			bool        parent_mutable
		)
		{
			const auto found = m_model.structs.find(type.name);
			if (found == m_model.structs.end())
				return;
			for (const StructFieldSymbol& field: found->second.fields)
			{
				VerificationPlaceKind field_kind = VerificationPlaceKind::Scalar;
				if (field.type.kind == Type::Kind::Array || field.type.kind == Type::Kind::Struct
				    || field.type.kind == Type::Kind::Union
				    || field.type.kind == Type::Kind::DynamicArray)
					field_kind = VerificationPlaceKind::Aggregate;
				else if (field.type.kind == Type::Kind::Slice)
					field_kind = VerificationPlaceKind::Slice;
				else if (field.type.kind == Type::Kind::Pointer)
					field_kind = VerificationPlaceKind::Pointer;
				const PlaceId field_place = PlaceId::FromIndex(
					static_cast<std::uint32_t>(m_function.places.size())
				);
				const bool field_mutable = parent_mutable && !field.is_const;
				m_function.places.push_back(
					VerificationPlace{
						symbol,
						TypeFor(field.type),
						parent_region,
						origin,
						parent_place,
						field.index,
						field_kind,
						field_mutable,
					}
				);
				const std::uint64_t key =
					(static_cast<std::uint64_t>(parent_place.value) << 32) | field.index;
				m_field_places.Insert(key, field_place);
				if (field.type.kind == Type::Kind::Struct)
					CreateStructFieldPlaces(
						symbol,
						field_place,
						parent_region,
						field.type,
						origin,
						field_mutable
					);
				else if (field.type.kind == Type::Kind::Union)
					CreateUnionSubPlaces(
						symbol,
						field_place,
						parent_region,
						field.type,
						origin,
						field_mutable
					);
			}
		}

		PlaceId FunctionBuilder::FieldPlace(PlaceId parent, std::uint32_t field_index) const
		{
			if (!parent)
				return PlaceId::Invalid();
			const std::uint64_t key =
				(static_cast<std::uint64_t>(parent.value) << 32) | field_index;
			const PlaceId* found = m_field_places.Find(key);
			return found ? *found : PlaceId::Invalid();
		}

		bool FunctionBuilder::IsDirectPlaceChain(const Expr& expression) const
		{
			if (expression.kind == Expr::Kind::Name)
				return true;
			if (expression.kind == Expr::Kind::Member && expression.first)
			{
				if (m_model.resolved_globals.count(&expression) != 0)
					return true;
				const ExpressionInfo* base = m_model.Get(expression.first.get());
				return base && base->type.kind == Type::Kind::Struct
				    && IsDirectPlaceChain(*expression.first);
			}
			return false;
		}

		SymbolId FunctionBuilder::SymbolForExpression(const Expr& expression, OriginId origin)
		{
			const ExpressionInfo* info = m_model.Get(&expression);
			if (!info || !info->symbol)
				return SymbolId::Invalid();
			if (const SymbolId* existing = m_symbols.Find(info->symbol))
				return *existing;
			for (const auto& [name, global]: m_model.globals)
				if (global.symbol == info->symbol)
					return EnsureSymbol(
						info->symbol,
						name,
						global.type,
						VerificationSymbolKind::Global,
						origin,
						false
					);
			return SymbolId::Invalid();
		}

		PlaceId FunctionBuilder::PlaceForExpression(const Expr& expression, OriginId origin)
		{
			if (expression.kind == Expr::Kind::Old && expression.first)
			{
				const bool saved_old = m_in_old;
				m_in_old             = true;
				const PlaceId result = PlaceForExpression(*expression.first, origin);
				m_in_old             = saved_old;
				return result;
			}
			if (expression.kind == Expr::Kind::Name)
			{
				const SymbolId symbol = SymbolForExpression(expression, origin);
				if (!InRange(symbol, m_function.symbols.size()))
					return PlaceId::Invalid();
				const PlaceId base = m_function.symbols[symbol.value].place;
				const bool    use_snapshot =
					m_in_old
					|| (m_in_ensures_body
					    && m_function.symbols[symbol.value].kind == VerificationSymbolKind::Parameter
					    && !m_function.symbols[symbol.value].out);
				if (use_snapshot)
					if (const PlaceId* snap = m_entry_snapshots.Find(base.value))
						return *snap;
				return base;
			}
			if (expression.kind == Expr::Kind::Member && expression.first)
			{
				if (m_model.resolved_globals.count(&expression) != 0)
				{
					const SymbolId symbol = SymbolForExpression(expression, origin);
					if (InRange(symbol, m_function.symbols.size()))
						return m_function.symbols[symbol.value].place;
				}
				const ExpressionInfo* base = m_model.Get(expression.first.get());
				if (base && base->type.kind == Type::Kind::Struct
				    && IsDirectPlaceChain(*expression.first))
				{
					const PlaceId parent = PlaceForExpression(*expression.first, origin);
					const auto    found  = m_model.structs.find(base->type.name);
					if (parent && found != m_model.structs.end())
					{
						const auto field_it = found->second.field_indices.find(expression.text);
						if (field_it != found->second.field_indices.end())
							if (const PlaceId field_place = FieldPlace(parent, field_it->second))
								return field_place;
					}
				}
				return PlaceForExpression(*expression.first, origin);
			}
			if (expression.kind == Expr::Kind::Index && expression.first)
				return PlaceForExpression(*expression.first, origin);
			return PlaceId::Invalid();
		}

		RegionId FunctionBuilder::RegionForExpression(const Expr& expression, OriginId origin)
		{
			if (expression.kind == Expr::Kind::Old && expression.first)
			{
				const bool saved_old = m_in_old;
				m_in_old             = true;
				const RegionId res   = RegionForExpression(*expression.first, origin);
				m_in_old             = saved_old;
				return res;
			}
			if (expression.kind == Expr::Kind::Name)
			{
				const PlaceId place = PlaceForExpression(expression, origin);
				return InRange(place, m_function.places.size())
				         ? m_function.places[place.value].region
				         : RegionId::Invalid();
			}
			if (expression.kind == Expr::Kind::Index && expression.first)
			{
				// Sub-slicing `s[a..b]` preserves `s`'s pointee region.
				if (expression.second && expression.second->kind == Expr::Kind::Range)
					return RegionForExpression(*expression.first, origin);
				// Element indexing `s[i]` that yields a slice, pointer, or view-bearing
				// aggregate loads view descriptor(s) out of memory; their pointee region
				// is NOT `s`'s container region!
				const ExpressionInfo* info = m_model.Get(&expression);
				if (info && TypeContainsSliceOrPointer(info->type, m_model))
					return RegionId::Invalid();
				return RegionForExpression(*expression.first, origin);
			}
			if (expression.kind == Expr::Kind::Member && expression.first)
			{
				if (m_model.resolved_globals.count(&expression) != 0
				    || IsDirectPlaceChain(expression))
				{
					const PlaceId place = PlaceForExpression(expression, origin);
					return InRange(place, m_function.places.size())
					         ? m_function.places[place.value].region
					         : RegionId::Invalid();
				}
				const ExpressionInfo* info = m_model.Get(&expression);
				if (info && TypeContainsSliceOrPointer(info->type, m_model))
					return RegionId::Invalid();
				return RegionForExpression(*expression.first, origin);
			}
			if (expression.kind == Expr::Kind::Unary && expression.first)
			{
				if (expression.text == "*")
					return RegionId::Invalid();
				if (expression.text == "&")
					return RegionForExpression(*expression.first, origin);
			}
			return RegionId::Invalid();
		}

		RegionId FunctionBuilder::TargetWriteRegion(const Expr& expression, OriginId origin)
		{
			if (expression.kind == Expr::Kind::Unary && expression.text == "*")
				return RegionId::Invalid();
			if (expression.kind == Expr::Kind::Index && expression.first)
			{
				if (const ExpressionInfo* bi = m_model.Get(expression.first.get());
				    bi && bi->type.kind == Type::Kind::Pointer)
					return RegionId::Invalid();
				return RegionForExpression(*expression.first, origin);
			}
			if (expression.kind == Expr::Kind::Member && expression.first)
			{
				if (const ExpressionInfo* bi = m_model.Get(expression.first.get());
				    bi && bi->type.kind == Type::Kind::Pointer)
					return RegionId::Invalid();
				if (IsDirectPlaceChain(expression))
				{
					const PlaceId place = PlaceForExpression(expression, origin);
					return InRange(place, m_function.places.size())
					         ? m_function.places[place.value].region
					         : RegionId::Invalid();
				}
				return RegionForExpression(*expression.first, origin);
			}
			return RegionForExpression(expression, origin);
		}

		bool FunctionBuilder::ConditionMayHaveSideEffects(const Expr* expression) const
		{
			if (!expression)
				return false;
			if (expression->kind == Expr::Kind::Call)
			{
				if (const auto cit = m_model.resolved_calls.find(expression);
				    cit != m_model.resolved_calls.end())
				{
					const auto fit = m_model.functions.find(cit->second);
					if (fit == m_model.functions.end()
					    || fit->second.contract_purity != FunctionSymbol::ContractPurity::Pure)
						return true;
				}
				else if (expression->first && expression->first->kind == Expr::Kind::Name)
				{
					const std::string& raw = expression->first->text;
					const bool         known_pure =
						IsBuiltinTypeConversionName(raw) || IsBuiltinPureIntrinsicName(raw)
						|| raw == "cpu_has" || raw == "target_has" || raw == "likely"
						|| raw == "unlikely" || raw == "cfg" || raw == "declassify"
						|| raw == "ct_select" || m_model.enums.count(raw) != 0
						|| m_model.type_aliases.count(raw) != 0;
					if (!known_pure)
						return true;
				}
				else if (expression->first && expression->first->kind == Expr::Kind::Member)
				{
					// Union constructors (`U.Variant(...)` / `mod.U.Variant(...)`) are pure
					// unless their arguments have side effects; reject unknown member calls.
					const ExpressionInfo* call_info = m_model.Get(expression);
					if (!call_info || call_info->type.kind != Type::Kind::Union)
						return true;
				}
				else
				{
					return true;
				}
			}
			if (ConditionMayHaveSideEffects(expression->first.get())
			    || ConditionMayHaveSideEffects(expression->second.get())
			    || ConditionMayHaveSideEffects(expression->third.get()))
				return true;
			for (const auto& arg: expression->arguments)
				if (ConditionMayHaveSideEffects(arg.get()))
					return true;
			for (const auto& item: expression->initializers)
				if (ConditionMayHaveSideEffects(item.value.get()))
					return true;
			return false;
		}

		RegionId FunctionBuilder::UnknownRegion(OriginId origin)
		{
			if (m_unknown_region)
				return m_unknown_region;
			m_unknown_region = RegionId::FromIndex(
				static_cast<std::uint32_t>(m_function.regions.size())
			);
			m_function.regions.push_back(
				VerificationRegion{
					VerificationRegionKind::Unknown,
					SymbolId::Invalid(),
					RegionId::Invalid(),
					origin,
				}
			);
			return m_unknown_region;
		}

		ValueId FunctionBuilder::LoadExpressionPlace(const Expr& expression, OriginId origin)
		{
			const PlaceId place = PlaceForExpression(expression, origin);
			const InstructionId instruction = Emit(
				VerificationOperation::Load,
				TypeFor(expression),
				origin
			);
			m_function.instructions[instruction.value].place = place;
			if (InRange(place, m_function.places.size()))
			{
				m_function.instructions[instruction.value].region = m_function.places[place.value].region;
				if (m_function.places[place.value].region)
					AddEffect(
						instruction,
						VerificationEffect{
							VerificationEffectKind::ReadRegion,
							place,
							m_function.places[place.value].region,
						}
					);
			}
			return m_function.instructions[instruction.value].result;
		}

		void FunctionBuilder::RegisterParameters()
		{
			if (!m_declaration)
				return;
			const auto found = m_model.functions.find(m_symbol_key);
			if (found == m_model.functions.end())
				return;
			const FunctionSymbol& function = found->second;
			for (std::size_t index = 0; index < function.parameters.size(); ++index)
			{
				const ParameterSymbol& parameter = function.parameters[index];
				const Parameter& ast_parameter = m_declaration->parameters[index];
				const OriginId origin = NewOrigin(
					ast_parameter.span,
					OriginKind::Synthesized,
					m_function_origin
				);
				const bool param_mutable =
					parameter.out
					|| (!(parameter.is_const && parameter.type.kind != Type::Kind::Pointer)
					    && parameter.type.kind != Type::Kind::Slice);
				const SymbolId symbol = EnsureSymbol(
					parameter.symbol,
					parameter.name,
					parameter.type,
					VerificationSymbolKind::Parameter,
					origin,
					param_mutable,
					parameter.noalias,
					parameter.out
				);
				const InstructionId value_instruction = Emit(
					VerificationOperation::Parameter,
					TypeFor(parameter.type),
					origin
				);
				m_function.instructions[value_instruction.value].immediate = index;
				const ValueId value = m_function.instructions[value_instruction.value].result;
				const InstructionId store = Emit(
					VerificationOperation::Store,
					VerificationTypeId::Invalid(),
					origin,
					&value,
					1
				);
				m_function.instructions[store.value].place = m_function.symbols[symbol.value].place;
				m_function.instructions[store.value].region =
					m_function.places[m_function.symbols[symbol.value].place.value].region;
				AddEffect(
					store,
					VerificationEffect{
						VerificationEffectKind::WritePlace,
						m_function.symbols[symbol.value].place,
						m_function.instructions[store.value].region,
					}
				);
				if (!parameter.type.refinement.empty())
				{
					const PlaceId       param_place = m_function.symbols[symbol.value].place;
					const InstructionId param_load =
						Emit(VerificationOperation::Load, TypeFor(parameter.type), origin);
					m_function.instructions[param_load.value].place = param_place;
					if (InRange(param_place, m_function.places.size()))
						m_function.instructions[param_load.value].region =
							m_function.places[param_place.value].region;
					EmitRefinementForValue(
						parameter.type,
						m_function.instructions[param_load.value].result,
						VerificationInvariantRole::Assume,
						origin
					);
				}
				if (parameter.type.kind == Type::Kind::Struct)
				{
					const auto struct_it = m_model.structs.find(parameter.type.name);
					if (struct_it != m_model.structs.end() && struct_it->second.contains_invariants)
						EmitStructInvariantsForPlace(
							parameter.type,
							m_function.symbols[symbol.value].place,
							VerificationInvariantRole::Assume,
							origin,
							true
						);
				}
			}
		}

		bool FunctionBuilder::FunctionUsesOldOrEnsures() const
		{
			if (!m_declaration)
				return false;
			if (!m_declaration->ensures.empty())
				return true;
			auto expr_has_old = [](const auto& self, const Expr* expr) -> bool
			{
				if (!expr)
					return false;
				if (expr->kind == Expr::Kind::Old)
					return true;
				if (self(self, expr->first.get()) || self(self, expr->second.get())
				    || self(self, expr->third.get()))
					return true;
				for (const auto& arg: expr->arguments)
					if (self(self, arg.get()))
						return true;
				for (const auto& item: expr->initializers)
					if (self(self, item.value.get()))
						return true;
				return false;
			};
			auto stmt_has_old = [&](const auto& self, const Stmt* stmt) -> bool
			{
				if (!stmt)
					return false;
				if (expr_has_old(expr_has_old, stmt->expression.get())
				    || expr_has_old(expr_has_old, stmt->condition.get())
				    || expr_has_old(expr_has_old, stmt->array_extent.get()))
					return true;
				for (const auto& invariant: stmt->invariants)
					if (expr_has_old(expr_has_old, invariant.get()))
						return true;
				for (const auto& child: stmt->statements)
					if (self(self, child.get()))
						return true;
				for (const auto& arm: stmt->arms)
					if (self(self, arm.get()))
						return true;
				return self(self, stmt->initializer.get()) || self(self, stmt->iteration.get())
				    || self(self, stmt->then_branch.get()) || self(self, stmt->else_branch.get());
			};
			return stmt_has_old(stmt_has_old, m_declaration->body.get());
		}

		void FunctionBuilder::RegisterEntrySnapshots()
		{
			if (!m_declaration)
				return;
			const auto found = m_model.functions.find(m_symbol_key);
			if (found == m_model.functions.end())
				return;
			const FunctionSymbol& function = found->second;

			auto expr_mutates = [&](const auto& self, const Expr* expr, const void* sym) -> bool
			{
				if (!expr)
					return false;
				if (expr->kind == Expr::Kind::Unary && expr->text == "&" && expr->first)
				{
					const Expr* base = expr->first.get();
					while (base && (base->kind == Expr::Kind::Member
					                || base->kind == Expr::Kind::Index))
						base = base->first.get();
					if (base)
						if (const ExpressionInfo* info = m_model.Get(base);
						    info && info->symbol == sym)
							return true;
				}
				if (expr->kind == Expr::Kind::Call)
				{
					if (expr->first && expr->first->kind == Expr::Kind::Name)
					{
						const std::string& bname = expr->first->text;
						// Builtins with implicit mutable `out` scalar arguments (`addc_*`,
						// `subb_*`, `mul_wide_*`, `clmul_u64`) mutate their trailing arg!
						std::optional<std::size_t> builtin_out_idx;
						if ((bname == "addc_u32" || bname == "addc_u64" || bname == "subb_u32"
						     || bname == "subb_u64")
						    && expr->arguments.size() == 4)
							builtin_out_idx = 3;
						else if ((bname == "mul_wide_u32" || bname == "mul_wide_u64"
						          || bname == "mul_wide_i64" || bname == "clmul_u64")
						         && expr->arguments.size() == 3)
							builtin_out_idx = 2;
						if (builtin_out_idx)
						{
							const Expr* base = expr->arguments[*builtin_out_idx].get();
							while (base && (base->kind == Expr::Kind::Member
							                || base->kind == Expr::Kind::Index))
								base = base->first.get();
							if (base)
								if (const ExpressionInfo* ai = m_model.Get(base);
								    ai && ai->symbol == sym)
									return true;
						}
					}
					const ExpressionInfo* info = m_model.Get(expr);
					const auto* callee_decl =
						info ? static_cast<const FunctionDecl*>(info->symbol) : nullptr;
					if (callee_decl)
					{
						const auto rc        = m_model.resolved_calls.find(expr);
						const auto callee_it = m_model.functions.find(
							rc != m_model.resolved_calls.end() ? rc->second : callee_decl->name
						);
						if (callee_it != m_model.functions.end())
						{
							const std::size_t n = std::min(
								callee_it->second.parameters.size(),
								expr->arguments.size()
							);
							for (std::size_t i = 0; i < n; ++i)
								if (callee_it->second.parameters[i].out)
								{
									const Expr* base = expr->arguments[i].get();
									while (base && (base->kind == Expr::Kind::Member
									                || base->kind == Expr::Kind::Index))
										base = base->first.get();
									if (base)
										if (const ExpressionInfo* ai = m_model.Get(base);
										    ai && ai->symbol == sym)
											return true;
								}
						}
					}
				}
				if (self(self, expr->first.get(), sym) || self(self, expr->second.get(), sym)
				    || self(self, expr->third.get(), sym))
					return true;
				for (const auto& arg: expr->arguments)
					if (self(self, arg.get(), sym))
						return true;
				for (const auto& item: expr->initializers)
					if (self(self, item.value.get(), sym))
						return true;
				return false;
			};
			auto stmt_mutates = [&](const auto& self, const Stmt* stmt, const void* sym) -> bool
			{
				if (!stmt)
					return false;
				if (stmt->kind == Stmt::Kind::Assignment && stmt->condition)
				{
					const Expr* base = stmt->condition.get();
					while (base && (base->kind == Expr::Kind::Member
					                || base->kind == Expr::Kind::Index))
						base = base->first.get();
					if (base)
						if (const ExpressionInfo* info = m_model.Get(base);
						    info && info->symbol == sym)
							return true;
				}
				if (expr_mutates(expr_mutates, stmt->condition.get(), sym)
				    || expr_mutates(expr_mutates, stmt->expression.get(), sym))
					return true;
				if (self(self, stmt->then_branch.get(), sym)
				    || self(self, stmt->else_branch.get(), sym)
				    || self(self, stmt->initializer.get(), sym)
				    || self(self, stmt->iteration.get(), sym))
					return true;
				for (const auto& s: stmt->statements)
					if (self(self, s.get(), sym))
						return true;
				for (const auto& arm: stmt->arms)
					if (self(self, arm.get(), sym))
						return true;
				return false;
			};

			for (std::size_t index = 0; index < function.parameters.size(); ++index)
			{
				const ParameterSymbol& parameter     = function.parameters[index];
				const Parameter&       ast_parameter = m_declaration->parameters[index];
				if (!parameter.out
				    && !stmt_mutates(stmt_mutates, m_declaration->body.get(), parameter.symbol))
					continue;
				const SymbolId* orig_sym = m_symbols.Find(parameter.symbol);
				if (!orig_sym || !InRange(*orig_sym, m_function.symbols.size()))
					continue;
				const PlaceId  orig_place = m_function.symbols[orig_sym->value].place;
				const OriginId origin =
					NewOrigin(ast_parameter.span, OriginKind::Synthesized, m_function_origin);
				const std::string snap_name = "$old." + parameter.name;
				const SymbolId    snap_sym  = EnsureSymbol(
                    nullptr,
                    snap_name,
                    parameter.type,
                    VerificationSymbolKind::EntrySnapshot,
                    origin,
                    false
                );
				m_function.symbols[snap_sym.value].snapshot_of = orig_place;
				const PlaceId snap_place                       = m_function.symbols[snap_sym.value].place;
				m_entry_snapshots.Insert(orig_place.value, snap_place);
				if (parameter.type.kind == Type::Kind::Struct
				    || parameter.type.kind == Type::Kind::Union)
				{
					CopyAggregatePlace(parameter.type, snap_place, orig_place, origin);
				}
				const InstructionId load =
					Emit(VerificationOperation::Load, TypeFor(parameter.type), origin);
				m_function.instructions[load.value].place = orig_place;
				if (InRange(orig_place, m_function.places.size()))
					m_function.instructions[load.value].region =
						m_function.places[orig_place.value].region;
				const ValueId       loaded = m_function.instructions[load.value].result;
				const InstructionId store  = Emit(
                    VerificationOperation::Store,
                    VerificationTypeId::Invalid(),
                    origin,
                    &loaded,
                    1
                );
				m_function.instructions[store.value].place = snap_place;
				m_function.instructions[store.value].region =
					m_function.places[snap_place.value].region;
				AddEffect(
					store,
					VerificationEffect{
						VerificationEffectKind::WritePlace,
						snap_place,
						m_function.instructions[store.value].region,
					}
				);
			}
		}

		void FunctionBuilder::EmitEnsuresChecks(ValueId return_value, OriginId origin)
		{
			if (!m_declaration || !HasCurrent())
				return;
			// Verify `out` parameter refinement predicates and struct invariants on every
			// return path before callers assume them on return.
			if (!m_function.is_extern && !m_function.is_imported && m_declaration->body)
			{
				const auto fn_sym = m_model.functions.find(m_symbol_key);
				if (fn_sym != m_model.functions.end())
				{
					for (const ParameterSymbol& param: fn_sym->second.parameters)
					{
						if (!param.out)
							continue;
						const SymbolId* sym_id = m_symbols.Find(param.symbol);
						if (!sym_id || !InRange(*sym_id, m_function.symbols.size()))
							continue;
						const PlaceId param_place = m_function.symbols[sym_id->value].place;
						if (!param.type.refinement.empty())
						{
							const InstructionId load =
								Emit(VerificationOperation::Load, TypeFor(param.type), origin);
							m_function.instructions[load.value].place = param_place;
							if (InRange(param_place, m_function.places.size()))
								m_function.instructions[load.value].region =
									m_function.places[param_place.value].region;
							EmitRefinementForValue(
								param.type,
								m_function.instructions[load.value].result,
								VerificationInvariantRole::RefinementCheck,
								origin
							);
						}
						if (param.type.kind == Type::Kind::Struct)
						{
							const auto struct_it = m_model.structs.find(param.type.name);
							if (struct_it != m_model.structs.end()
							    && struct_it->second.contains_invariants)
								EmitStructInvariantsForPlace(
									param.type,
									param_place,
									VerificationInvariantRole::StructCheck,
									origin,
									false
								);
						}
					}
				}
			}
			if (m_declaration->ensures.empty() || !HasCurrent())
				return;
			const ValueId saved_result = m_ensures_result_value;
			const bool    saved_body   = m_in_ensures_body;
			m_ensures_result_value     = return_value;
			m_in_ensures_body          = true;
			for (const auto& ensure: m_declaration->ensures)
			{
				const OriginId check_origin =
					NewOrigin(ensure->span, OriginKind::Contract, origin);
				const ValueId condition = LowerExpression(*ensure, check_origin);
				if (HasCurrent())
					Emit(
						VerificationOperation::EnsuresCheck,
						VerificationTypeId::Invalid(),
						check_origin,
						&condition,
						1
					);
			}
			m_in_ensures_body      = saved_body;
			m_ensures_result_value = saved_result;
		}

		void FunctionBuilder::EmitEnsuresContractBlock()
		{
			if (!m_declaration || m_declaration->ensures.empty())
				return;
			const auto symbol = m_model.functions.find(m_symbol_key);
			if (symbol == m_model.functions.end())
				return;
			const BlockId saved_current = m_current;
			const ValueId saved_result  = m_ensures_result_value;
			const bool    saved_body    = m_in_ensures_body;
			const BlockId contract_block = NewBlock("ensures.contract", m_function_origin);
			m_function.ensures_block     = contract_block;
			SetCurrent(contract_block);
			m_in_ensures_body = false;
			if (symbol->second.return_type.kind != Type::Kind::Void)
				m_ensures_result_value = EmitValue(
					VerificationOperation::ReturnResult,
					m_function.return_type,
					m_function_origin
				);
			else
				m_ensures_result_value = ValueId::Invalid();
			for (const auto& ensure: m_declaration->ensures)
			{
				const OriginId clause_origin =
					NewOrigin(ensure->span, OriginKind::Contract, m_function_origin);
				const ValueId condition = LowerExpression(*ensure, clause_origin);
				if (HasCurrent())
					Emit(
						VerificationOperation::EnsuresClause,
						VerificationTypeId::Invalid(),
						clause_origin,
						&condition,
						1
					);
			}
			if (HasCurrent())
				TerminateUnreachable(m_function_origin);
			m_in_ensures_body      = saved_body;
			m_ensures_result_value = saved_result;
			m_current              = saved_current;
		}

		void FunctionBuilder::EmitRefinementForValue(
			const Type&               type,
			ValueId                   value,
			VerificationInvariantRole role,
			OriginId                  origin
		)
		{
			if (type.refinement.empty() || !value || !HasCurrent())
				return;
			std::vector<const TypeAliasSymbol*> chain;
			std::unordered_set<std::string>     visited;
			std::string                         cur = type.refinement;
			while (!cur.empty() && visited.insert(cur).second)
			{
				const auto it = m_model.type_aliases.find(cur);
				if (it == m_model.type_aliases.end())
					break;
				if (it->second.declaration && it->second.declaration->predicate)
					chain.push_back(&it->second);
				cur = it->second.parent_refinement;
			}
			std::reverse(chain.begin(), chain.end());
			for (const TypeAliasSymbol* alias: chain)
			{
				if (!HasCurrent())
					break;
				const std::size_t saved      = m_invariant_bindings.size();
				const OriginId    ref_origin = role == VerificationInvariantRole::Assume
				                                 ? NewOrigin(
													   alias->declaration->predicate->span,
													   OriginKind::Contract,
													   origin
												   )
				                                 : origin;
				m_invariant_bindings.emplace_back(alias->declaration, value);
				if (alias->base_type.IsSequence())
				{
					const InstructionId len_inst = Emit(
						VerificationOperation::Length,
						TypeFor(Type::Integer(64, false, "usize")),
						ref_origin,
						&value,
						1
					);
					m_invariant_bindings.emplace_back(
						&alias->declaration->base_type,
						m_function.instructions[len_inst.value].result
					);
				}
				const ValueId condition =
					LowerExpression(*alias->declaration->predicate, ref_origin);
				m_invariant_bindings.resize(saved);
				if (!HasCurrent() || !condition)
					continue;
				const InstructionId instruction = Emit(
					VerificationOperation::RefinementCheck,
					VerificationTypeId::Invalid(),
					ref_origin,
					&condition,
					1
				);
				m_function.instructions[instruction.value].invariant_role = role;
				m_function.instructions[instruction.value].member         = String(alias->name);
				m_function.instructions[instruction.value].immediate =
					alias->declaration->predicate->span.begin.line;
			}
		}

		void FunctionBuilder::EmitStructInvariantsForValues(
			const StructSymbol&         structure,
			const std::vector<ValueId>& field_values,
			VerificationInvariantRole   role,
			OriginId                    origin
		)
		{
			if (!structure.declaration)
				return;
			const VerificationInvariantRole ref_role =
				role == VerificationInvariantRole::Assume
					? VerificationInvariantRole::Assume
					: VerificationInvariantRole::RefinementCheck;
			const std::size_t field_count =
				std::min(structure.fields.size(), field_values.size());
			for (std::size_t index = 0; index < field_count; ++index)
				if (!structure.fields[index].type.refinement.empty() && field_values[index])
					EmitRefinementForValue(
						structure.fields[index].type,
						field_values[index],
						ref_role,
						origin
					);
			if (structure.declaration->invariants.empty())
				return;
			const std::size_t saved = m_invariant_bindings.size();
			const std::size_t count =
				std::min(structure.declaration->fields.size(), field_values.size());
			for (std::size_t index = 0; index < count; ++index)
				m_invariant_bindings.emplace_back(
					&structure.declaration->fields[index],
					field_values[index]
				);
			for (const auto& invariant: structure.declaration->invariants)
			{
				const OriginId inv_origin =
					role == VerificationInvariantRole::Assume
						? NewOrigin(invariant->span, OriginKind::Contract, origin)
						: origin;
				const ValueId       condition   = LowerExpression(*invariant, inv_origin);
				const InstructionId instruction = Emit(
					VerificationOperation::StructInvariant,
					VerificationTypeId::Invalid(),
					inv_origin,
					&condition,
					1
				);
				m_function.instructions[instruction.value].invariant_role = role;
				m_function.instructions[instruction.value].member         = String(structure.name);
				m_function.instructions[instruction.value].immediate = invariant->span.begin.line;
			}
			m_invariant_bindings.resize(saved);
		}

		void FunctionBuilder::EmitStructInvariantsForPlace(
			const Type&               type,
			PlaceId                   place,
			VerificationInvariantRole role,
			OriginId                  origin,
			bool                      recursive
		)
		{
			if (type.kind != Type::Kind::Struct || !place)
				return;
			const auto found = m_model.structs.find(type.name);
			if (found == m_model.structs.end())
				return;
			const StructSymbol& structure = found->second;
			if (recursive)
			{
				for (const StructFieldSymbol& field: structure.fields)
				{
					const PlaceId child = FieldPlace(place, field.index);
					if (!child)
						continue;
					if (field.type.kind == Type::Kind::Struct)
						EmitStructInvariantsForPlace(field.type, child, role, origin, true);
					if (!field.type.refinement.empty())
					{
						const InstructionId load =
							Emit(VerificationOperation::Load, TypeFor(field.type), origin);
						m_function.instructions[load.value].place = child;
						if (InRange(child, m_function.places.size()))
							m_function.instructions[load.value].region =
								m_function.places[child.value].region;
						EmitRefinementForValue(
							field.type,
							m_function.instructions[load.value].result,
							role == VerificationInvariantRole::Assume
								? VerificationInvariantRole::Assume
								: VerificationInvariantRole::RefinementCheck,
							origin
						);
					}
				}
			}
			if (!structure.has_invariants)
				return;
			std::vector<ValueId> field_values;
			field_values.reserve(structure.fields.size());
			for (const StructFieldSymbol& field: structure.fields)
			{
				const PlaceId       child = FieldPlace(place, field.index);
				const InstructionId load =
					Emit(VerificationOperation::Load, TypeFor(field.type), origin);
				m_function.instructions[load.value].place = child;
				if (InRange(child, m_function.places.size()))
					m_function.instructions[load.value].region =
						m_function.places[child.value].region;
				field_values.push_back(m_function.instructions[load.value].result);
			}
			EmitStructInvariantsForValues(structure, field_values, role, origin);
		}

		void FunctionBuilder::EmitEnclosingStructInvariantChecks(
			const Expr& target,
			OriginId    origin
		)
		{
			const Expr* current = &target;
			while (current && current->kind == Expr::Kind::Member && current->first)
			{
				const ExpressionInfo* base_info = m_model.Get(current->first.get());
				if (base_info && base_info->type.kind == Type::Kind::Struct
				    && IsDirectPlaceChain(*current->first))
				{
					const PlaceId parent_place = PlaceForExpression(*current->first, origin);
					EmitStructInvariantsForPlace(
						base_info->type,
						parent_place,
						VerificationInvariantRole::StructCheck,
						origin,
						false
					);
				}
				current = current->first.get();
			}
		}

		void FunctionBuilder::StoreStructPlace(
			const Type& type,
			PlaceId     target_place,
			ValueId     source_value,
			const Expr* source_expr,
			OriginId    origin
		)
		{
			const auto found = m_model.structs.find(type.name);
			if (found == m_model.structs.end() || !target_place)
				return;
			const StructSymbol& structure = found->second;
			bool          from_aggregate       = false;
			std::uint32_t source_first_operand = 0;
			if (InRange(source_value, m_function.values.size())
			    && InRange(
					m_function.values[source_value.value].definition,
					m_function.instructions.size()
				))
			{
				const VerificationInstruction& def =
					m_function.instructions[m_function.values[source_value.value].definition.value];
				if (def.operation == VerificationOperation::ConstructAggregate
				    && def.operand_count == structure.fields.size())
				{
					from_aggregate       = true;
					source_first_operand = def.first_operand;
				}
			}
			const PlaceId source_place =
				!from_aggregate && source_expr && IsDirectPlaceChain(*source_expr)
					? PlaceForExpression(*source_expr, origin)
					: PlaceId::Invalid();

			for (const StructFieldSymbol& field: structure.fields)
			{
				const PlaceId dst_field = FieldPlace(target_place, field.index);
				if (!dst_field)
					continue;
				ValueId field_value;
				const Expr* field_expr = nullptr;
				if (from_aggregate)
				{
					field_value = m_function.operands[source_first_operand + field.index];
				}
				else if (source_place)
				{
					const PlaceId src_field = FieldPlace(source_place, field.index);
					if (src_field)
					{
						const InstructionId load =
							Emit(VerificationOperation::Load, TypeFor(field.type), origin);
						m_function.instructions[load.value].place = src_field;
						if (InRange(src_field, m_function.places.size()))
							m_function.instructions[load.value].region =
								m_function.places[src_field.value].region;
						field_value = m_function.instructions[load.value].result;
					}
				}
				if (!field_value)
				{
					const InstructionId extract = Emit(
						VerificationOperation::Member,
						TypeFor(field.type),
						origin,
						&source_value,
						1
					);
					m_function.instructions[extract.value].member    = String(field.name);
					m_function.instructions[extract.value].immediate = field.index;
					field_value = m_function.instructions[extract.value].result;
				}
				if (field.type.kind == Type::Kind::Struct)
				{
					if (source_place)
					{
						const PlaceId src_field = FieldPlace(source_place, field.index);
						if (src_field)
						{
							// Copy nested struct fields directly by recursive place copy.
							const VerificationInstruction* nested_def =
								InRange(field_value, m_function.values.size())
								    ? &m_function.instructions
										  [m_function.values[field_value.value].definition.value]
								    : nullptr;
							(void)nested_def;
							auto copy_nested = [&](const auto& self,
							                       const Type& nested_type,
							                       PlaceId     dst_p,
							                       PlaceId     src_p) -> void
							{
								const auto nested_it = m_model.structs.find(nested_type.name);
								if (nested_it == m_model.structs.end())
									return;
								for (const StructFieldSymbol& nf: nested_it->second.fields)
								{
									const PlaceId d = FieldPlace(dst_p, nf.index);
									const PlaceId s = FieldPlace(src_p, nf.index);
									if (!d || !s)
										continue;
									if (nf.type.kind == Type::Kind::Struct)
										self(self, nf.type, d, s);
									else
									{
										const InstructionId l = Emit(
											VerificationOperation::Load,
											TypeFor(nf.type),
											origin
										);
										m_function.instructions[l.value].place = s;
										const ValueId v = m_function.instructions[l.value].result;
										const InstructionId st = Emit(
											VerificationOperation::Store,
											VerificationTypeId::Invalid(),
											origin,
											&v,
											1
										);
										m_function.instructions[st.value].place = d;
										if ((nf.type.kind == Type::Kind::Slice
										     || nf.type.kind == Type::Kind::Pointer)
										    && InRange(d, m_function.places.size())
										    && InRange(s, m_function.places.size()))
										{
											const RegionId dr = m_function.places[d.value].region;
											const RegionId sr = m_function.places[s.value].region;
											if (dr)
											{
												if (sr && sr != dr)
													m_function.region_alias_edges.emplace_back(dr, sr);
												else if (!sr)
													m_function.unknown_alias_regions.push_back(dr);
											}
										}
										AddEffect(
											st,
											VerificationEffect{
												VerificationEffectKind::WritePlace,
												d,
												RegionId::Invalid(),
											}
										);
									}
								}
							};
							copy_nested(copy_nested, field.type, dst_field, src_field);
							continue;
						}
					}
					StoreStructPlace(field.type, dst_field, field_value, field_expr, origin);
				}
				else if (field.type.kind == Type::Kind::Union)
				{
					const PlaceId src_field =
						source_place ? FieldPlace(source_place, field.index) : PlaceId::Invalid();
					StoreUnionPlace(field.type, dst_field, field_value, nullptr, src_field, origin);
				}
				else
				{
					const InstructionId store = Emit(
						VerificationOperation::Store,
						VerificationTypeId::Invalid(),
						origin,
						&field_value,
						1
					);
					m_function.instructions[store.value].place = dst_field;
					if ((field.type.kind == Type::Kind::Slice
					     || field.type.kind == Type::Kind::Pointer)
					    && InRange(dst_field, m_function.places.size()))
					{
						const RegionId dst_reg = m_function.places[dst_field.value].region;
						if (dst_reg)
						{
							RegionId src_reg;
							if (field_expr)
								src_reg = RegionForExpression(*field_expr, origin);
							if (!src_reg && source_place)
							{
								const PlaceId sf = FieldPlace(source_place, field.index);
								if (sf && InRange(sf, m_function.places.size()))
									src_reg = m_function.places[sf.value].region;
							}
							if (!src_reg && InRange(field_value, m_function.values.size()))
							{
								auto val_reg = [&](auto&& self, ValueId v, int d) -> RegionId
								{
									if (d > 8 || !InRange(v, m_function.values.size()))
										return RegionId::Invalid();
									const InstructionId did = m_function.values[v.value].definition;
									if (!InRange(did, m_function.instructions.size()))
										return RegionId::Invalid();
									const VerificationInstruction& def =
										m_function.instructions[did.value];
									if (def.operation == VerificationOperation::Load)
									{
										if (def.region)
											return def.region;
										if (def.place
										    && InRange(def.place, m_function.places.size())
										    && m_function.places[def.place.value].region)
											return m_function.places[def.place.value].region;
									}
									if ((def.operation == VerificationOperation::SubSlice
									     || def.operation == VerificationOperation::Convert)
									    && def.operand_count >= 1
									    && def.first_operand < m_function.operands.size())
									{
										if (def.region)
											return def.region;
										return self(
											self,
											m_function.operands[def.first_operand],
											d + 1
										);
									}
									return RegionId::Invalid();
								};
								src_reg = val_reg(val_reg, field_value, 0);
							}
							if (src_reg && src_reg != dst_reg)
								m_function.region_alias_edges.emplace_back(dst_reg, src_reg);
							else if (!src_reg)
								m_function.unknown_alias_regions.push_back(dst_reg);
						}
					}
					AddEffect(
						store,
						VerificationEffect{
							VerificationEffectKind::WritePlace,
							dst_field,
							RegionId::Invalid(),
						}
					);
				}
			}

			const InstructionId root_store = Emit(
				VerificationOperation::Store,
				VerificationTypeId::Invalid(),
				origin,
				&source_value,
				1
			);
			m_function.instructions[root_store.value].place = target_place;
			m_function.instructions[root_store.value].region =
				m_function.places[target_place.value].region;
			AddEffect(
				root_store,
				VerificationEffect{
					VerificationEffectKind::WritePlace,
					target_place,
					m_function.instructions[root_store.value].region,
				}
			);
			if (!from_aggregate && !source_place && structure.contains_invariants)
				EmitStructInvariantsForPlace(
					type,
					target_place,
					VerificationInvariantRole::Assume,
					origin,
					true
				);
		}

		void FunctionBuilder::CopyAggregatePlace(
			const Type& type,
			PlaceId     dst_place,
			PlaceId     src_place,
			OriginId    origin
		)
		{
			if (!dst_place || !src_place)
				return;
			if (type.kind == Type::Kind::Struct)
			{
				const auto found = m_model.structs.find(type.name);
				if (found == m_model.structs.end())
					return;
				for (const StructFieldSymbol& field: found->second.fields)
				{
					const PlaceId d = FieldPlace(dst_place, field.index);
					const PlaceId s = FieldPlace(src_place, field.index);
					if (!d || !s)
						continue;
					if (field.type.kind == Type::Kind::Struct
					    || field.type.kind == Type::Kind::Union)
						CopyAggregatePlace(field.type, d, s, origin);
					else
					{
						const InstructionId load =
							Emit(VerificationOperation::Load, TypeFor(field.type), origin);
						m_function.instructions[load.value].place = s;
						const ValueId       val = m_function.instructions[load.value].result;
						const InstructionId st  = Emit(
                            VerificationOperation::Store,
                            VerificationTypeId::Invalid(),
                            origin,
                            &val,
                            1
                        );
						m_function.instructions[st.value].place = d;
						if ((field.type.kind == Type::Kind::Slice
						     || field.type.kind == Type::Kind::Pointer)
						    && InRange(d, m_function.places.size())
						    && InRange(s, m_function.places.size()))
						{
							const RegionId dr = m_function.places[d.value].region;
							const RegionId sr = m_function.places[s.value].region;
							if (dr)
							{
								if (sr && sr != dr)
									m_function.region_alias_edges.emplace_back(dr, sr);
								else if (!sr)
									m_function.unknown_alias_regions.push_back(dr);
							}
						}
						AddEffect(
							st,
							VerificationEffect{
								VerificationEffectKind::WritePlace,
								d,
								RegionId::Invalid(),
							}
						);
					}
				}
			}
			else if (type.kind == Type::Kind::Union)
			{
				const auto found = m_model.unions.find(type.name);
				if (found == m_model.unions.end())
					return;
				const UnionSymbol& tagged = found->second;
				const Type         tag_type =
					Type::Integer(tagged.tag_bit_width, false, "u" + std::to_string(tagged.tag_bit_width));
				const PlaceId dst_tag = FieldPlace(dst_place, 0);
				const PlaceId src_tag = FieldPlace(src_place, 0);
				if (dst_tag && src_tag)
				{
					const InstructionId load =
						Emit(VerificationOperation::Load, TypeFor(tag_type), origin);
					m_function.instructions[load.value].place = src_tag;
					const ValueId       val = m_function.instructions[load.value].result;
					const InstructionId st  = Emit(
                        VerificationOperation::Store,
                        VerificationTypeId::Invalid(),
                        origin,
                        &val,
                        1
                    );
					m_function.instructions[st.value].place = dst_tag;
					AddEffect(
						st,
						VerificationEffect{
							VerificationEffectKind::WritePlace,
							dst_tag,
							RegionId::Invalid(),
						}
					);
				}
				for (const UnionVariantSymbol& variant: tagged.variants)
				{
					if (variant.type.kind == Type::Kind::Void)
						continue;
					const PlaceId d = FieldPlace(dst_place, 1u + variant.tag);
					const PlaceId s = FieldPlace(src_place, 1u + variant.tag);
					if (!d || !s)
						continue;
					if (variant.type.kind == Type::Kind::Struct
					    || variant.type.kind == Type::Kind::Union)
						CopyAggregatePlace(variant.type, d, s, origin);
					else
					{
						const InstructionId load =
							Emit(VerificationOperation::Load, TypeFor(variant.type), origin);
						m_function.instructions[load.value].place = s;
						const ValueId       val = m_function.instructions[load.value].result;
						const InstructionId st  = Emit(
                            VerificationOperation::Store,
                            VerificationTypeId::Invalid(),
                            origin,
                            &val,
                            1
                        );
						m_function.instructions[st.value].place = d;
						if ((variant.type.kind == Type::Kind::Slice
						     || variant.type.kind == Type::Kind::Pointer)
						    && InRange(d, m_function.places.size())
						    && InRange(s, m_function.places.size()))
						{
							const RegionId dr = m_function.places[d.value].region;
							const RegionId sr = m_function.places[s.value].region;
							if (dr)
							{
								if (sr && sr != dr)
									m_function.region_alias_edges.emplace_back(dr, sr);
								else if (!sr)
									m_function.unknown_alias_regions.push_back(dr);
							}
						}
						AddEffect(
							st,
							VerificationEffect{
								VerificationEffectKind::WritePlace,
								d,
								RegionId::Invalid(),
							}
						);
					}
				}
			}
		}

		void FunctionBuilder::StoreUnionPlace(
			const Type& type,
			PlaceId     target_place,
			ValueId     source_value,
			const Expr* source_expr,
			PlaceId     explicit_source_place,
			OriginId    origin
		)
		{
			const auto found = m_model.unions.find(type.name);
			if (found == m_model.unions.end() || !target_place)
				return;
			const UnionSymbol& tagged = found->second;
			const Type         tag_type =
				Type::Integer(tagged.tag_bit_width, false, "u" + std::to_string(tagged.tag_bit_width));
			const PlaceId tag_place = FieldPlace(target_place, 0);

			bool          from_construct_union = false;
			std::uint32_t construct_tag        = 0;
			std::uint32_t construct_op_count   = 0;
			std::uint32_t construct_first_op   = 0;
			if (InRange(source_value, m_function.values.size())
			    && InRange(
					m_function.values[source_value.value].definition,
					m_function.instructions.size()
				))
			{
				const VerificationInstruction& def =
					m_function.instructions[m_function.values[source_value.value].definition.value];
				if (def.operation == VerificationOperation::ConstructUnion)
				{
					from_construct_union = true;
					construct_tag        = static_cast<std::uint32_t>(def.immediate);
					construct_op_count   = def.operand_count;
					construct_first_op   = def.first_operand;
				}
			}
			const PlaceId source_place =
				explicit_source_place
					? explicit_source_place
					: (source_expr && IsDirectPlaceChain(*source_expr)
					       ? PlaceForExpression(*source_expr, origin)
					       : PlaceId::Invalid());

			if (from_construct_union)
			{
				const std::uint32_t tag = construct_tag;
				if (tag_place)
				{
					const InstructionId tag_const =
						Emit(VerificationOperation::IntegerConstant, TypeFor(tag_type), origin);
					m_function.instructions[tag_const.value].immediate = tag;
					const ValueId       tag_val = m_function.instructions[tag_const.value].result;
					const InstructionId st      = Emit(
                        VerificationOperation::Store,
                        VerificationTypeId::Invalid(),
                        origin,
                        &tag_val,
                        1
                    );
					m_function.instructions[st.value].place = tag_place;
					AddEffect(
						st,
						VerificationEffect{
							VerificationEffectKind::WritePlace,
							tag_place,
							RegionId::Invalid(),
						}
					);
				}
				if (tag < tagged.variants.size()
				    && tagged.variants[tag].type.kind != Type::Kind::Void
				    && construct_op_count == 1)
				{
					const PlaceId payload_place = FieldPlace(target_place, 1u + tag);
					const ValueId payload_val   = m_function.operands[construct_first_op];
					const Type&   payload_type  = tagged.variants[tag].type;
					if (payload_place)
					{
						if (payload_type.kind == Type::Kind::Struct)
							StoreStructPlace(payload_type, payload_place, payload_val, nullptr, origin);
						else if (payload_type.kind == Type::Kind::Union)
							StoreUnionPlace(
								payload_type,
								payload_place,
								payload_val,
								nullptr,
								PlaceId::Invalid(),
								origin
							);
						else
						{
							const InstructionId st = Emit(
								VerificationOperation::Store,
								VerificationTypeId::Invalid(),
								origin,
								&payload_val,
								1
							);
							m_function.instructions[st.value].place = payload_place;
							if ((payload_type.kind == Type::Kind::Slice
							     || payload_type.kind == Type::Kind::Pointer)
							    && InRange(payload_place, m_function.places.size()))
							{
								const RegionId dst_reg =
									m_function.places[payload_place.value].region;
								if (dst_reg)
								{
									auto val_reg = [&](auto&& self, ValueId v, int d) -> RegionId
									{
										if (d > 8 || !InRange(v, m_function.values.size()))
											return RegionId::Invalid();
										const InstructionId did =
											m_function.values[v.value].definition;
										if (!InRange(did, m_function.instructions.size()))
											return RegionId::Invalid();
										const VerificationInstruction& def =
											m_function.instructions[did.value];
										if (def.operation == VerificationOperation::Load)
										{
											if (def.region)
												return def.region;
											if (def.place
											    && InRange(def.place, m_function.places.size())
											    && m_function.places[def.place.value].region)
												return m_function.places[def.place.value].region;
										}
										if ((def.operation == VerificationOperation::SubSlice
										     || def.operation == VerificationOperation::Convert)
										    && def.operand_count >= 1
										    && def.first_operand < m_function.operands.size())
										{
											if (def.region)
												return def.region;
											return self(
												self,
												m_function.operands[def.first_operand],
												d + 1
											);
										}
										return RegionId::Invalid();
									};
									const RegionId src_reg = val_reg(val_reg, payload_val, 0);
									if (src_reg && src_reg != dst_reg)
										m_function.region_alias_edges.emplace_back(
											dst_reg,
											src_reg
										);
									else if (!src_reg)
										m_function.unknown_alias_regions.push_back(dst_reg);
								}
							}
							AddEffect(
								st,
								VerificationEffect{
									VerificationEffectKind::WritePlace,
									payload_place,
									RegionId::Invalid(),
								}
							);
						}
					}
				}
			}
			else if (source_place)
			{
				CopyAggregatePlace(type, target_place, source_place, origin);
			}
			else
			{
				if (tag_place)
				{
					const ValueId tag_val = EmitValue(
						VerificationOperation::UnionTag,
						TypeFor(tag_type),
						origin,
						&source_value,
						1
					);
					const InstructionId st = Emit(
						VerificationOperation::Store,
						VerificationTypeId::Invalid(),
						origin,
						&tag_val,
						1
					);
					m_function.instructions[st.value].place = tag_place;
					AddEffect(
						st,
						VerificationEffect{
							VerificationEffectKind::WritePlace,
							tag_place,
							RegionId::Invalid(),
						}
					);
				}
				for (const UnionVariantSymbol& variant: tagged.variants)
				{
					if (variant.type.kind == Type::Kind::Void)
						continue;
					const PlaceId payload_place = FieldPlace(target_place, 1u + variant.tag);
					if (!payload_place)
						continue;
					const InstructionId extract = Emit(
						VerificationOperation::UnionPayload,
						TypeFor(variant.type),
						origin,
						&source_value,
						1
					);
					m_function.instructions[extract.value].immediate = variant.tag;
					const ValueId payload_val = m_function.instructions[extract.value].result;
					if (variant.type.kind == Type::Kind::Struct)
						StoreStructPlace(variant.type, payload_place, payload_val, nullptr, origin);
					else if (variant.type.kind == Type::Kind::Union)
						StoreUnionPlace(
							variant.type,
							payload_place,
							payload_val,
							nullptr,
							PlaceId::Invalid(),
							origin
						);
					else
					{
						const InstructionId st = Emit(
							VerificationOperation::Store,
							VerificationTypeId::Invalid(),
							origin,
							&payload_val,
							1
						);
						m_function.instructions[st.value].place = payload_place;
						AddEffect(
							st,
							VerificationEffect{
								VerificationEffectKind::WritePlace,
								payload_place,
								RegionId::Invalid(),
							}
						);
					}
				}
			}

			const InstructionId root_store = Emit(
				VerificationOperation::Store,
				VerificationTypeId::Invalid(),
				origin,
				&source_value,
				1
			);
			m_function.instructions[root_store.value].place = target_place;
			m_function.instructions[root_store.value].region =
				m_function.places[target_place.value].region;
			AddEffect(
				root_store,
				VerificationEffect{
					VerificationEffectKind::WritePlace,
					target_place,
					m_function.instructions[root_store.value].region,
				}
			);
		}

		void FunctionBuilder::AddRecursivePlaceWriteEffects(
			InstructionId instruction,
			PlaceId       place,
			RegionId      region
		)
		{
			AddEffect(
				instruction,
				VerificationEffect{VerificationEffectKind::WritePlace, place, region}
			);
			for (std::size_t index = 0; index < m_function.places.size(); ++index)
			{
				if (m_function.places[index].parent == place)
					AddRecursivePlaceWriteEffects(
						instruction,
						PlaceId::FromIndex(static_cast<std::uint32_t>(index)),
						RegionId::Invalid()
					);
			}
		}

		void FunctionBuilder::RegisterLabels(const Stmt* statement)
		{
			if (!statement)
				return;
			if (statement->kind == Stmt::Kind::Label)
			{
				const OriginId origin = NewOrigin(
					statement->span,
					OriginKind::Statement,
					m_function_origin
				);
				m_labels.Insert(statement, NewBlock("label", origin));
			}
			for (const auto& child: statement->statements)
				RegisterLabels(child.get());
			for (const auto& arm: statement->arms)
				RegisterLabels(arm.get());
			RegisterLabels(statement->initializer.get());
			RegisterLabels(statement->iteration.get());
			RegisterLabels(statement->then_branch.get());
			RegisterLabels(statement->else_branch.get());
		}

		VerificationOperation FunctionBuilder::UnaryOperation(const Expr& expression) const
		{
			const ExpressionInfo* operand = m_model.Get(expression.first.get());
			if (operand && (operand->type.IsConcreteFloat() || operand->type.IsFloatVector()))
				return expression.text == "-" ? VerificationOperation::FloatingNegate
				                              : VerificationOperation::Invalid;
			if (expression.text == "!")
				return VerificationOperation::LogicalNot;
			if (expression.text == "~")
				return VerificationOperation::BitNot;
			if (expression.text == "-")
				return m_wrapping_depth == 0 ? VerificationOperation::CheckedNegate
				                             : VerificationOperation::WrappingNegate;
			if (expression.text == "*" || expression.text == "&")
				return VerificationOperation::RawPointer;
			return VerificationOperation::Invalid;
		}

		VerificationOperation FunctionBuilder::BinaryOperation(const Expr& expression) const
		{
			const ExpressionInfo* left = m_model.Get(expression.first.get());
			if (left && (left->type.IsConcreteFloat() || left->type.IsFloatVector()))
				return FloatingBinaryOperation(expression.text);
			if (expression.text == "+")
				return m_wrapping_depth == 0 ? VerificationOperation::CheckedAdd
				                             : VerificationOperation::WrappingAdd;
			if (expression.text == "-")
				return m_wrapping_depth == 0 ? VerificationOperation::CheckedSubtract
				                             : VerificationOperation::WrappingSubtract;
			if (expression.text == "*")
				return m_wrapping_depth == 0 ? VerificationOperation::CheckedMultiply
				                             : VerificationOperation::WrappingMultiply;
			if (expression.text == "/") return VerificationOperation::Divide;
			if (expression.text == "%") return VerificationOperation::Remainder;
			if (expression.text == "&") return VerificationOperation::BitAnd;
			if (expression.text == "|") return VerificationOperation::BitOr;
			if (expression.text == "^") return VerificationOperation::BitXor;
			if (expression.text == "<<")
				return m_wrapping_depth == 0 ? VerificationOperation::CheckedShiftLeft
				                             : VerificationOperation::WrappingShiftLeft;
			if (expression.text == ">>") return VerificationOperation::ShiftRight;
			if (expression.text == "==") return VerificationOperation::Equal;
			if (expression.text == "!=") return VerificationOperation::NotEqual;
			if (expression.text == "<") return VerificationOperation::Less;
			if (expression.text == "<=") return VerificationOperation::LessEqual;
			if (expression.text == ">") return VerificationOperation::Greater;
			if (expression.text == ">=") return VerificationOperation::GreaterEqual;
			return VerificationOperation::Invalid;
		}

		ValueId FunctionBuilder::LowerShortCircuit(const Expr& expression, OriginId origin)
		{
			const ValueId left = LowerExpression(*expression.first, origin);
			const InstructionId constant_instruction = Emit(
				VerificationOperation::BoolConstant,
				TypeFor(expression),
				origin
			);
			m_function.instructions[constant_instruction.value].immediate =
				expression.text == "||" ? 1 : 0;
			const ValueId constant = m_function.instructions[constant_instruction.value].result;
			const BlockId left_end = m_current;
			const BlockId right_block = NewBlock("short_circuit.rhs", origin);
			const BlockId merge_block = NewBlock("short_circuit.merge", origin);
			if (expression.text == "&&")
				TerminateBranch(left, right_block, merge_block, origin);
			else
				TerminateBranch(left, merge_block, right_block, origin);

			SetCurrent(right_block);
			const ValueId right = LowerExpression(*expression.second, origin);
			const BlockId right_end = m_current;
			TerminateJump(merge_block, VerificationEdgeKind::Normal, origin);

			SetCurrent(merge_block);
			const VerificationPhiInput inputs[] = {
				{left_end, constant},
				{right_end, right},
			};
			return EmitPhi(TypeFor(expression), origin, inputs, 2);
		}

		ValueId FunctionBuilder::LowerConditional(const Expr& expression, OriginId origin)
		{
			if (const ExpressionInfo* cond_info = m_model.Get(expression.first.get());
			    cond_info && cond_info->comptime_bool.has_value())
			{
				return LowerExpression(
					*cond_info->comptime_bool ? *expression.second : *expression.third,
					origin
				);
			}
			const ValueId condition = LowerCondition(*expression.first, origin);
			const BlockId branch_block = m_current;
			const BlockId then_block = NewBlock("conditional.then", origin);
			const BlockId else_block = NewBlock("conditional.else", origin);
			const BlockId merge_block = NewBlock("conditional.merge", origin);
			TerminateBranch(
				condition,
				then_block,
				else_block,
				origin,
				!m_in_ensures_body && !m_in_old
			);

			SetCurrent(then_block);
			const ValueId then_value = LowerExpression(*expression.second, origin);
			const BlockId then_end = m_current;
			TerminateJump(merge_block, VerificationEdgeKind::Normal, origin);
			SetCurrent(else_block);
			const ValueId else_value = LowerExpression(*expression.third, origin);
			const BlockId else_end = m_current;
			TerminateJump(merge_block, VerificationEdgeKind::Normal, origin);

			SetCurrent(merge_block);
			const VerificationPhiInput inputs[] = {
				{then_end, then_value},
				{else_end, else_value},
			};
			const ValueId phi = EmitPhi(TypeFor(expression), origin, inputs, 2);
			if (InRange(phi, m_function.values.size())
			    && InRange(m_function.values[phi.value].definition, m_function.instructions.size()))
				m_function.instructions[m_function.values[phi.value].definition.value].sub_block =
					branch_block;
			return phi;
		}

		void FunctionBuilder::AddCallEffects(
			InstructionId         instruction,
			const Expr&           expression,
			const FunctionSymbol* callee,
			OriginId              origin
		)
		{
			(void)origin;
			if (!callee)
			{
				AddEffect(
					instruction,
					VerificationEffect{
						VerificationEffectKind::UnknownWrite,
						PlaceId::Invalid(),
						RegionId::Invalid(),
					}
				);
				return;
			}
			const std::size_t count = std::min(callee->parameters.size(), expression.arguments.size());
			for (std::size_t index = 0; index < count; ++index)
			{
				const ParameterSymbol& parameter = callee->parameters[index];
				const Expr& argument = *expression.arguments[index];
				const PlaceId place   = PlaceForExpression(argument, origin);
				const RegionId region = RegionForExpression(argument, origin);
				const bool callee_modifies =
					!callee->has_modifies || callee->ModifiesParam(index);
				if (parameter.out && callee_modifies)
				{
					if (!place)
						AddEffect(
							instruction,
							VerificationEffect{
								VerificationEffectKind::UnknownWrite,
								place,
								UnknownRegion(origin),
							}
						);
					else if (IsDirectPlaceChain(argument))
					{
						AddRecursivePlaceWriteEffects(instruction, place, region);
						// If an `out` slice/pointer/view-aggregate parameter is written by
						// the callee, it may now alias any other slice/array/aggregate
						// argument passed into the call (or an unknown region if any
						// argument has no concrete region or is a nested view container).
						if (TypeContainsSliceOrPointer(parameter.type, m_model) && region)
						{
							bool linked_unknown = callee->is_extern;
							for (std::size_t other = 0; other < count; ++other)
							{
								if (other == index)
									continue;
								const Expr& other_arg = *expression.arguments[other];
								const ExpressionInfo* oi = m_model.Get(&other_arg);
								if (!oi)
									continue;
								const bool carries_mem =
									TypeContainsSliceOrPointer(oi->type, m_model)
									|| oi->type.kind == Type::Kind::Array
									|| oi->type.kind == Type::Kind::DynamicArray;
								if (!carries_mem)
									continue;
								if (TypeHasNestedMutableViewOrPointer(oi->type, m_model))
								{
									linked_unknown = true;
									continue;
								}
								const RegionId oreg = RegionForExpression(other_arg, origin);
								if (oreg && oreg != region)
									m_function.region_alias_edges.emplace_back(region, oreg);
								else if (!oreg)
									linked_unknown = true;
							}
							if (linked_unknown)
								m_function.unknown_alias_regions.push_back(region);
						}
					}
					else
					{
						const RegionId write_reg = TargetWriteRegion(argument, origin);
						if (write_reg)
							AddEffect(
								instruction,
								VerificationEffect{
									VerificationEffectKind::WriteRegion,
									place,
									write_reg,
								}
							);
						else
						{
							AddEffect(
								instruction,
								VerificationEffect{
									VerificationEffectKind::UnknownWrite,
									place,
									UnknownRegion(origin),
								}
							);
							for (PlaceId escaped: m_address_taken_places)
								AddRecursivePlaceWriteEffects(
									instruction,
									escaped,
									RegionId::Invalid()
								);
						}
					}
				}
				const bool has_mut_view = TypeContainsMutableViewOrPointer(parameter.type, m_model);
				const bool has_mut_ptr  = TypeContainsMutablePointer(parameter.type, m_model);
				const bool has_nested_mut_view =
					TypeHasNestedMutableViewOrPointer(parameter.type, m_model);
				if (parameter.type.kind != Type::Kind::Slice
				    && parameter.type.kind != Type::Kind::Pointer)
				{
					if (!callee_modifies || !has_mut_view)
						continue;
					if (has_nested_mut_view || has_mut_ptr)
					{
						if (region)
							AddEffect(
								instruction,
								VerificationEffect{
									VerificationEffectKind::WriteRegion,
									place,
									region,
								}
							);
						AddEffect(
							instruction,
							VerificationEffect{
								m_unsafe_depth > 0 ? VerificationEffectKind::UnknownWrite
								                   : VerificationEffectKind::WriteRegion,
								place,
								UnknownRegion(origin),
							}
						);
						for (PlaceId escaped: m_address_taken_places)
							AddRecursivePlaceWriteEffects(
								instruction,
								escaped,
								RegionId::Invalid()
							);
						continue;
					}
					bool any_unknown = false;
					auto collect_lit_regions = [&](const auto& self, const Expr& e) -> void
					{
						if (e.kind == Expr::Kind::CompoundLiteral)
						{
							for (const Expr::InitializerItem& item: e.initializers)
							{
								if (!item.value)
									continue;
								const ExpressionInfo* vi = m_model.Get(item.value.get());
								if (!vi)
									continue;
								const bool may_mut =
									TypeContainsMutableViewOrPointer(vi->type, m_model)
									|| vi->type.kind == Type::Kind::Array
									|| vi->type.kind == Type::Kind::DynamicArray;
								if (!may_mut)
									continue;
								if (item.value->kind == Expr::Kind::CompoundLiteral)
									self(self, *item.value);
								else if (const RegionId r = RegionForExpression(*item.value, origin))
									AddEffect(
										instruction,
										VerificationEffect{
											VerificationEffectKind::WriteRegion,
											PlaceForExpression(*item.value, origin),
											r,
										}
									);
								else
									any_unknown = true;
							}
							return;
						}
						if (const RegionId r = RegionForExpression(e, origin))
							AddEffect(
								instruction,
								VerificationEffect{
									VerificationEffectKind::WriteRegion,
									PlaceForExpression(e, origin),
									r,
								}
							);
						else
							any_unknown = true;
					};
					collect_lit_regions(collect_lit_regions, argument);
					if (any_unknown)
					{
						AddEffect(
							instruction,
							VerificationEffect{
								VerificationEffectKind::UnknownWrite,
								place,
								UnknownRegion(origin),
							}
						);
						for (PlaceId escaped: m_address_taken_places)
							AddRecursivePlaceWriteEffects(
								instruction,
								escaped,
								RegionId::Invalid()
							);
					}
					continue;
				}
				if (parameter.type.kind == Type::Kind::Pointer && !parameter.type.is_const
				    && callee_modifies && argument.kind == Expr::Kind::Unary
				    && argument.text == "&" && argument.first)
				{
					const PlaceId  addr_place  = PlaceForExpression(*argument.first, origin);
					const RegionId addr_region = RegionForExpression(*argument.first, origin);
					if (addr_place)
						AddRecursivePlaceWriteEffects(instruction, addr_place, addr_region);
				}
				RegionId effective_region = region;
				if (!effective_region && parameter.type.kind == Type::Kind::Pointer
				    && argument.kind == Expr::Kind::Call && argument.first
				    && argument.first->kind == Expr::Kind::Name
				    && argument.first->text == "raw_ptr" && argument.arguments.size() == 1)
				{
					effective_region = RegionForExpression(*argument.arguments[0], origin);
				}
				if ((parameter.type.is_const && !has_mut_view) || !callee_modifies)
					AddEffect(
						instruction,
						VerificationEffect{
							VerificationEffectKind::ReadRegion,
							place,
							effective_region ? effective_region : UnknownRegion(origin),
						}
					);
				else if (parameter.type.kind == Type::Kind::Pointer || has_nested_mut_view)
				{
					// A mutable raw pointer or nested mutable view container (e.g. `u8[][]`,
					// `Box[]`) can mutate memory reachable via inner slices/pointers or
					// address-taken locals.
					if (effective_region)
						AddEffect(
							instruction,
							VerificationEffect{
								VerificationEffectKind::WriteRegion,
								place,
								effective_region,
							}
						);
					if (has_nested_mut_view || has_mut_ptr || m_unsafe_depth > 0
					    || callee->is_unsafe || callee->is_extern || !effective_region)
						AddEffect(
							instruction,
							VerificationEffect{
								m_unsafe_depth > 0 ? VerificationEffectKind::UnknownWrite
								                   : VerificationEffectKind::WriteRegion,
								place,
								UnknownRegion(origin),
							}
						);
					for (PlaceId escaped: m_address_taken_places)
						AddRecursivePlaceWriteEffects(instruction, escaped, RegionId::Invalid());
				}
				else if (effective_region)
					AddEffect(
						instruction,
						VerificationEffect{
							VerificationEffectKind::WriteRegion,
							place,
							effective_region,
						}
					);
				else
				{
					AddEffect(
						instruction,
						VerificationEffect{
							VerificationEffectKind::UnknownWrite,
							place,
							UnknownRegion(origin),
						}
					);
					for (PlaceId escaped: m_address_taken_places)
						AddRecursivePlaceWriteEffects(instruction, escaped, RegionId::Invalid());
				}
			}
			// An `extern` function without an explicit `modifies` clause (or any
			// `extern unsafe` function) may mutate previously escaped `&local`
			// pointers or arbitrary C memory.
			if (callee->is_extern && (!callee->has_modifies || callee->is_unsafe))
			{
				if (m_unsafe_depth > 0 && callee->is_unsafe)
					AddEffect(
						instruction,
						VerificationEffect{
							VerificationEffectKind::UnknownWrite,
							PlaceId::Invalid(),
							UnknownRegion(origin),
						}
					);
				for (PlaceId escaped: m_address_taken_places)
				{
					const RegionId escaped_reg =
						InRange(escaped, m_function.places.size())
							? m_function.places[escaped.value].region
							: RegionId::Invalid();
					AddRecursivePlaceWriteEffects(instruction, escaped, escaped_reg);
				}
			}
		}

		ValueId FunctionBuilder::LowerCall(const Expr& expression, OriginId origin)
		{
			const ExpressionInfo* info         = m_model.Get(&expression);
			const auto*           declaration  = info ? static_cast<const FunctionDecl*>(info->symbol) : nullptr;
			const bool            is_type_conv = info && info->is_type_conversion;
			const bool            skip_first_type_arg =
				!declaration && !is_type_conv && expression.first
				&& expression.first->kind == Expr::Kind::Name
				&& (expression.first->text == "vload"
				    || expression.first->text == "vload_bytes"
				    || expression.first->text == "vload_partial"
				    || expression.first->text == "vcast"
				    || expression.first->text == "vbitcast"
				    || expression.first->text == "vmask_first"
				    || expression.first->text == "vmask_from_bits"
				    || (expression.arguments.size() == 1 && expression.arguments[0]
				        && expression.arguments[0]->kind == Expr::Kind::String
				        && (IsUnshadowedBuiltinCall(m_model, &expression, "cpu_has")
				            || IsUnshadowedBuiltinCall(m_model, &expression, "target_has"))));
			std::vector<ValueId> arguments;
			arguments.reserve(expression.arguments.size());
			for (std::size_t ai = 0; ai < expression.arguments.size(); ++ai)
			{
				if (ai == 0 && skip_first_type_arg)
					arguments.push_back(ValueId::Invalid());
				else
					arguments.push_back(LowerExpression(*expression.arguments[ai], origin));
			}

			if (!declaration)
			{
				if (!is_type_conv && expression.first && expression.first->kind == Expr::Kind::Name)
				{
					const std::string& fn_name = expression.first->text;
					if (arguments.size() == 1)
					{
						if (fn_name == "finite")
							return EmitValue(
								VerificationOperation::FloatingIsFinite,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "trunc")
							return EmitValue(
								VerificationOperation::FloatingTrunc,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "floor")
							return EmitValue(
								VerificationOperation::FloatingFloor,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "ceil")
							return EmitValue(
								VerificationOperation::FloatingCeil,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "round")
							return EmitValue(
								VerificationOperation::FloatingRound,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "raw_ptr" && info && info->type.kind == Type::Kind::Pointer)
							return EmitValue(
								VerificationOperation::RawPointer,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "ctz32" || fn_name == "ctz64")
							return EmitValue(
								VerificationOperation::CountTrailingZeros,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "clz32" || fn_name == "clz64")
							return EmitValue(
								VerificationOperation::CountLeadingZeros,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "popcnt32" || fn_name == "popcnt64")
							return EmitValue(
								VerificationOperation::PopCount,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "bswap16" || fn_name == "bswap32" || fn_name == "bswap64")
							return EmitValue(
								VerificationOperation::ByteSwap,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (fn_name == "bitreverse32" || fn_name == "bitreverse64")
							return EmitValue(
								VerificationOperation::BitReverse,
								TypeFor(expression),
								origin,
								arguments.data(),
								1
							);
						if (IsUnshadowedBuiltinCall(m_model, &expression, "cfg") && info
						    && info->comptime_bool.has_value())
						{
							const InstructionId bc = Emit(
								VerificationOperation::BoolConstant,
								TypeFor(expression),
								origin
							);
							m_function.instructions[bc.value].immediate =
								*info->comptime_bool ? 1 : 0;
							return m_function.instructions[bc.value].result;
						}
					}
					if ((fn_name == "load_le16" || fn_name == "load_le32" || fn_name == "load_le64"
					     || fn_name == "load_be16" || fn_name == "load_be32"
					     || fn_name == "load_be64")
					    && arguments.size() == 2)
					{
						const std::uint64_t width =
							(fn_name == "load_le64" || fn_name == "load_be64") ? 8
							: (fn_name == "load_le32" || fn_name == "load_be32") ? 4
							                                                     : 2;
						const Type          usize_ty = Type::Integer(64, false, "usize");
						const InstructionId w_const =
							Emit(VerificationOperation::IntegerConstant, TypeFor(usize_ty), origin);
						m_function.instructions[w_const.value].immediate = width;
						const ValueId add_ops[2] = {
							arguments[1],
							m_function.instructions[w_const.value].result
						};
						const ValueId end = EmitValue(
							VerificationOperation::CheckedAdd,
							TypeFor(usize_ty),
							origin,
							add_ops,
							2
						);
						const Type          slice_ty   = Type::Slice(Type::Integer(8, false, "u8"), true);
						const ValueId       sub_ops[3] = {arguments[0], arguments[1], end};
						const InstructionId sub        = Emit(
                            VerificationOperation::SubSlice,
                            TypeFor(slice_ty),
                            origin,
                            sub_ops,
                            3
                        );
						const RegionId reg =
							RegionForExpression(*expression.arguments[0], origin);
						m_function.instructions[sub.value].region = reg;
						const InstructionId ld = Emit(
							VerificationOperation::WideLoad,
							TypeFor(expression),
							origin,
							arguments.data(),
							2
						);
						m_function.instructions[ld.value].region = reg;
						if (reg)
							AddEffect(
								ld,
								VerificationEffect{
									VerificationEffectKind::ReadRegion,
									PlaceId::Invalid(),
									reg,
								}
							);
						return m_function.instructions[ld.value].result;
					}
					if ((fn_name == "store_le16" || fn_name == "store_le32"
					     || fn_name == "store_le64" || fn_name == "store_be16"
					     || fn_name == "store_be32" || fn_name == "store_be64")
					    && arguments.size() == 3)
					{
						const std::uint64_t width =
							(fn_name == "store_le64" || fn_name == "store_be64") ? 8
							: (fn_name == "store_le32" || fn_name == "store_be32") ? 4
							                                                       : 2;
						const Type          usize_ty = Type::Integer(64, false, "usize");
						const InstructionId w_const =
							Emit(VerificationOperation::IntegerConstant, TypeFor(usize_ty), origin);
						m_function.instructions[w_const.value].immediate = width;
						const ValueId add_ops[2] = {
							arguments[1],
							m_function.instructions[w_const.value].result
						};
						const ValueId end = EmitValue(
							VerificationOperation::CheckedAdd,
							TypeFor(usize_ty),
							origin,
							add_ops,
							2
						);
						const Type          slice_ty   = Type::Slice(Type::Integer(8, false, "u8"), false);
						const ValueId       sub_ops[3] = {arguments[0], arguments[1], end};
						const InstructionId sub        = Emit(
                            VerificationOperation::SubSlice,
                            TypeFor(slice_ty),
                            origin,
                            sub_ops,
                            3
                        );
						const RegionId reg =
							RegionForExpression(*expression.arguments[0], origin);
						m_function.instructions[sub.value].region = reg;
						const InstructionId st = Emit(
							VerificationOperation::Discard,
							VerificationTypeId::Invalid(),
							origin,
							arguments.data(),
							3
						);
						if (reg)
							AddEffect(
								st,
								VerificationEffect{
									VerificationEffectKind::WriteRegion,
									PlaceId::Invalid(),
									reg,
								}
							);
						else
							AddEffect(
								st,
								VerificationEffect{
									VerificationEffectKind::UnknownWrite,
									PlaceId::Invalid(),
									RegionId::Invalid(),
								}
							);
						return ValueId::Invalid();
					}
					// Pass 9b: Portable assembly builtin lowering
					if ((fn_name == "addc_u32" || fn_name == "addc_u64" || fn_name == "subb_u32"
					     || fn_name == "subb_u64")
					    && arguments.size() == 4)
					{
						const bool is_sub = (fn_name == "subb_u32" || fn_name == "subb_u64");
						const InstructionId ins = Emit(
							is_sub ? VerificationOperation::SubWithBorrow
							       : VerificationOperation::AddWithCarry,
							TypeFor(expression),
							origin,
							arguments.data(),
							3
						);
						const bool    direct_out = IsDirectPlaceChain(*expression.arguments[3]);
						const PlaceId out_p      = direct_out
						                             ? PlaceForExpression(*expression.arguments[3], origin)
						                             : PlaceId::Invalid();
						if (out_p)
						{
							// Emit an opaque `out_carry` value with known `[0, 1]` range via
							// the carry operation's `immediate = 1` flag and store it into `out_p`.
							const InstructionId c_ins = Emit(
								is_sub ? VerificationOperation::SubWithBorrow
								       : VerificationOperation::AddWithCarry,
								TypeFor(*expression.arguments[3]),
								origin,
								arguments.data(),
								3
							);
							m_function.instructions[c_ins.value].immediate = 1;
							const ValueId       c_val = m_function.instructions[c_ins.value].result;
							const InstructionId st    = Emit(
                                VerificationOperation::Store,
                                VerificationTypeId::Invalid(),
                                origin,
                                &c_val,
                                1
                            );
							m_function.instructions[st.value].place = out_p;
							if (InRange(out_p, m_function.places.size()))
								m_function.instructions[st.value].region =
									m_function.places[out_p.value].region;
							AddEffect(
								st,
								VerificationEffect{
									VerificationEffectKind::WritePlace,
									out_p,
									m_function.instructions[st.value].region,
								}
							);
						}
						else
						{
							const RegionId target_reg =
								TargetWriteRegion(*expression.arguments[3], origin);
							const InstructionId eff = Emit(
								VerificationOperation::Discard,
								VerificationTypeId::Invalid(),
								origin
							);
							if (target_reg)
								AddEffect(
									eff,
									VerificationEffect{
										VerificationEffectKind::WriteRegion,
										PlaceId::Invalid(),
										target_reg,
									}
								);
							else
							{
								AddEffect(
									eff,
									VerificationEffect{
										VerificationEffectKind::UnknownWrite,
										PlaceId::Invalid(),
										UnknownRegion(origin),
									}
								);
								for (PlaceId escaped: m_address_taken_places)
									AddRecursivePlaceWriteEffects(
										eff,
										escaped,
										RegionId::Invalid()
									);
							}
						}
						return m_function.instructions[ins.value].result;
					}
					if ((fn_name == "mul_wide_u32" || fn_name == "mul_wide_u64"
					     || fn_name == "mul_wide_i64" || fn_name == "clmul_u64")
					    && arguments.size() == 3)
					{
						const VerificationOperation op =
							(fn_name == "clmul_u64") ? VerificationOperation::CarrylessMul
							                         : VerificationOperation::MulWide;
						const InstructionId ins =
							Emit(op, TypeFor(expression), origin, arguments.data(), 2);
						const bool    direct_hi = IsDirectPlaceChain(*expression.arguments[2]);
						const PlaceId hi_p      = direct_hi
						                            ? PlaceForExpression(*expression.arguments[2], origin)
						                            : PlaceId::Invalid();
						if (hi_p)
						{
							const InstructionId hi_ins =
								Emit(op, TypeFor(*expression.arguments[2]), origin, arguments.data(), 2);
							m_function.instructions[hi_ins.value].immediate = 1;
							const ValueId       hi_val = m_function.instructions[hi_ins.value].result;
							const InstructionId st     = Emit(
                                VerificationOperation::Store,
                                VerificationTypeId::Invalid(),
                                origin,
                                &hi_val,
                                1
                            );
							m_function.instructions[st.value].place = hi_p;
							if (InRange(hi_p, m_function.places.size()))
								m_function.instructions[st.value].region =
									m_function.places[hi_p.value].region;
							AddEffect(
								st,
								VerificationEffect{
									VerificationEffectKind::WritePlace,
									hi_p,
									m_function.instructions[st.value].region,
								}
							);
						}
						else
						{
							const RegionId target_reg =
								TargetWriteRegion(*expression.arguments[2], origin);
							const InstructionId eff = Emit(
								VerificationOperation::Discard,
								VerificationTypeId::Invalid(),
								origin
							);
							if (target_reg)
								AddEffect(
									eff,
									VerificationEffect{
										VerificationEffectKind::WriteRegion,
										PlaceId::Invalid(),
										target_reg,
									}
								);
							else
							{
								AddEffect(
									eff,
									VerificationEffect{
										VerificationEffectKind::UnknownWrite,
										PlaceId::Invalid(),
										UnknownRegion(origin),
									}
								);
								for (PlaceId escaped: m_address_taken_places)
									AddRecursivePlaceWriteEffects(
										eff,
										escaped,
										RegionId::Invalid()
									);
							}
						}
						return m_function.instructions[ins.value].result;
					}
					if ((fn_name == "umulh_u64" || fn_name == "smulh_i64")
					    && arguments.size() == 2)
						return EmitValue(
							VerificationOperation::MulHigh,
							TypeFor(expression),
							origin,
							arguments.data(),
							2
						);
					if ((fn_name == "rotl32" || fn_name == "rotl64") && arguments.size() == 2)
						return EmitValue(
							VerificationOperation::RotateLeft,
							TypeFor(expression),
							origin,
							arguments.data(),
							2
						);
					if ((fn_name == "rotr32" || fn_name == "rotr64") && arguments.size() == 2)
						return EmitValue(
							VerificationOperation::RotateRight,
							TypeFor(expression),
							origin,
							arguments.data(),
							2
						);
					if ((fn_name == "pext32" || fn_name == "pext64") && arguments.size() == 2)
						return EmitValue(
							VerificationOperation::BitExtractBits,
							TypeFor(expression),
							origin,
							arguments.data(),
							2
						);
					if ((fn_name == "pdep32" || fn_name == "pdep64") && arguments.size() == 2)
						return EmitValue(
							VerificationOperation::BitDeposit,
							TypeFor(expression),
							origin,
							arguments.data(),
							2
						);
					if ((fn_name == "bzhi32" || fn_name == "bzhi64") && arguments.size() == 2)
					{
						// Exact total hardware semantics of BMI2 `bzhi`:
						//   ((idx & 255) >= W) ? val : (val & ((1 << (idx & (W - 1))) - 1))
						// Lowered purely to elementary BV ops so zero new proof-kernel steps
						// are required and exact bit-width bounds flow to the prover.
						const std::uint64_t width      = (fn_name == "bzhi64") ? 64u : 32u;
						const VerificationTypeId vty   = TypeFor(expression);
						const VerificationTypeId bty   = TypeFor(Type::Bool());
						auto emit_const = [&](std::uint64_t imm) -> ValueId
						{
							const InstructionId cid =
								Emit(VerificationOperation::IntegerConstant, vty, origin);
							m_function.instructions[cid.value].immediate = imm;
							return m_function.instructions[cid.value].result;
						};
						const ValueId val_v      = arguments[0];
						const ValueId idx_v      = arguments[1];
						const ValueId c255       = emit_const(255u);
						const ValueId low8_ops[2] = {idx_v, c255};
						const ValueId low8       =
							EmitValue(VerificationOperation::BitAnd, vty, origin, low8_ops, 2);
						const ValueId cw         = emit_const(width);
						const ValueId cmp_ops[2] = {low8, cw};
						const ValueId ge_w       = EmitValue(
							VerificationOperation::GreaterEqual,
							bty,
							origin,
							cmp_ops,
							2
						);

						const BlockId branch_block = m_current;
						const BlockId pass_block   = NewBlock("bzhi.pass", origin);
						const BlockId mask_block   = NewBlock("bzhi.mask", origin);
						const BlockId merge_block  = NewBlock("bzhi.merge", origin);
						// Compiler-synthesized semantic dispatch for total `bzhi`: never emit
						// user-facing dead-branch diagnostics when `idx` has a narrow range.
						TerminateBranch(
							ge_w,
							pass_block,
							mask_block,
							origin,
							false
						);

						SetCurrent(pass_block);
						TerminateJump(merge_block, VerificationEdgeKind::Normal, origin);

						SetCurrent(mask_block);
						const ValueId cw_m1        = emit_const(width - 1u);
						const ValueId sh_mask_ops[2] = {idx_v, cw_m1};
						const ValueId sh_amt       = EmitValue(
							VerificationOperation::BitAnd,
							vty,
							origin,
							sh_mask_ops,
							2
						);
						const ValueId c1           = emit_const(1u);
						const ValueId shl_ops[2]   = {c1, sh_amt};
						++m_wrapping_depth;
						const ValueId pow2         = EmitValue(
							VerificationOperation::WrappingShiftLeft,
							vty,
							origin,
							shl_ops,
							2
						);
						const ValueId sub_ops[2]   = {pow2, c1};
						const ValueId mask         = EmitValue(
							VerificationOperation::WrappingSubtract,
							vty,
							origin,
							sub_ops,
							2
						);
						--m_wrapping_depth;
						const ValueId and_ops[2]   = {val_v, mask};
						const ValueId masked       = EmitValue(
							VerificationOperation::BitAnd,
							vty,
							origin,
							and_ops,
							2
						);
						TerminateJump(merge_block, VerificationEdgeKind::Normal, origin);

						SetCurrent(merge_block);
						const VerificationPhiInput inputs[2] = {
							{pass_block, val_v},
							{mask_block, masked},
						};
						const ValueId phi = EmitPhi(vty, origin, inputs, 2);
						if (InRange(phi, m_function.values.size())
						    && InRange(
								m_function.values[phi.value].definition,
								m_function.instructions.size()
							))
							m_function.instructions[m_function.values[phi.value].definition.value]
								.sub_block = branch_block;
						return phi;
					}
					if (fn_name == "clmul_u64x2" && arguments.size() == 3)
						return EmitValue(
							VerificationOperation::CarrylessMul,
							TypeFor(expression),
							origin,
							arguments.data(),
							2
						);
					if (fn_name == "declassify" && arguments.size() == 1)
						return EmitValue(
							VerificationOperation::Declassify,
							TypeFor(expression),
							origin,
							arguments.data(),
							1
						);
					if ((IsUnshadowedBuiltinCall(m_model, &expression, "likely")
					     || IsUnshadowedBuiltinCall(m_model, &expression, "unlikely"))
					    && arguments.size() == 1)
						return arguments[0];
					if ((IsUnshadowedBuiltinCall(m_model, &expression, "cpu_has")
					     || IsUnshadowedBuiltinCall(m_model, &expression, "target_has"))
					    && arguments.size() == 1 && expression.arguments[0]
					    && expression.arguments[0]->kind == Expr::Kind::String)
						return EmitValue(
							VerificationOperation::CpuHas,
							TypeFor(Type::Bool()),
							origin
						);
					if (fn_name == "ct_select" && arguments.size() == 3)
						return EmitValue(
							VerificationOperation::ConstantTimeSelect,
							TypeFor(expression),
							origin,
							arguments.data(),
							3
						);
					if ((fn_name == "prefetch_read" || fn_name == "prefetch_write")
					    && arguments.size() == 2)
					{
						// Verify `offset < seq.len` via Index bounds check before hint.
						const Type usize_ty = Type::Integer(64, false, "usize");
						const InstructionId one_c =
							Emit(VerificationOperation::IntegerConstant, TypeFor(usize_ty), origin);
						m_function.instructions[one_c.value].immediate = 1;
						const ValueId add_ops[2] = {
							arguments[1],
							m_function.instructions[one_c.value].result,
						};
						const ValueId end = EmitValue(
							VerificationOperation::CheckedAdd,
							TypeFor(usize_ty),
							origin,
							add_ops,
							2
						);
						const Type    slice_ty   = Type::Slice(Type::Integer(8, false, "u8"), true);
						const ValueId sub_ops[3] = {arguments[0], arguments[1], end};
						const InstructionId sub  = Emit(
                            VerificationOperation::SubSlice,
                            TypeFor(slice_ty),
                            origin,
                            sub_ops,
                            3
                        );
						m_function.instructions[sub.value].region =
							RegionForExpression(*expression.arguments[0], origin);
						Emit(
							VerificationOperation::Prefetch,
							VerificationTypeId::Invalid(),
							origin,
							arguments.data(),
							2
						);
						return ValueId::Invalid();
					}
					if ((IsUnshadowedBuiltinCall(m_model, &expression, "simd_mismatch_u8x16")
					     || IsUnshadowedBuiltinCall(m_model, &expression, "simd_mismatch_u8x32"))
					    && arguments.size() == 4)
					{
						const bool          is_32    = (fn_name == "simd_mismatch_u8x32");
						const Type          usize_ty = Type::Integer(64, false, "usize");
						const Type          slice_ty = Type::Slice(Type::Integer(8, false, "u8"), true);
						const InstructionId w_const =
							Emit(VerificationOperation::IntegerConstant, TypeFor(usize_ty), origin);
						m_function.instructions[w_const.value].immediate = is_32 ? 32 : 16;
						const ValueId w_bytes = m_function.instructions[w_const.value].result;

						const ValueId a_add[2] = {arguments[1], w_bytes};
						const InstructionId a_end_inst = Emit(
							VerificationOperation::CheckedAdd,
							TypeFor(usize_ty),
							origin,
							a_add,
							2
						);
						m_function.instructions[a_end_inst.value].in_wrapping = false;
						const ValueId a_end = m_function.instructions[a_end_inst.value].result;
						const ValueId       a_sub_ops[3] = {arguments[0], arguments[1], a_end};
						const InstructionId a_sub        = Emit(
                            VerificationOperation::SubSlice,
                            TypeFor(slice_ty),
                            origin,
                            a_sub_ops,
                            3
                        );
						const RegionId reg_a =
							RegionForExpression(*expression.arguments[0], origin);
						m_function.instructions[a_sub.value].region = reg_a;

						const ValueId b_add[2] = {arguments[3], w_bytes};
						const InstructionId b_end_inst = Emit(
							VerificationOperation::CheckedAdd,
							TypeFor(usize_ty),
							origin,
							b_add,
							2
						);
						m_function.instructions[b_end_inst.value].in_wrapping = false;
						const ValueId b_end = m_function.instructions[b_end_inst.value].result;
						const ValueId       b_sub_ops[3] = {arguments[2], arguments[3], b_end};
						const InstructionId b_sub        = Emit(
                            VerificationOperation::SubSlice,
                            TypeFor(slice_ty),
                            origin,
                            b_sub_ops,
                            3
                        );
						const RegionId reg_b =
							RegionForExpression(*expression.arguments[2], origin);
						m_function.instructions[b_sub.value].region = reg_b;

						const InstructionId cmp = Emit(
							is_32 ? VerificationOperation::SimdMismatch32
							      : VerificationOperation::SimdMismatch16,
							TypeFor(expression),
							origin,
							arguments.data(),
							4
						);
						if (reg_a)
							AddEffect(
								cmp,
								VerificationEffect{
									VerificationEffectKind::ReadRegion,
									PlaceId::Invalid(),
									reg_a,
								}
							);
						if (reg_b)
							AddEffect(
								cmp,
								VerificationEffect{
									VerificationEffectKind::ReadRegion,
									PlaceId::Invalid(),
									reg_b,
								}
							);
						return m_function.instructions[cmp.value].result;
					}
					// Pass 9a: Verified SIMD builtin lowering
					if ((fn_name == "vload" || fn_name == "vload_bytes"
					     || fn_name == "vload_partial")
					    && arguments.size() >= 3)
					{
						const bool            is_partial = (fn_name == "vload_partial");
						const bool            is_bytes   = (fn_name == "vload_bytes");
						const ExpressionInfo* res_info   = m_model.Get(&expression);
						const Type            usize_ty   = Type::Integer(64, false, "usize");
						const std::uint64_t   width =
							(res_info && res_info->type.IsVector() && res_info->type.element)
								? (is_bytes ? (res_info->type.array_length
								               * res_info->type.element->bit_width)
								                  / 8u
								            : res_info->type.array_length)
								: 0;
						ValueId span_len;
						if (is_partial && arguments.size() == 4)
						{
							span_len = arguments[3];
							// Verify `count <= VecT.lanes` via an explicit Assert.
							const InstructionId lanes_c = Emit(
								VerificationOperation::IntegerConstant,
								TypeFor(usize_ty),
								origin
							);
							m_function.instructions[lanes_c.value].immediate = width;
							const ValueId le_ops[2] = {
								span_len,
								m_function.instructions[lanes_c.value].result,
							};
							const ValueId ok = EmitValue(
								VerificationOperation::LessEqual,
								TypeFor(Type::Bool()),
								origin,
								le_ops,
								2
							);
							Emit(
								VerificationOperation::Assert,
								VerificationTypeId::Invalid(),
								origin,
								&ok,
								1
							);
						}
						else
						{
							const InstructionId w_const = Emit(
								VerificationOperation::IntegerConstant,
								TypeFor(usize_ty),
								origin
							);
							m_function.instructions[w_const.value].immediate = width;
							span_len = m_function.instructions[w_const.value].result;
						}
						const ValueId add_ops[2] = {arguments[2], span_len};
						const InstructionId end_inst = Emit(
							VerificationOperation::CheckedAdd,
							TypeFor(usize_ty),
							origin,
							add_ops,
							2
						);
						m_function.instructions[end_inst.value].in_wrapping = false;
						const ValueId end = m_function.instructions[end_inst.value].result;
						const Type          slice_ty   = Type::Slice(
                            is_bytes || !res_info || !res_info->type.element
                                ? Type::Integer(8, false, "u8")
                                : *res_info->type.element,
                            true
                        );
						const ValueId       sub_ops[3] = {arguments[1], arguments[2], end};
						const InstructionId sub        = Emit(
                            VerificationOperation::SubSlice,
                            TypeFor(slice_ty),
                            origin,
                            sub_ops,
                            3
                        );
						const RegionId reg =
							RegionForExpression(*expression.arguments[1], origin);
						m_function.instructions[sub.value].region = reg;
						const ValueId       ld_ops[2]             = {arguments[1], arguments[2]};
						const InstructionId ld                    = Emit(
                            VerificationOperation::VectorLoad,
                            TypeFor(expression),
                            origin,
                            ld_ops,
                            2
                        );
						m_function.instructions[ld.value].region    = reg;
						m_function.instructions[ld.value].immediate = is_bytes ? 1 : (is_partial ? 2 : 0);
						if (reg)
							AddEffect(
								ld,
								VerificationEffect{
									VerificationEffectKind::ReadRegion,
									PlaceId::Invalid(),
									reg,
								}
							);
						return m_function.instructions[ld.value].result;
					}
					if ((fn_name == "vstore" || fn_name == "vstore_bytes"
					     || fn_name == "vstore_stream" || fn_name == "vstore_partial")
					    && arguments.size() >= 3)
					{
						const bool            is_partial = (fn_name == "vstore_partial");
						const bool            is_bytes   = (fn_name == "vstore_bytes");
						const std::size_t     vec_arg_i  = is_partial ? 3 : 2;
						const ExpressionInfo* vec_info   =
							vec_arg_i < expression.arguments.size()
								? m_model.Get(expression.arguments[vec_arg_i].get())
								: nullptr;
						const Type          usize_ty = Type::Integer(64, false, "usize");
						const std::uint64_t width =
							(vec_info && vec_info->type.IsVector() && vec_info->type.element)
								? (is_bytes ? (vec_info->type.array_length
								               * vec_info->type.element->bit_width)
								                  / 8u
								            : vec_info->type.array_length)
								: 0;
						ValueId span_len;
						if (is_partial && arguments.size() == 4)
						{
							span_len = arguments[2];
							const InstructionId lanes_c = Emit(
								VerificationOperation::IntegerConstant,
								TypeFor(usize_ty),
								origin
							);
							m_function.instructions[lanes_c.value].immediate = width;
							const ValueId le_ops[2] = {
								span_len,
								m_function.instructions[lanes_c.value].result,
							};
							const ValueId ok = EmitValue(
								VerificationOperation::LessEqual,
								TypeFor(Type::Bool()),
								origin,
								le_ops,
								2
							);
							Emit(
								VerificationOperation::Assert,
								VerificationTypeId::Invalid(),
								origin,
								&ok,
								1
							);
						}
						else
						{
							const InstructionId w_const = Emit(
								VerificationOperation::IntegerConstant,
								TypeFor(usize_ty),
								origin
							);
							m_function.instructions[w_const.value].immediate = width;
							span_len = m_function.instructions[w_const.value].result;
						}
						const ValueId add_ops[2] = {arguments[1], span_len};
						const InstructionId end_inst = Emit(
							VerificationOperation::CheckedAdd,
							TypeFor(usize_ty),
							origin,
							add_ops,
							2
						);
						m_function.instructions[end_inst.value].in_wrapping = false;
						const ValueId end = m_function.instructions[end_inst.value].result;
						const Type          slice_ty   = Type::Slice(
                            is_bytes || !vec_info || !vec_info->type.element
                                ? Type::Integer(8, false, "u8")
                                : *vec_info->type.element,
                            false
                        );
						const ValueId       sub_ops[3] = {arguments[0], arguments[1], end};
						const InstructionId sub        = Emit(
                            VerificationOperation::SubSlice,
                            TypeFor(slice_ty),
                            origin,
                            sub_ops,
                            3
                        );
						const RegionId reg =
							RegionForExpression(*expression.arguments[0], origin);
						m_function.instructions[sub.value].region = reg;
						const InstructionId st = Emit(
							VerificationOperation::VectorStore,
							VerificationTypeId::Invalid(),
							origin,
							arguments.data(),
							arguments.size()
						);
						m_function.instructions[st.value].region = reg;
						if (reg)
							AddEffect(
								st,
								VerificationEffect{
									VerificationEffectKind::WriteRegion,
									PlaceId::Invalid(),
									reg,
								}
							);
						else
							AddEffect(
								st,
								VerificationEffect{
									VerificationEffectKind::UnknownWrite,
									PlaceId::Invalid(),
									RegionId::Invalid(),
								}
							);
						return ValueId::Invalid();
					}
					{
						VerificationOperation vop = VerificationOperation::Invalid;
						std::size_t           first_val_arg = 0;
						if (fn_name == "vadd_sat")
							vop = VerificationOperation::VectorSaturatingAdd;
						else if (fn_name == "vsub_sat")
							vop = VerificationOperation::VectorSaturatingSub;
						else if (fn_name == "vmin")
							vop = VerificationOperation::VectorMin;
						else if (fn_name == "vmax")
							vop = VerificationOperation::VectorMax;
						else if (fn_name == "vabs")
							vop = VerificationOperation::VectorAbs;
						else if (fn_name == "vabs_diff")
							vop = VerificationOperation::VectorAbsDiff;
						else if (fn_name == "vavg" || fn_name == "vavg_round")
							vop = VerificationOperation::VectorAvg;
						else if (fn_name == "vfma")
							vop = VerificationOperation::VectorFma;
						else if (fn_name == "vcast")
						{
							vop           = VerificationOperation::VectorCast;
							first_val_arg = 1;
						}
						else if (fn_name == "vwiden_lo")
							vop = VerificationOperation::VectorWidenLo;
						else if (fn_name == "vwiden_hi")
							vop = VerificationOperation::VectorWidenHi;
						else if (fn_name == "vnarrow_sat")
							vop = VerificationOperation::VectorNarrowSat;
						else if (fn_name == "vnarrow_trunc")
							vop = VerificationOperation::VectorNarrowTrunc;
						else if (fn_name == "vbitcast")
						{
							vop           = VerificationOperation::VectorBitcast;
							first_val_arg = 1;
						}
						else if (fn_name == "vselect")
							vop = VerificationOperation::VectorSelect;
						else if (fn_name == "vmovemask")
							vop = VerificationOperation::VectorMoveMask;
						else if (fn_name == "vany")
							vop = VerificationOperation::VectorAny;
						else if (fn_name == "vall")
							vop = VerificationOperation::VectorAll;
						else if (fn_name == "vmask_first")
						{
							vop           = VerificationOperation::VectorMaskFirst;
							first_val_arg = 1;
						}
						else if (fn_name == "vmask_from_bits")
						{
							vop           = VerificationOperation::VectorMaskFromBits;
							first_val_arg = 1;
						}
						else if (fn_name == "vshuffle")
							vop = VerificationOperation::VectorShuffle;
						else if (fn_name == "vpshufb")
							vop = VerificationOperation::VectorTableLookup;
						else if (fn_name == "vzip_lo")
							vop = VerificationOperation::VectorZipLo;
						else if (fn_name == "vzip_hi")
							vop = VerificationOperation::VectorZipHi;
						else if (fn_name == "vunzip_lo")
							vop = VerificationOperation::VectorUnzipLo;
						else if (fn_name == "vunzip_hi")
							vop = VerificationOperation::VectorUnzipHi;
						else if (fn_name == "vshift_lanes_left")
							vop = VerificationOperation::VectorShiftLanesLeft;
						else if (fn_name == "vshift_lanes_right")
							vop = VerificationOperation::VectorShiftLanesRight;
						else if (fn_name == "vhsum")
							vop = VerificationOperation::VectorHorizontalSum;
						else if (fn_name == "vhsum_wide")
							vop = VerificationOperation::VectorHorizontalSumWide;
						else if (fn_name == "vhmin")
							vop = VerificationOperation::VectorHorizontalMin;
						else if (fn_name == "vhmax")
							vop = VerificationOperation::VectorHorizontalMax;
						else if (fn_name == "vsad")
							vop = VerificationOperation::VectorSad;
						else if (fn_name == "vdot_i16" || fn_name == "vdot_u8_i8"
						         || fn_name == "vdot_u8_u8")
							vop = VerificationOperation::VectorDot;

						if (vop != VerificationOperation::Invalid
						    && arguments.size() > first_val_arg)
						{
							const InstructionId ins = Emit(
								vop,
								TypeFor(expression),
								origin,
								arguments.data() + first_val_arg,
								arguments.size() - first_val_arg
							);
							if (fn_name == "vavg_round")
								m_function.instructions[ins.value].immediate = 1;
							else if (fn_name == "vdot_u8_i8")
								m_function.instructions[ins.value].immediate = 1;
							else if (fn_name == "vdot_u8_u8")
								m_function.instructions[ins.value].immediate = 2;
							return m_function.instructions[ins.value].result;
						}
					}
				}
				const ExpressionInfo* result_info = m_model.Get(&expression);
				const ExpressionInfo* src_info =
					!expression.arguments.empty() ? m_model.Get(expression.arguments[0].get())
					                              : nullptr;
				const bool arg0_is_int_lit =
					!expression.arguments.empty() && expression.arguments[0]
					&& expression.arguments[0]->kind == Expr::Kind::Integer;
				const bool same_enum_identity =
					result_info && src_info && arguments.size() == 1 && !arg0_is_int_lit
					&& result_info->type.kind == Type::Kind::Enum
					&& src_info->type.kind == Type::Kind::Enum
					&& result_info->type.name == src_info->type.name;
				ValueId converted = ValueId::Invalid();
				if (result_info && result_info->type.IsConcreteInteger() && src_info
				    && src_info->type.IsConcreteFloat())
				{
					const InstructionId conversion = Emit(
						VerificationOperation::FloatToInt,
						TypeFor(expression),
						origin,
						arguments.data(),
						arguments.size()
					);
					converted = m_function.instructions[conversion.value].result;
				}
				else if (result_info
				         && (result_info->type.IsVector() || result_info->type.IsVectorMask())
				         && !(src_info
				              && (src_info->type.IsVector() || src_info->type.IsVectorMask())))
				{
					const InstructionId splat = Emit(
						VerificationOperation::VectorSplat,
						TypeFor(expression),
						origin,
						arguments.data(),
						arguments.size()
					);
					converted = m_function.instructions[splat.value].result;
				}
				else if (same_enum_identity)
				{
					converted = arguments[0];
				}
				else if (result_info
				         && (result_info->type.IsConcreteFloat()
				             || result_info->type.IsConcreteInteger()
				             || result_info->type.kind == Type::Kind::Enum
				             || result_info->type.WithoutSecret() == Type::Bool()))
				{
					const VerificationOperation operation =
						result_info->type.IsConcreteFloat()
							? VerificationOperation::FloatingConvert
							: VerificationOperation::Convert;
					const InstructionId conversion = Emit(
						operation,
						TypeFor(expression),
						origin,
						arguments.data(),
						arguments.size()
					);
					converted = m_function.instructions[conversion.value].result;
				}
				else if (!arguments.empty())
				{
					converted = arguments[0];
				}
				if (result_info && !result_info->type.refinement.empty() && converted)
					EmitRefinementForValue(
						result_info->type,
						converted,
						VerificationInvariantRole::RefinementCheck,
						origin
					);
				return converted;
			}

			// Check refinement predicates on non-`out` callee parameters before calling.
			{
				const auto rc_pre     = m_model.resolved_calls.find(&expression);
				const auto callee_pre = m_model.functions.find(
					rc_pre != m_model.resolved_calls.end() ? rc_pre->second : declaration->name
				);
				if (callee_pre != m_model.functions.end())
				{
					const std::size_t pcount =
						std::min(callee_pre->second.parameters.size(), arguments.size());
					for (std::size_t pi = 0; pi < pcount; ++pi)
					{
						const ParameterSymbol& param = callee_pre->second.parameters[pi];
						if (!param.out && !param.type.refinement.empty() && arguments[pi])
							EmitRefinementForValue(
								param.type,
								arguments[pi],
								VerificationInvariantRole::RefinementCheck,
								origin
							);
					}
				}
			}

			if (declaration == m_declaration && m_declaration->decreases && m_fn_decreases_place)
			{
				const auto self_sym = m_model.functions.find(m_symbol_key);
				if (self_sym != m_model.functions.end())
				{
					const std::size_t saved_bindings = m_invariant_bindings.size();
					const std::size_t arg_count =
						std::min(self_sym->second.parameters.size(), arguments.size());
					for (std::size_t idx = 0; idx < arg_count; ++idx)
						m_invariant_bindings.emplace_back(
							self_sym->second.parameters[idx].symbol,
							arguments[idx]
						);
					const OriginId rec_origin =
						NewOrigin(m_declaration->decreases->span, OriginKind::Contract, origin);
					const ValueId rec_measure =
						LowerExpression(*m_declaration->decreases, rec_origin);
					m_invariant_bindings.resize(saved_bindings);
					if (HasCurrent())
					{
						const InstructionId old_load = Emit(
							VerificationOperation::Load,
							TypeFor(*m_declaration->decreases),
							rec_origin
						);
						m_function.instructions[old_load.value].place = m_fn_decreases_place;
						const ValueId operands[2] = {
							rec_measure,
							m_function.instructions[old_load.value].result,
						};
						const InstructionId check = Emit(
							VerificationOperation::TerminationCheck,
							VerificationTypeId::Invalid(),
							origin,
							operands,
							2
						);
						m_function.instructions[check.value].immediate = 1;
					}
				}
			}

			if (declaration->is_spec)
			{
				const InstructionId call = Emit(
					VerificationOperation::SpecCall,
					TypeFor(expression),
					origin,
					arguments.data(),
					arguments.size()
				);
				m_function.instructions[call.value].callee = FunctionFor(declaration);
				return m_function.instructions[call.value].result;
			}
			if (declaration->is_lemma)
			{
				const InstructionId call = Emit(
					VerificationOperation::LemmaCall,
					VerificationTypeId::Invalid(),
					origin,
					arguments.data(),
					arguments.size()
				);
				m_function.instructions[call.value].callee = FunctionFor(declaration);
				return ValueId::Invalid();
			}

			const InstructionId call = Emit(
				VerificationOperation::Call,
				TypeFor(expression),
				origin,
				arguments.data(),
				arguments.size()
			);
			m_function.instructions[call.value].callee = FunctionFor(declaration);
			const auto rc     = m_model.resolved_calls.find(&expression);
			const auto callee = m_model.functions.find(
				rc != m_model.resolved_calls.end() ? rc->second : declaration->name
			);
			AddCallEffects(
				call,
				expression,
				callee == m_model.functions.end() ? nullptr : &callee->second,
				origin
			);
			const ValueId call_result = m_function.instructions[call.value].result;
			if (callee != m_model.functions.end())
			{
				if (!callee->second.return_type.refinement.empty() && call_result)
					EmitRefinementForValue(
						callee->second.return_type,
						call_result,
						VerificationInvariantRole::Assume,
						origin
					);
				const std::size_t count =
					std::min(callee->second.parameters.size(), expression.arguments.size());
				for (std::size_t index = 0; index < count; ++index)
				{
					const ParameterSymbol& parameter = callee->second.parameters[index];
					if (!parameter.out)
						continue;
					const Expr&           argument = *expression.arguments[index];
					const ExpressionInfo* arg_info = m_model.Get(&argument);
					if (arg_info && !parameter.type.refinement.empty()
					    && IsDirectPlaceChain(argument))
					{
						const PlaceId       ap   = PlaceForExpression(argument, origin);
						const InstructionId load = Emit(
							VerificationOperation::Load,
							TypeFor(parameter.type),
							origin
						);
						m_function.instructions[load.value].place = ap;
						if (InRange(ap, m_function.places.size()))
							m_function.instructions[load.value].region =
								m_function.places[ap.value].region;
						EmitRefinementForValue(
							parameter.type,
							m_function.instructions[load.value].result,
							VerificationInvariantRole::Assume,
							origin
						);
					}
					if (arg_info && arg_info->type.kind == Type::Kind::Struct
					    && IsDirectPlaceChain(argument))
					{
						const auto struct_it = m_model.structs.find(arg_info->type.name);
						if (struct_it != m_model.structs.end()
						    && struct_it->second.contains_invariants)
							EmitStructInvariantsForPlace(
								arg_info->type,
								PlaceForExpression(argument, origin),
								VerificationInvariantRole::Assume,
								origin,
								true
							);
					}
					if (argument.kind == Expr::Kind::Member)
						EmitEnclosingStructInvariantChecks(argument, origin);
				}
			}
			return call_result;
		}

		ValueId FunctionBuilder::LowerConstantStructExpr(
			const Type& type,
			const Expr& expr,
			OriginId    origin,
			unsigned    depth
		)
		{
			if (depth > 16 || type.kind != Type::Kind::Struct)
				return ValueId::Invalid();
			if (expr.kind == Expr::Kind::Name || expr.kind == Expr::Kind::Member)
			{
				const auto rg = m_model.resolved_globals.find(&expr);
				const auto g  = m_model.globals.find(
                    rg != m_model.resolved_globals.end()
                        ? rg->second
                        : (expr.kind == Expr::Kind::Name ? expr.text : std::string{})
                );
				if (g != m_model.globals.end())
					return LowerGlobalStructConstant(g->second, origin, depth + 1);
				return ValueId::Invalid();
			}
			if (expr.kind != Expr::Kind::CompoundLiteral)
				return ValueId::Invalid();
			const auto found = m_model.structs.find(type.name);
			if (found == m_model.structs.end())
				return ValueId::Invalid();
			const StructSymbol&  structure = found->second;
			std::vector<ValueId> field_values(structure.fields.size(), ValueId::Invalid());
			for (std::size_t index = 0; index < expr.initializers.size(); ++index)
			{
				const Expr::InitializerItem& item = expr.initializers[index];
				if (!item.value)
					continue;
				std::size_t field_index = index;
				if (!item.field_name.empty())
				{
					const auto it = structure.field_indices.find(item.field_name);
					if (it == structure.field_indices.end())
						continue;
					field_index = it->second;
				}
				if (field_index < field_values.size())
				{
					const Type& ftype = structure.fields[field_index].type;
					ValueId     fv    = ftype.kind == Type::Kind::Struct
					                      ? LowerConstantStructExpr(
                                                ftype,
                                                *item.value,
                                                origin,
                                                depth + 1
                                            )
					                      : ValueId::Invalid();
					if (!fv)
						fv = LowerExpression(*item.value, origin);
					field_values[field_index] = fv;
				}
			}
			for (const ValueId fv: field_values)
				if (!fv)
					return ValueId::Invalid();
			return EmitValue(
				VerificationOperation::ConstructAggregate,
				TypeFor(type),
				origin,
				field_values.data(),
				field_values.size()
			);
		}

		ValueId FunctionBuilder::LowerGlobalStructConstant(
			const GlobalSymbol& global,
			OriginId            origin,
			unsigned            depth
		)
		{
			if (depth > 16 || global.type.kind != Type::Kind::Struct || !global.declaration
			    || !global.declaration->value)
				return ValueId::Invalid();
			return LowerConstantStructExpr(global.type, *global.declaration->value, origin, depth);
		}

		ValueId FunctionBuilder::LowerExpression(const Expr& expression, OriginId parent)
		{
			const OriginId origin = NewOrigin(expression.span, OriginKind::Expression, parent);
			EnsureCurrent(origin);
			switch (expression.kind)
			{
				case Expr::Kind::Integer:
				case Expr::Kind::ByteCharacter:
				case Expr::Kind::EnumShorthand:
					{
						const ExpressionInfo* info = m_model.Get(&expression);
						if (expression.kind == Expr::Kind::EnumShorthand && info
						    && info->type.kind == Type::Kind::Union)
						{
							const InstructionId instruction = Emit(
								VerificationOperation::ConstructUnion,
								TypeFor(expression),
								origin
							);
							if (info->interval.known)
								m_function.instructions[instruction.value].immediate =
									info->interval.lower;
							return m_function.instructions[instruction.value].result;
						}
						const InstructionId instruction = Emit(
							VerificationOperation::IntegerConstant,
							TypeFor(expression),
							origin
						);
						if (info && info->signed_constant.known && info->signed_constant.value < 0)
						{
							m_function.instructions[instruction.value].immediate =
								std::uint64_t{0}
								- static_cast<std::uint64_t>(info->signed_constant.value);
							m_function.instructions[instruction.value].immediate_negative = true;
						}
						else if (info && info->interval.known
						         && info->interval.lower == info->interval.upper)
							m_function.instructions[instruction.value].immediate =
								info->interval.lower;
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::Float:
					{
						const InstructionId instruction =
							Emit(VerificationOperation::FloatConstant, TypeFor(expression), origin);
						m_function.instructions[instruction.value].member = String(expression.text);
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::Bool:
					{
						const InstructionId instruction = Emit(
							VerificationOperation::BoolConstant,
							TypeFor(expression),
							origin
						);
						m_function.instructions[instruction.value].immediate = expression.bool_value ? 1 : 0;
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::Null:
					{
						const InstructionId instruction = Emit(
							VerificationOperation::NullConstant,
							TypeFor(expression),
							origin
						);
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::String:
				case Expr::Kind::ByteString:
					{
						const VerificationOperation operation = expression.kind == Expr::Kind::String
						                                               ? VerificationOperation::StringConstant
						                                               : VerificationOperation::ByteStringConstant;
						const InstructionId instruction = Emit(operation, TypeFor(expression), origin);
						const ExpressionInfo* info = m_model.Get(&expression);
						if (info && info->type.kind == Type::Kind::Array)
							m_function.instructions[instruction.value].immediate = info->type.array_length;
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::Name:
					{
						const ExpressionInfo* info = m_model.Get(&expression);
						if (info && info->symbol && m_declaration
						    && info->symbol == &m_declaration->return_type
						    && m_ensures_result_value)
							return m_ensures_result_value;
						if (info && info->symbol)
						{
							for (auto it = m_invariant_bindings.rbegin();
							     it != m_invariant_bindings.rend();
							     ++it)
								if (it->first == info->symbol)
									return it->second;
						}
						const auto rg     = m_model.resolved_globals.find(&expression);
						const auto global = m_model.globals.find(
							rg != m_model.resolved_globals.end() ? rg->second : expression.text
						);
						if (info && global != m_model.globals.end()
						    && info->symbol == global->second.symbol
						    && (info->type.IsConcreteInteger() || info->type == Type::Bool()
						        || info->type.kind == Type::Kind::Enum))
						{
							if (info->signed_constant.known && info->signed_constant.value < 0)
							{
								const InstructionId instruction = Emit(
									VerificationOperation::IntegerConstant,
									TypeFor(expression),
									origin
								);
								m_function.instructions[instruction.value].immediate =
									std::uint64_t{0}
									- static_cast<std::uint64_t>(info->signed_constant.value);
								m_function.instructions[instruction.value].immediate_negative =
									true;
								return m_function.instructions[instruction.value].result;
							}
							if (info->interval.known && info->interval.lower == info->interval.upper)
							{
								const VerificationOperation op =
									info->type == Type::Bool()
										? VerificationOperation::BoolConstant
										: VerificationOperation::IntegerConstant;
								const InstructionId instruction =
									Emit(op, TypeFor(expression), origin);
								m_function.instructions[instruction.value].immediate =
									info->interval.lower;
								return m_function.instructions[instruction.value].result;
							}
						}
						if (info && global != m_model.globals.end()
						    && info->symbol == global->second.symbol
						    && info->type.kind == Type::Kind::Struct)
						{
							if (const ValueId folded =
							        LowerGlobalStructConstant(global->second, origin))
								return folded;
						}
						return LoadExpressionPlace(expression, origin);
					}
				case Expr::Kind::Unary:
					{
						if (expression.text == "&" && expression.first)
						{
							if (const PlaceId addr_place =
							        PlaceForExpression(*expression.first, origin))
							{
								if (std::find(
										m_address_taken_places.begin(),
										m_address_taken_places.end(),
										addr_place
									) == m_address_taken_places.end())
									m_address_taken_places.push_back(addr_place);
								if (std::find(
										m_function.address_taken_places.begin(),
										m_function.address_taken_places.end(),
										addr_place
									) == m_function.address_taken_places.end())
									m_function.address_taken_places.push_back(addr_place);
							}
						}
						if (expression.text == "-" && expression.first
						    && expression.first->kind == Expr::Kind::Integer)
						{
							const ExpressionInfo* info = m_model.Get(&expression);
							if (info && info->type.IsConcreteInteger())
							{
								const InstructionId constant = Emit(
									VerificationOperation::IntegerConstant,
									TypeFor(expression),
									origin
								);
								m_function.instructions[constant.value].immediate =
									expression.first->integer_value;
								m_function.instructions[constant.value].immediate_negative =
									expression.first->integer_value != 0;
								return m_function.instructions[constant.value].result;
							}
						}
						const ValueId operand = LowerExpression(*expression.first, origin);
						if (expression.text == "+")
							return operand;
						return EmitValue(UnaryOperation(expression), TypeFor(expression), origin, &operand, 1);
					}
				case Expr::Kind::Binary:
					{
						if (expression.text == "&&" || expression.text == "||")
							return LowerShortCircuit(expression, origin);
						const ValueId operands[] = {
							LowerExpression(*expression.first, origin),
							LowerExpression(*expression.second, origin),
						};
						return EmitValue(
							BinaryOperation(expression),
							TypeFor(expression),
							origin,
							operands,
							2
						);
					}
				case Expr::Kind::Conditional: return LowerConditional(expression, origin);
				case Expr::Kind::Call:
					{
						const ExpressionInfo* call_info = m_model.Get(&expression);
						if (call_info && call_info->type.kind == Type::Kind::Union
						    && expression.arguments.size() == 1
						    && expression.first
						    && (expression.first->kind == Expr::Kind::EnumShorthand
						        || (expression.first->kind == Expr::Kind::Member
						            && expression.first->first
						            && expression.first->first->kind == Expr::Kind::Name
						            && m_model.unions.count(expression.first->first->text) != 0)))
						{
							const ValueId payload = LowerExpression(*expression.arguments[0], origin);
							if (call_info->interval.known)
							{
								const auto uit = m_model.unions.find(call_info->type.name);
								if (uit != m_model.unions.end()
								    && call_info->interval.lower < uit->second.variants.size())
								{
									const Type& ptype =
										uit->second.variants[call_info->interval.lower].type;
									if (!ptype.refinement.empty())
										EmitRefinementForValue(
											ptype,
											payload,
											VerificationInvariantRole::RefinementCheck,
											origin
										);
								}
							}
							const InstructionId instruction = Emit(
								VerificationOperation::ConstructUnion,
								TypeFor(expression),
								origin,
								&payload,
								1
							);
							if (call_info->interval.known)
								m_function.instructions[instruction.value].immediate =
									call_info->interval.lower;
							return m_function.instructions[instruction.value].result;
						}
						if ((!call_info || !call_info->is_type_conversion)
						    && m_model.resolved_calls.count(&expression) == 0 && expression.first
						    && expression.first->kind == Expr::Kind::Name
						    && IsHostedIOFunction(expression.first->text))
						{
							std::vector<ValueId> arguments;
							for (const auto& argument: expression.arguments)
								arguments.push_back(LowerExpression(*argument, origin));
							const InstructionId call = Emit(
								VerificationOperation::Call,
								TypeFor(expression),
								origin,
								arguments.data(),
								arguments.size()
							);
							m_function.instructions[call.value].member = String(expression.first->text);
							if (!expression.arguments.empty())
								AddEffect(
									call,
									VerificationEffect{
										VerificationEffectKind::ReadRegion,
										PlaceForExpression(*expression.arguments.front(), origin),
										[&]()
										{
											const RegionId region = RegionForExpression(
												*expression.arguments.front(),
												origin
											);
											return region ? region : UnknownRegion(origin);
										}(),
									}
								);
							AddEffect(
								call,
								VerificationEffect{
									VerificationEffectKind::Observable,
									PlaceId::Invalid(),
									RegionId::Invalid(),
								}
							);
							return m_function.instructions[call.value].result;
						}
						return LowerCall(expression, origin);
					}
				case Expr::Kind::Index:
					{
						if (expression.first && expression.first->kind == Expr::Kind::Member
						    && expression.first->text == "bits" && expression.first->first
						    && expression.second && expression.second->kind == Expr::Kind::Range
						    && expression.second->first && expression.second->second)
						{
							const ExpressionInfo* bits_base =
								m_model.Get(expression.first->first.get());
							if (bits_base && bits_base->type.IsConcreteInteger())
							{
								const ValueId operands[] = {
									LowerExpression(*expression.first->first, origin),
									LowerExpression(*expression.second->first, origin),
									LowerExpression(*expression.second->second, origin),
								};
								return EmitValue(
									VerificationOperation::BitExtract,
									TypeFor(expression),
									origin,
									operands,
									3
								);
							}
						}
						if (expression.second && expression.second->kind == Expr::Kind::Range
						    && expression.second->first && expression.second->second)
						{
							const ValueId operands[] = {
								LowerExpression(*expression.first, origin),
								LowerExpression(*expression.second->first, origin),
								LowerExpression(*expression.second->second, origin),
							};
							const InstructionId instruction = Emit(
								VerificationOperation::SubSlice,
								TypeFor(expression),
								origin,
								operands,
								3
							);
							m_function.instructions[instruction.value].region =
								RegionForExpression(*expression.first, origin);
							return m_function.instructions[instruction.value].result;
						}
						const ExpressionInfo* seq_info = m_model.Get(expression.first.get());
						if (seq_info
						    && (seq_info->type.IsVector() || seq_info->type.IsVectorMask()))
						{
							const ValueId operands[] = {
								LowerExpression(*expression.first, origin),
								LowerExpression(*expression.second, origin),
							};
							return EmitValue(
								VerificationOperation::VectorExtract,
								TypeFor(expression),
								origin,
								operands,
								2
							);
						}
						const ValueId operands[] = {
							LowerExpression(*expression.first, origin),
							LowerExpression(*expression.second, origin),
						};
						const InstructionId instruction = Emit(
							VerificationOperation::Index,
							TypeFor(expression),
							origin,
							operands,
							2
						);
						m_function.instructions[instruction.value].place = PlaceForExpression(expression, origin);
						m_function.instructions[instruction.value].region =
							RegionForExpression(*expression.first, origin);
						AddEffect(
							instruction,
							VerificationEffect{
								VerificationEffectKind::ReadRegion,
								m_function.instructions[instruction.value].place,
								m_function.instructions[instruction.value].region
								    ? m_function.instructions[instruction.value].region
								    : UnknownRegion(origin),
							}
						);
						const ValueId indexed = m_function.instructions[instruction.value].result;
						if (const ExpressionInfo* idx_info = m_model.Get(&expression);
						    idx_info && !idx_info->type.refinement.empty())
							EmitRefinementForValue(
								idx_info->type,
								indexed,
								VerificationInvariantRole::Assume,
								origin
							);
						return indexed;
					}
				case Expr::Kind::Member:
					{
						const ExpressionInfo* info = m_model.Get(&expression);
						if (m_model.resolved_globals.count(&expression) != 0)
						{
							const auto rg     = m_model.resolved_globals.find(&expression);
							const auto global = rg != m_model.resolved_globals.end()
							                      ? m_model.globals.find(rg->second)
							                      : m_model.globals.end();
							if (info
							    && (info->type.IsConcreteInteger() || info->type == Type::Bool()
							        || info->type.kind == Type::Kind::Enum))
							{
								if (info->signed_constant.known && info->signed_constant.value < 0)
								{
									const InstructionId instruction = Emit(
										VerificationOperation::IntegerConstant,
										TypeFor(expression),
										origin
									);
									m_function.instructions[instruction.value].immediate =
										std::uint64_t{0}
										- static_cast<std::uint64_t>(info->signed_constant.value);
									m_function.instructions[instruction.value].immediate_negative =
										true;
									return m_function.instructions[instruction.value].result;
								}
								if (info->interval.known
								    && info->interval.lower == info->interval.upper)
								{
									const VerificationOperation op =
										info->type == Type::Bool()
											? VerificationOperation::BoolConstant
											: VerificationOperation::IntegerConstant;
									const InstructionId instruction =
										Emit(op, TypeFor(expression), origin);
									m_function.instructions[instruction.value].immediate =
										info->interval.lower;
									return m_function.instructions[instruction.value].result;
								}
							}
							if (info && global != m_model.globals.end()
							    && info->type.kind == Type::Kind::Struct)
							{
								if (const ValueId folded =
								        LowerGlobalStructConstant(global->second, origin))
									return folded;
							}
							return LoadExpressionPlace(expression, origin);
						}
						if (info && info->type.kind == Type::Kind::Union && expression.first
						    && ((expression.first->kind == Expr::Kind::Name
						         && m_model.unions.count(expression.first->text) != 0)
						        || (expression.first->kind == Expr::Kind::Member
						            && expression.first->first
						            && expression.first->first->kind == Expr::Kind::Name
						            && m_model.unions.count(
										   expression.first->first->text + "."
										   + expression.first->text
									   ) != 0)))
						{
							const InstructionId instruction = Emit(
								VerificationOperation::ConstructUnion,
								TypeFor(expression),
								origin
							);
							if (info->interval.known)
								m_function.instructions[instruction.value].immediate =
									info->interval.lower;
							return m_function.instructions[instruction.value].result;
						}
						if (info && info->signed_constant.known && info->signed_constant.value < 0
						    && expression.text != "len")
						{
							const InstructionId constant = Emit(
								VerificationOperation::IntegerConstant,
								TypeFor(expression),
								origin
							);
							m_function.instructions[constant.value].immediate =
								std::uint64_t{0}
								- static_cast<std::uint64_t>(info->signed_constant.value);
							m_function.instructions[constant.value].immediate_negative = true;
							return m_function.instructions[constant.value].result;
						}
						if (info && info->interval.known && info->interval.lower == info->interval.upper
						    && expression.text != "len")
						{
							// Evaluate value receivers for side effects (e.g. `make(x).lanes`)
							// before folding to the constant lane count.
							if (expression.text == "lanes" && expression.first)
							{
								const ExpressionInfo* base_info = m_model.Get(expression.first.get());
								if (base_info
								    && (base_info->type.IsVector()
								        || base_info->type.IsVectorMask())
								    && expression.first->kind != Expr::Kind::Name)
								{
									const ValueId recv = LowerExpression(*expression.first, origin);
									if (recv)
										Emit(
											VerificationOperation::Discard,
											VerificationTypeId::Invalid(),
											origin,
											&recv,
											1
										);
								}
							}
							const InstructionId constant = Emit(
								VerificationOperation::IntegerConstant,
								TypeFor(expression),
								origin
							);
							m_function.instructions[constant.value].immediate = info->interval.lower;
							return m_function.instructions[constant.value].result;
						}
						if (expression.first)
						{
							const ExpressionInfo* base_info = m_model.Get(expression.first.get());
							if (base_info && base_info->type.kind == Type::Kind::Struct
							    && IsDirectPlaceChain(*expression.first))
							{
								const PlaceId field_place = PlaceForExpression(expression, origin);
								if (field_place)
								{
									const InstructionId load = Emit(
										VerificationOperation::Load,
										TypeFor(expression),
										origin
									);
									m_function.instructions[load.value].place = field_place;
									if (InRange(field_place, m_function.places.size()))
										m_function.instructions[load.value].region =
											m_function.places[field_place.value].region;
									return m_function.instructions[load.value].result;
								}
							}
						}
						const ExpressionInfo* member_base =
							expression.first ? m_model.Get(expression.first.get()) : nullptr;
						const ValueId base = LowerExpression(*expression.first, origin);
						const VerificationOperation operation =
							(expression.text == "len" && member_base
							 && member_base->type.IsSequence())
								? VerificationOperation::Length
								: VerificationOperation::Member;
						const InstructionId instruction = Emit(
							operation,
							TypeFor(expression),
							origin,
							&base,
							1
						);
						m_function.instructions[instruction.value].member = String(expression.text);
						m_function.instructions[instruction.value].place = PlaceForExpression(expression, origin);
						m_function.instructions[instruction.value].region =
							RegionForExpression(*expression.first, origin);
						if (expression.first)
						{
							const ExpressionInfo* base_info = m_model.Get(expression.first.get());
							if (base_info && base_info->type.kind == Type::Kind::Struct)
							{
								const auto struct_it = m_model.structs.find(base_info->type.name);
								if (struct_it != m_model.structs.end())
								{
									const auto field_it =
										struct_it->second.field_indices.find(expression.text);
									if (field_it != struct_it->second.field_indices.end())
										m_function.instructions[instruction.value].immediate =
											field_it->second;
								}
							}
						}
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::Range:
					{
						const ValueId operands[] = {
							LowerExpression(*expression.first, origin),
							LowerExpression(*expression.second, origin),
						};
						return EmitValue(
							VerificationOperation::Member,
							TypeFor(expression),
							origin,
							operands,
							2
						);
					}
				case Expr::Kind::Lut:
					{
						const ExpressionInfo* info = m_model.Get(&expression);
						if (info && info->type.kind == Type::Kind::Array && info->type.element)
						{
							const Type& elem_type = *info->type.element;
							// Always lower the default expression so nested aggregate
							// refinements and struct invariants are proved even when the
							// immediate element type is a struct or nested array.
							if (expression.first)
							{
								const ValueId def_val = LowerExpression(*expression.first, origin);
								if (def_val && !elem_type.refinement.empty())
									EmitRefinementForValue(
										elem_type,
										def_val,
										VerificationInvariantRole::RefinementCheck,
										origin
									);
							}
							if (!elem_type.refinement.empty())
							{
								for (std::size_t index = 0;
								     index + 1 < expression.arguments.size();
								     index += 2)
								{
									const Expr& val_expr = *expression.arguments[index + 1];
									if (val_expr.kind == Expr::Kind::Range && val_expr.first
									    && val_expr.second)
									{
										const ValueId lo_val =
											LowerExpression(*val_expr.first, origin);
										const ValueId hi_val =
											LowerExpression(*val_expr.second, origin);
										if (lo_val && hi_val)
										{
											const ValueId sym_val = EmitValue(
												VerificationOperation::RangeElement,
												TypeFor(elem_type),
												origin,
												nullptr,
												0
											);
											const ValueId ge_ops[2] = {sym_val, lo_val};
											const ValueId ge_cond   = EmitValue(
												VerificationOperation::GreaterEqual,
												TypeFor(Type::Bool()),
												origin,
												ge_ops,
												2
											);
											Emit(
												VerificationOperation::Assume,
												VerificationTypeId::Invalid(),
												origin,
												&ge_cond,
												1
											);
											const ValueId hi_ops[2] = {sym_val, hi_val};
											const ValueId hi_cond   = EmitValue(
												val_expr.text == ".."
													? VerificationOperation::Less
													: VerificationOperation::LessEqual,
												TypeFor(Type::Bool()),
												origin,
												hi_ops,
												2
											);
											Emit(
												VerificationOperation::Assume,
												VerificationTypeId::Invalid(),
												origin,
												&hi_cond,
												1
											);
											EmitRefinementForValue(
												elem_type,
												sym_val,
												VerificationInvariantRole::RefinementCheck,
												origin
											);
										}
									}
									else
									{
										const ValueId entry_val = LowerExpression(val_expr, origin);
										if (entry_val)
											EmitRefinementForValue(
												elem_type,
												entry_val,
												VerificationInvariantRole::RefinementCheck,
												origin
											);
									}
								}
							}
						}
						const InstructionId instruction = Emit(
							VerificationOperation::LookupTable,
							TypeFor(expression),
							origin
						);
						if (info && info->type.kind == Type::Kind::Array)
							m_function.instructions[instruction.value].immediate = info->type.array_length;
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::Sizeof:
				case Expr::Kind::Alignof:
					{
						const InstructionId instruction = Emit(
							VerificationOperation::IntegerConstant,
							TypeFor(expression),
							origin
						);
						const ExpressionInfo* info = m_model.Get(&expression);
						if (info && info->interval.known)
							m_function.instructions[instruction.value].immediate =
								info->interval.lower;
						return m_function.instructions[instruction.value].result;
					}
				case Expr::Kind::Old:
					{
						if (!expression.first)
							return ValueId::Invalid();
						const bool saved_old = m_in_old;
						m_in_old             = true;
						const ValueId value  = LowerExpression(*expression.first, origin);
						m_in_old             = saved_old;
						return value;
					}
				case Expr::Kind::Forall:
					{
						if (!expression.first || !expression.second || !expression.third)
							return ValueId::Invalid();
						const ValueId lo = LowerExpression(*expression.first, origin);
						const ValueId hi = LowerExpression(*expression.second, origin);
						Type          var_type = Type::Error();
						if (const ExpressionInfo* lo_info = m_model.Get(expression.first.get()))
							var_type = lo_info->type;
						else if (const ExpressionInfo* hi_info = m_model.Get(expression.second.get()))
							var_type = hi_info->type;
						const SymbolId var_symbol = EnsureSymbol(
							&expression,
							expression.text,
							var_type,
							VerificationSymbolKind::Quantifier,
							origin,
							false
						);
						const PlaceId var_place =
							InRange(var_symbol, m_function.symbols.size())
								? m_function.symbols[var_symbol.value].place
								: PlaceId::Invalid();
						const BlockId saved_current = m_current;
						const BlockId body_block    = NewBlock("forall.body", origin);
						SetCurrent(body_block);
						const ValueId body_cond = LowerExpression(*expression.third, origin);
						if (HasCurrent())
						{
							Emit(
								VerificationOperation::EnsuresClause,
								VerificationTypeId::Invalid(),
								origin,
								&body_cond,
								1
							);
							TerminateUnreachable(origin);
						}
						m_current = saved_current;
						const ValueId       operands[2] = {lo, hi};
						const InstructionId forall_inst = Emit(
							VerificationOperation::Forall,
							TypeFor(expression),
							origin,
							operands,
							2
						);
						m_function.instructions[forall_inst.value].place     = var_place;
						m_function.instructions[forall_inst.value].sub_block = body_block;
						m_function.instructions[forall_inst.value].immediate =
							expression.bool_value ? 1 : 0;
						return m_function.instructions[forall_inst.value].result;
					}
				case Expr::Kind::CompoundLiteral:
					{
						const ExpressionInfo* info = m_model.Get(&expression);
						if (!info)
							return ValueId::Invalid();
						if (info->type.kind == Type::Kind::Struct)
						{
							const auto found = m_model.structs.find(info->type.name);
							if (found == m_model.structs.end())
								return ValueId::Invalid();
							const StructSymbol&  structure = found->second;
							std::vector<ValueId> field_values(
								structure.fields.size(),
								ValueId::Invalid()
							);
							for (std::size_t index = 0; index < expression.initializers.size();
							     ++index)
							{
								const Expr::InitializerItem& item = expression.initializers[index];
								if (!item.value)
									continue;
								std::size_t field_index = index;
								if (!item.field_name.empty())
								{
									const auto it = structure.field_indices.find(item.field_name);
									if (it == structure.field_indices.end())
										continue;
									field_index = it->second;
								}
								if (field_index < field_values.size())
									field_values[field_index] =
										LowerExpression(*item.value, origin);
							}
							const ValueId constructed = EmitValue(
								VerificationOperation::ConstructAggregate,
								TypeFor(expression),
								origin,
								field_values.data(),
								field_values.size()
							);
							if (structure.has_invariants || structure.contains_invariants)
								EmitStructInvariantsForValues(
									structure,
									field_values,
									VerificationInvariantRole::StructCheck,
									origin
								);
							return constructed;
						}
						if (info->type.kind == Type::Kind::Union
						    && expression.initializers.size() == 1
						    && expression.initializers[0].value)
						{
							const ValueId payload =
								LowerExpression(*expression.initializers[0].value, origin);
							if (info->interval.known)
							{
								const auto uit = m_model.unions.find(info->type.name);
								if (uit != m_model.unions.end()
								    && info->interval.lower < uit->second.variants.size())
								{
									const Type& ptype =
										uit->second.variants[info->interval.lower].type;
									if (!ptype.refinement.empty())
										EmitRefinementForValue(
											ptype,
											payload,
											VerificationInvariantRole::RefinementCheck,
											origin
										);
								}
							}
							const InstructionId instruction = Emit(
								VerificationOperation::ConstructUnion,
								TypeFor(expression),
								origin,
								&payload,
								1
							);
							if (info->interval.known)
								m_function.instructions[instruction.value].immediate =
									info->interval.lower;
							return m_function.instructions[instruction.value].result;
						}
						std::vector<ValueId> elements;
						elements.reserve(expression.initializers.size());
						const bool check_elem_ref =
							info->type.kind == Type::Kind::Array && info->type.element
							&& !info->type.element->refinement.empty();
						for (const Expr::InitializerItem& item: expression.initializers)
							if (item.value)
							{
								const ValueId elem_val = LowerExpression(*item.value, origin);
								if (check_elem_ref && elem_val)
									EmitRefinementForValue(
										*info->type.element,
										elem_val,
										VerificationInvariantRole::RefinementCheck,
										origin
									);
								elements.push_back(elem_val);
							}
						return EmitValue(
							(info->type.IsVector() || info->type.IsVectorMask())
								? VerificationOperation::VectorConstruct
								: VerificationOperation::ConstructAggregate,
							TypeFor(expression),
							origin,
							elements.data(),
							elements.size()
						);
					}
			}
			return ValueId::Invalid();
		}

		ValueId FunctionBuilder::LowerCondition(const Expr& expression, OriginId parent)
		{
			++m_condition_depth;
			const ValueId result = LowerExpression(expression, parent);
			--m_condition_depth;
			return result;
		}

		void FunctionBuilder::EmitDefersToDepth(std::size_t depth, OriginId origin)
		{
			std::vector<DeferEntry> pending;
			for (std::size_t idx = m_defer_scopes.size(); idx > depth; --idx)
			{
				const auto& entries = m_defer_scopes[idx - 1].entries;
				for (auto it = entries.rbegin(); it != entries.rend(); ++it)
					if (it->body)
						pending.push_back(*it);
			}
			for (const DeferEntry& entry: pending)
			{
				if (!HasCurrent())
					break;
				const std::uint32_t saved_wrapping = m_wrapping_depth;
				const std::uint32_t saved_unsafe   = m_unsafe_depth;
				m_wrapping_depth                   = entry.wrapping_depth;
				m_unsafe_depth                     = entry.unsafe_depth;
				LowerStatement(*entry.body, origin);
				m_wrapping_depth = saved_wrapping;
				m_unsafe_depth   = saved_unsafe;
			}
		}

		void FunctionBuilder::EmitGotoDefers(std::size_t target_offset, OriginId origin)
		{
			std::vector<DeferEntry> pending;
			for (auto scope = m_defer_scopes.rbegin(); scope != m_defer_scopes.rend(); ++scope)
			{
				const bool target_in_scope = scope->span.begin.offset <= target_offset
				                          && target_offset < scope->span.end.offset;
				for (auto it = scope->entries.rbegin(); it != scope->entries.rend(); ++it)
					if (it->body && (!target_in_scope || it->declaration_offset > target_offset))
						pending.push_back(*it);
			}
			for (const DeferEntry& entry: pending)
			{
				if (!HasCurrent())
					break;
				const std::uint32_t saved_wrapping = m_wrapping_depth;
				const std::uint32_t saved_unsafe   = m_unsafe_depth;
				m_wrapping_depth                   = entry.wrapping_depth;
				m_unsafe_depth                     = entry.unsafe_depth;
				LowerStatement(*entry.body, origin);
				m_wrapping_depth = saved_wrapping;
				m_unsafe_depth   = saved_unsafe;
			}
		}

		void FunctionBuilder::LowerStatement(const Stmt& statement, OriginId parent)
		{
			const OriginId origin = NewOrigin(statement.span, OriginKind::Statement, parent);
			if (statement.kind == Stmt::Kind::Label)
			{
				const BlockId* label = m_labels.Find(&statement);
				if (!label)
					return;
				if (HasCurrent())
					TerminateJump(*label, VerificationEdgeKind::Normal, origin);
				SetCurrent(*label);
				return;
			}
			EnsureCurrent(origin);
			switch (statement.kind)
			{
				case Stmt::Kind::Block:
					m_defer_scopes.push_back(DeferScope{statement.span, {}});
					for (const auto& child: statement.statements)
						LowerStatement(*child, origin);
					if (HasCurrent())
						EmitDefersToDepth(m_defer_scopes.size() - 1, origin);
					m_defer_scopes.pop_back();
					break;
				case Stmt::Kind::Variable:
					{
						const auto type = m_model.statement_types.find(&statement);
						if (type == m_model.statement_types.end())
							break;
						const SymbolId symbol = EnsureSymbol(
							&statement,
							statement.name,
							type->second,
							VerificationSymbolKind::Local,
							origin,
							!statement.is_const
						);
						const PlaceId place = m_function.symbols[symbol.value].place;
						if (statement.is_const && type->second.kind == Type::Kind::Array
						    && statement.expression && InRange(place, m_function.places.size()))
						{
							const RegionId arr_region = m_function.places[place.value].region;
							if (InRange(arr_region, m_function.regions.size()))
							{
								const ConstElementRange range = ComputeConstArrayElementRange(
									type->second,
									statement.expression.get(),
									m_model
								);
								if (range.known)
								{
									VerificationRegion& reg = m_function.regions[arr_region.value];
									reg.has_const_element_range = true;
									reg.const_element_min_mag   = range.min_mag;
									reg.const_element_min_neg   = range.min_neg;
									reg.const_element_max_mag   = range.max_mag;
									reg.const_element_max_neg   = range.max_neg;
								}
							}
						}
						if (statement.array_extent && type != m_model.statement_types.end()
						    && type->second.kind == Type::Kind::DynamicArray)
						{
							const ValueId extent = LowerExpression(*statement.array_extent, origin);
							const InstructionId allocation = Emit(
								VerificationOperation::AllocateAutomatic,
								TypeFor(statement),
								origin,
								&extent,
								1
							);
							m_function.instructions[allocation.value].place = place;
							m_function.instructions[allocation.value].region =
								m_function.places[place.value].region;
							AddEffect(
								allocation,
								VerificationEffect{
									VerificationEffectKind::WriteRegion,
									place,
									m_function.instructions[allocation.value].region,
								}
							);
							if (statement.else_branch)
							{
								const InstructionId failed_inst = Emit(
									VerificationOperation::AllocationFailed,
									TypeFor(Type::Bool()),
									origin
								);
								const ValueId failed =
									m_function.instructions[failed_inst.value].result;
								const BlockId oom_block   = NewBlock("alloc.oom", origin);
								const BlockId ready_block = NewBlock("alloc.ready", origin);
								TerminateBranch(failed, oom_block, ready_block, origin, false);
								SetCurrent(oom_block);
								LowerStatement(*statement.else_branch, origin);
								if (HasCurrent())
									TerminateUnreachable(origin);
								SetCurrent(ready_block);
							}
						}
						if (statement.expression)
						{
							const ValueId value = LowerExpression(*statement.expression, origin);
							if (!type->second.refinement.empty())
								EmitRefinementForValue(
									type->second,
									value,
									VerificationInvariantRole::RefinementCheck,
									origin
								);
							if (type->second.kind == Type::Kind::Struct)
								StoreStructPlace(
									type->second,
									place,
									value,
									statement.expression.get(),
									origin
								);
							else if (type->second.kind == Type::Kind::Union)
								StoreUnionPlace(
									type->second,
									place,
									value,
									statement.expression.get(),
									PlaceId::Invalid(),
									origin
								);
							else
							{
								const InstructionId store = Emit(
									VerificationOperation::Store,
									VerificationTypeId::Invalid(),
									origin,
									&value,
									1
								);
								const RegionId dst_reg = m_function.places[place.value].region;
								m_function.instructions[store.value].place  = place;
								m_function.instructions[store.value].region = dst_reg;
								if (dst_reg
								    && (type->second.kind == Type::Kind::Slice
								        || type->second.kind == Type::Kind::Pointer))
								{
									const RegionId src_reg =
										RegionForExpression(*statement.expression, origin);
									if (src_reg && src_reg != dst_reg)
										m_function.region_alias_edges.emplace_back(
											dst_reg,
											src_reg
										);
									else if (!src_reg)
										m_function.unknown_alias_regions.push_back(dst_reg);
								}
								AddEffect(
									store,
									VerificationEffect{
										VerificationEffectKind::WritePlace,
										place,
										dst_reg,
									}
								);
								if (!type->second.refinement.empty())
								{
									const InstructionId load = Emit(
										VerificationOperation::Load,
										TypeFor(type->second),
										origin
									);
									m_function.instructions[load.value].place  = place;
									m_function.instructions[load.value].region =
										m_function.places[place.value].region;
									EmitRefinementForValue(
										type->second,
										m_function.instructions[load.value].result,
										VerificationInvariantRole::Assume,
										origin
									);
								}
							}
						}
						break;
					}
				case Stmt::Kind::Expression:
					if (statement.expression)
					{
						const ValueId value = LowerExpression(*statement.expression, origin);
						if (value)
							Emit(
								VerificationOperation::Discard,
								VerificationTypeId::Invalid(),
								origin,
								&value,
								1
							);
					}
					break;
				case Stmt::Kind::Assignment:
					if (statement.condition && statement.operation == "="
					    && statement.condition->kind == Expr::Kind::Name
					    && statement.condition->text == "_")
					{
						if (statement.expression)
						{
							const ValueId value = LowerExpression(*statement.expression, origin);
							if (value)
								Emit(
									VerificationOperation::Discard,
									VerificationTypeId::Invalid(),
									origin,
									&value,
									1
								);
						}
						break;
					}
					if (statement.condition
					    && (statement.expression || statement.operation == "++"
					        || statement.operation == "--"))
					{
						// Handle SIMD vector/mask lane assignments directly so the base,
						// index, RHS, and compound operator are each evaluated ONCE in source
						// order, and the vector is reloaded after any intervening side effects
						// before inserting the updated lane.
						if (statement.condition->kind == Expr::Kind::Index
						    && statement.condition->first && statement.condition->second)
						{
							const ExpressionInfo* base_info =
								m_model.Get(statement.condition->first.get());
							if (base_info
							    && (base_info->type.IsVector() || base_info->type.IsVectorMask()))
							{
								const ExpressionInfo* target_info =
									m_model.Get(statement.condition.get());
								const ValueId lane_idx =
									LowerExpression(*statement.condition->second, origin);
								ValueId old_lane;
								if (statement.operation != "=")
								{
									const ValueId old_vec =
										LowerExpression(*statement.condition->first, origin);
									const ValueId ext_ops[] = {old_vec, lane_idx};
									old_lane = EmitValue(
										VerificationOperation::VectorExtract,
										TypeFor(*statement.condition),
										origin,
										ext_ops,
										2
									);
								}
								ValueId lane_val;
								if (statement.operation == "++" || statement.operation == "--")
								{
									const InstructionId one = Emit(
										VerificationOperation::IntegerConstant,
										TypeFor(*statement.condition),
										origin
									);
									m_function.instructions[one.value].immediate = 1;
									const ValueId inc_ops[] = {
										old_lane,
										m_function.instructions[one.value].result,
									};
									const bool is_inc = statement.operation == "++";
									const VerificationOperation op =
										m_wrapping_depth != 0
											? (is_inc ? VerificationOperation::WrappingAdd
											          : VerificationOperation::WrappingSubtract)
											: (is_inc ? VerificationOperation::CheckedAdd
											          : VerificationOperation::CheckedSubtract);
									lane_val = EmitValue(
										op,
										TypeFor(*statement.condition),
										origin,
										inc_ops,
										2
									);
									m_function.instructions[
										m_function.values[lane_val.value].definition.value
									].is_augmented_assignment = true;
								}
								else
								{
									const ValueId rhs =
										LowerExpression(*statement.expression, origin);
									if (statement.operation == "=")
										lane_val = rhs;
									else
									{
										const ValueId bin_ops[] = {old_lane, rhs};
										Expr          synthetic(Expr::Kind::Binary, statement.span);
										synthetic.text = statement.operation.substr(
											0,
											statement.operation.size() - 1
										);
										const VerificationOperation op =
											target_info && target_info->type.IsConcreteFloat()
												? FloatingBinaryOperation(synthetic.text)
												: BinaryOperation(synthetic);
										lane_val = EmitValue(
											op,
											TypeFor(*statement.condition),
											origin,
											bin_ops,
											2
										);
										m_function.instructions[
											m_function.values[lane_val.value].definition.value
										].is_augmented_assignment = true;
									}
								}
								const ValueId cur_vec =
									LowerExpression(*statement.condition->first, origin);
								const ValueId ins_ops[]   = {cur_vec, lane_idx, lane_val};
								const ValueId updated_vec = EmitValue(
									VerificationOperation::VectorInsert,
									TypeFor(*statement.condition->first),
									origin,
									ins_ops,
									3
								);
								const PlaceId vec_place =
									PlaceForExpression(*statement.condition->first, origin);
								const InstructionId store = Emit(
									VerificationOperation::Store,
									VerificationTypeId::Invalid(),
									origin,
									&updated_vec,
									1
								);
								m_function.instructions[store.value].place = vec_place;
								if (vec_place && InRange(vec_place, m_function.places.size()))
								{
									m_function.instructions[store.value].region =
										m_function.places[vec_place.value].region;
									AddEffect(
										store,
										VerificationEffect{
											VerificationEffectKind::WritePlace,
											vec_place,
											m_function.places[vec_place.value].region,
										}
									);
								}
								else
								{
									AddEffect(
										store,
										VerificationEffect{
											VerificationEffectKind::UnknownWrite,
											PlaceId::Invalid(),
											RegionId::Invalid(),
										}
									);
								}
								break;
							}
						}
						const PlaceId place = PlaceForExpression(*statement.condition, origin);
						const bool    simple_name = IsDirectPlaceChain(*statement.condition);
						const ExpressionInfo* target_info = m_model.Get(statement.condition.get());
						ValueId target_value;
						if (!simple_name || statement.operation != "=")
							target_value = LowerExpression(*statement.condition, origin);
						ValueId value;
						if (statement.operation == "++" || statement.operation == "--")
						{
							const InstructionId one = Emit(
								VerificationOperation::IntegerConstant,
								TypeFor(*statement.condition),
								origin
							);
							m_function.instructions[one.value].immediate = 1;
							const ValueId operands[] = {
								target_value,
								m_function.instructions[one.value].result,
							};
							const bool is_inc = statement.operation == "++";
							const VerificationOperation operation =
								m_wrapping_depth != 0
									? (is_inc ? VerificationOperation::WrappingAdd
									          : VerificationOperation::WrappingSubtract)
									: (is_inc ? VerificationOperation::CheckedAdd
									          : VerificationOperation::CheckedSubtract);
							value = EmitValue(
								operation,
								TypeFor(*statement.condition),
								origin,
								operands,
								2
							);
							m_function.instructions[
								m_function.values[value.value].definition.value
							].is_augmented_assignment = true;
						}
						else
						{
							value = LowerExpression(*statement.expression, origin);
							if (statement.operation != "=")
							{
								const ValueId operands[] = {target_value, value};
								Expr synthetic(Expr::Kind::Binary, statement.span);
								synthetic.text =
									statement.operation.substr(0, statement.operation.size() - 1);
								const VerificationOperation operation =
									target_info && target_info->type.IsConcreteFloat()
										? FloatingBinaryOperation(synthetic.text)
										: BinaryOperation(synthetic);
								value = EmitValue(
									operation,
									TypeFor(*statement.condition),
									origin,
									operands,
									2
								);
								m_function.instructions[
									m_function.values[value.value].definition.value
								].is_augmented_assignment = true;
							}
						}
						if (simple_name && target_info
						    && target_info->type.kind == Type::Kind::Struct && place)
						{
							StoreStructPlace(
								target_info->type,
								place,
								value,
								statement.expression.get(),
								origin
							);
							if (statement.condition->kind == Expr::Kind::Member)
								EmitEnclosingStructInvariantChecks(*statement.condition, origin);
						}
						else if (simple_name && target_info
						         && target_info->type.kind == Type::Kind::Union && place)
						{
							StoreUnionPlace(
								target_info->type,
								place,
								value,
								statement.expression.get(),
								PlaceId::Invalid(),
								origin
							);
							if (statement.condition->kind == Expr::Kind::Member)
								EmitEnclosingStructInvariantChecks(*statement.condition, origin);
						}
						else
						{
							const ValueId store_operands[] = {target_value, value};
							const ValueId* first_store_operand = simple_name ? &store_operands[1]
							                                                 : store_operands;
							const std::size_t store_operand_count = simple_name ? 1 : 2;
							if (target_info && !target_info->type.refinement.empty())
								EmitRefinementForValue(
									target_info->type,
									value,
									VerificationInvariantRole::RefinementCheck,
									origin
								);
							const InstructionId store = Emit(
								VerificationOperation::Store,
								VerificationTypeId::Invalid(),
								origin,
								first_store_operand,
								store_operand_count
							);
							m_function.instructions[store.value].place = place;
							if (simple_name)
							{
								if (InRange(place, m_function.places.size()))
									m_function.instructions[store.value].region =
										m_function.places[place.value].region;
							}
							else
							{
								m_function.instructions[store.value].region =
									TargetWriteRegion(*statement.condition, origin);
							}
							auto writes_through_raw_pointer = [&](const Expr* cur) -> bool
							{
								while (cur)
								{
									if (cur->kind == Expr::Kind::Unary && cur->text == "*")
										return true;
									if (cur->kind == Expr::Kind::Index && cur->first)
									{
										if (const ExpressionInfo* base_info =
										        m_model.Get(cur->first.get());
										    base_info
										    && base_info->type.kind == Type::Kind::Pointer)
											return true;
										cur = cur->first.get();
										continue;
									}
									if (cur->kind == Expr::Kind::Member && cur->first)
									{
										if (const ExpressionInfo* base_info =
										        m_model.Get(cur->first.get());
										    base_info
										    && base_info->type.kind == Type::Kind::Pointer)
											return true;
										cur = cur->first.get();
										continue;
									}
									break;
								}
								return false;
							};
							if (writes_through_raw_pointer(statement.condition.get()))
							{
								m_function.instructions[store.value].place  = PlaceId::Invalid();
								m_function.instructions[store.value].region = RegionId::Invalid();
								AddEffect(
									store,
									VerificationEffect{
										VerificationEffectKind::UnknownWrite,
										PlaceId::Invalid(),
										UnknownRegion(origin),
									}
								);
								for (PlaceId escaped: m_address_taken_places)
									AddRecursivePlaceWriteEffects(
										store,
										escaped,
										RegionId::Invalid()
									);
							}
							else if (simple_name)
							{
								AddEffect(
									store,
									VerificationEffect{
										VerificationEffectKind::WritePlace,
										place,
										m_function.instructions[store.value].region,
									}
								);
							}
							else if (m_function.instructions[store.value].region)
							{
								AddEffect(
									store,
									VerificationEffect{
										VerificationEffectKind::WriteRegion,
										place,
										m_function.instructions[store.value].region,
									}
								);
							}
							else
							{
								AddEffect(
									store,
									VerificationEffect{
										VerificationEffectKind::UnknownWrite,
										place,
										UnknownRegion(origin),
									}
								);
								for (PlaceId escaped: m_address_taken_places)
									AddRecursivePlaceWriteEffects(
										store,
										escaped,
										RegionId::Invalid()
									);
							}
							if (simple_name && place && target_info
							    && (target_info->type.kind == Type::Kind::Slice
							        || target_info->type.kind == Type::Kind::Pointer)
							    && statement.expression)
							{
								const RegionId dst_reg =
									InRange(place, m_function.places.size())
										? m_function.places[place.value].region
										: RegionId::Invalid();
								if (dst_reg)
								{
									const RegionId src_reg =
										RegionForExpression(*statement.expression, origin);
									if (src_reg && src_reg != dst_reg)
										m_function.region_alias_edges.emplace_back(
											dst_reg,
											src_reg
										);
									else if (!src_reg)
										m_function.unknown_alias_regions.push_back(dst_reg);
								}
							}
							if (simple_name && statement.condition->kind == Expr::Kind::Member)
								EmitEnclosingStructInvariantChecks(*statement.condition, origin);
							else if (!simple_name && statement.condition->kind == Expr::Kind::Member
							         && statement.condition->first)
							{
								// Walk up the entire Member chain (e.g. `arr[i].a.b.c = val`) so
								// every enclosing struct invariant is verified, not just the
								// innermost struct.
								const Expr* cur_member = statement.condition.get();
								ValueId     cur_val    = value;
								while (cur_member && cur_member->kind == Expr::Kind::Member
								       && cur_member->first)
								{
									const ExpressionInfo* base_info =
										m_model.Get(cur_member->first.get());
									if (!base_info
									    || base_info->type.kind != Type::Kind::Struct)
										break;
									const auto found = m_model.structs.find(base_info->type.name);
									if (found == m_model.structs.end())
										break;
									const StructSymbol& structure = found->second;
									const ValueId       base_val  = LowerExpression(
										*cur_member->first,
										origin
									);
									std::vector<ValueId> field_values;
									field_values.reserve(structure.fields.size());
									for (const StructFieldSymbol& field: structure.fields)
									{
										if (field.name == cur_member->text)
											field_values.push_back(cur_val);
										else
										{
											const InstructionId extract = Emit(
												VerificationOperation::Member,
												TypeFor(field.type),
												origin,
												&base_val,
												1
											);
											m_function.instructions[extract.value].member =
												String(field.name);
											m_function.instructions[extract.value].immediate =
												field.index;
											field_values.push_back(
												m_function.instructions[extract.value].result
											);
										}
									}
									if (structure.has_invariants)
										EmitStructInvariantsForValues(
											structure,
											field_values,
											VerificationInvariantRole::StructCheck,
											origin
										);
									cur_val = EmitValue(
										VerificationOperation::ConstructAggregate,
										TypeFor(base_info->type),
										origin,
										field_values.data(),
										field_values.size()
									);
									cur_member = cur_member->first.get();
								}
							}
						}
					}
					break;
				case Stmt::Kind::Return:
					{
						const ValueId ret_val =
							statement.expression ? LowerExpression(*statement.expression, origin)
							                     : ValueId::Invalid();
						if (ret_val && m_declaration)
						{
							const auto fn_sym = m_model.functions.find(m_symbol_key);
							if (fn_sym != m_model.functions.end()
							    && !fn_sym->second.return_type.refinement.empty())
								EmitRefinementForValue(
									fn_sym->second.return_type,
									ret_val,
									VerificationInvariantRole::RefinementCheck,
									origin
								);
						}
						EmitDefersToDepth(0, origin);
						if (HasCurrent())
						{
							EmitEnsuresChecks(ret_val, origin);
							TerminateReturn(ret_val, origin);
						}
						break;
					}
				case Stmt::Kind::If:
					{
						if (const ExpressionInfo* cond_info = m_model.Get(statement.condition.get());
						    cond_info && cond_info->comptime_bool.has_value())
						{
							if (*cond_info->comptime_bool)
							{
								if (statement.then_branch)
									LowerStatement(*statement.then_branch, origin);
							}
							else if (statement.else_branch)
							{
								LowerStatement(*statement.else_branch, origin);
							}
							break;
						}
						const ValueId condition = LowerCondition(*statement.condition, origin);
						const BlockId then_block = NewBlock("if.then", origin);
						const BlockId else_block = NewBlock("if.else", origin);
						const BlockId merge_block = NewBlock("if.merge", origin);
						TerminateBranch(condition, then_block, else_block, origin, true);
						SetCurrent(then_block);
						if (statement.then_branch)
							LowerStatement(*statement.then_branch, origin);
						if (HasCurrent())
							TerminateJump(merge_block, VerificationEdgeKind::Normal, origin);
						SetCurrent(else_block);
						if (statement.else_branch)
							LowerStatement(*statement.else_branch, origin);
						if (HasCurrent())
							TerminateJump(merge_block, VerificationEdgeKind::Normal, origin);
						SetCurrent(merge_block);
						break;
					}
				case Stmt::Kind::While:
					{
						const BlockId header = NewBlock("while.header", origin);
						const BlockId body   = NewBlock("while.body", origin);
						const BlockId exit   = NewBlock("while.exit", origin);
						if (!statement.invariants.empty())
							EmitInvariants(
								statement.invariants,
								VerificationInvariantRole::Entry,
								origin
							);
						TerminateJump(header, VerificationEdgeKind::Normal, origin);
						SetCurrent(header);
						if (!statement.invariants.empty())
							EmitInvariants(
								statement.invariants,
								VerificationInvariantRole::Assume,
								origin
							);
						const bool cond_may_mutate =
							ConditionMayHaveSideEffects(statement.condition.get());
						PlaceId dec_place;
						if (statement.decreases && cond_may_mutate)
							dec_place = EmitDecreasesEntry(*statement.decreases, origin);
						const ValueId condition = LowerCondition(*statement.condition, origin);
						TerminateBranch(condition, body, exit, origin, true);
						SetCurrent(body);
						if (statement.decreases && !cond_may_mutate)
							dec_place = EmitDecreasesEntry(*statement.decreases, origin);
						m_loops.push_back(
							LoopTargets{
								exit,
								header,
								&statement.invariants,
								statement.decreases.get(),
								dec_place,
								true,
								statement.decreases != nullptr,
								m_defer_scopes.size(),
							}
						);
						if (statement.then_branch)
							LowerStatement(*statement.then_branch, origin);
						if (HasCurrent())
						{
							if (statement.decreases && dec_place)
								EmitDecreasesCheck(*statement.decreases, dec_place, origin);
							if (!statement.invariants.empty())
								EmitInvariants(
									statement.invariants,
									VerificationInvariantRole::BackEdge,
									origin
								);
							TerminateJump(header, VerificationEdgeKind::Normal, origin);
						}
						m_loops.pop_back();
						SetCurrent(exit);
						break;
					}
				case Stmt::Kind::RangeFor:
					{
						const ValueId sequence = LowerExpression(*statement.expression, origin);
						const ExpressionInfo* sequence_info = m_model.Get(statement.expression.get());
						Type element_type = sequence_info && sequence_info->type.element
						                  ? *sequence_info->type.element
						                  : Type::Error();
						const SymbolId symbol = EnsureSymbol(
							&statement,
							statement.name,
							element_type,
							VerificationSymbolKind::RangeVariable,
							origin,
							false
						);
						const BlockId header = NewBlock("range.header", origin);
						const BlockId body   = NewBlock("range.body", origin);
						const BlockId exit   = NewBlock("range.exit", origin);
						TerminateJump(header, VerificationEdgeKind::Normal, origin);
						SetCurrent(header);
						const ValueId has_next = EmitValue(
							VerificationOperation::RangeHasNext,
							TypeFor(Type::Bool()),
							origin,
							&sequence,
							1
						);
						TerminateBranch(has_next, body, exit, origin);
						SetCurrent(body);
						const ValueId element = EmitValue(
							VerificationOperation::RangeElement,
							TypeFor(element_type),
							origin,
							&sequence,
							1
						);
						if (element_type.kind == Type::Kind::Struct)
							StoreStructPlace(
								element_type,
								m_function.symbols[symbol.value].place,
								element,
								nullptr,
								origin
							);
						else if (element_type.kind == Type::Kind::Union)
							StoreUnionPlace(
								element_type,
								m_function.symbols[symbol.value].place,
								element,
								nullptr,
								PlaceId::Invalid(),
								origin
							);
						else
						{
							const InstructionId store = Emit(
								VerificationOperation::Store,
								VerificationTypeId::Invalid(),
								origin,
								&element,
								1
							);
							m_function.instructions[store.value].place =
								m_function.symbols[symbol.value].place;
							AddEffect(
								store,
								VerificationEffect{
									VerificationEffectKind::WritePlace,
									m_function.symbols[symbol.value].place,
									RegionId::Invalid(),
								}
							);
						}
						if (TypeContainsSliceOrPointer(element_type, m_model))
						{
							const PlaceId loop_place = m_function.symbols[symbol.value].place;
							if (InRange(loop_place, m_function.places.size())
							    && m_function.places[loop_place.value].region)
								m_function.unknown_alias_regions.push_back(
									m_function.places[loop_place.value].region
								);
						}
						m_loops.push_back(
							LoopTargets{
								exit,
								header,
								nullptr,
								nullptr,
								PlaceId::Invalid(),
								false,
								false,
								m_defer_scopes.size(),
							}
						);
						if (statement.then_branch)
							LowerStatement(*statement.then_branch, origin);
						if (HasCurrent())
							TerminateJump(header, VerificationEdgeKind::Normal, origin);
						m_loops.pop_back();
						SetCurrent(exit);
						break;
					}
				case Stmt::Kind::CFor:
					{
						if (statement.initializer)
							LowerStatement(*statement.initializer, origin);
						// Auto-synthesize `lo <= i` on canonical counting `for` loops
						// (`for (T i = lo; i < hi; i++)` / `i += 1`) when the user did
						// not write explicit `invariant` clauses and `i` is not mutated
						// in the loop body. This eliminates boilerplate `invariant i >= 0`
						// on signed C-style loops and `invariant i >= start` on offset loops,
						// while still emitting full Entry/Assume/BackEdge VerificationIR
						// invariants checked by the prover and proof kernel.
						PlaceId auto_idx_place;
						ValueId auto_lo_val;
						if (statement.invariants.empty() && m_wrapping_depth == 0
						    && statement.initializer
						    && statement.initializer->kind == Stmt::Kind::Variable
						    && !statement.initializer->is_const
						    && statement.initializer->expression && statement.condition
						    && !ConditionMayHaveSideEffects(statement.condition.get())
						    && statement.condition->kind == Expr::Kind::Binary
						    && statement.condition->text == "<" && statement.condition->first
						    && statement.condition->first->kind == Expr::Kind::Name
						    && statement.condition->first->text == statement.initializer->name
						    && statement.iteration
						    && statement.iteration->kind == Stmt::Kind::Assignment
						    && statement.iteration->condition
						    && statement.iteration->condition->kind == Expr::Kind::Name
						    && statement.iteration->condition->text == statement.initializer->name
						    && (statement.iteration->operation == "++"
						        || (statement.iteration->operation == "+="
						            && statement.iteration->expression
						            && statement.iteration->expression->kind == Expr::Kind::Integer
						            && statement.iteration->expression->integer_literal_valid
						            && statement.iteration->expression->integer_value == 1)))
						{
							const auto init_type_it =
								m_model.statement_types.find(statement.initializer.get());
							const bool is_unsigned_zero =
								init_type_it != m_model.statement_types.end()
								&& init_type_it->second.IsConcreteInteger()
								&& !init_type_it->second.is_signed
								&& statement.initializer->expression->kind == Expr::Kind::Integer
								&& statement.initializer->expression->integer_literal_valid
								&& statement.initializer->expression->integer_value == 0;
							if (init_type_it != m_model.statement_types.end()
							    && init_type_it->second.IsConcreteInteger() && !is_unsigned_zero
							    && m_ast_address_taken_symbols.count(statement.initializer.get())
							           == 0)
							{
								const void* idx_sym = statement.initializer.get();
								bool        clean_body = true;
								auto        check_body = [&](const auto& self, const Stmt* s) -> void
								{
									if (!s || !clean_body)
										return;
									if (s->kind == Stmt::Kind::Unsafe
									    || s->kind == Stmt::Kind::Wrapping
									    || s->kind == Stmt::Kind::Goto)
									{
										clean_body = false;
										return;
									}
									if (s->kind == Stmt::Kind::Assignment && s->condition)
									{
										const Expr* root = s->condition.get();
										while (root
										       && (root->kind == Expr::Kind::Member
										           || root->kind == Expr::Kind::Index))
											root = root->first.get();
										if (root)
											if (const ExpressionInfo* ri = m_model.Get(root);
											    ri && ri->symbol == idx_sym)
											{
												clean_body = false;
												return;
											}
									}
									auto check_expr = [&](const auto& eself, const Expr* e) -> void
									{
										if (!e || !clean_body)
											return;
										if (e->kind == Expr::Kind::Call)
										{
											if (const auto cit = m_model.resolved_calls.find(e);
											    cit != m_model.resolved_calls.end())
											{
												if (const auto fit =
												        m_model.functions.find(cit->second);
												    fit != m_model.functions.end())
												{
													const std::size_t n = std::min(
														e->arguments.size(),
														fit->second.parameters.size()
													);
													for (std::size_t ai = 0; ai < n; ++ai)
														if (fit->second.parameters[ai].out
														    && e->arguments[ai])
														{
															if (const ExpressionInfo* ai_info =
															        m_model.Get(
																		e->arguments[ai].get()
																	);
															    ai_info
															    && ai_info->symbol == idx_sym)
															{
																clean_body = false;
																return;
															}
														}
												}
											}
										}
										eself(eself, e->first.get());
										eself(eself, e->second.get());
										eself(eself, e->third.get());
										for (const auto& a: e->arguments)
											eself(eself, a.get());
										for (const auto& it: e->initializers)
											eself(eself, it.value.get());
									};
									check_expr(check_expr, s->condition.get());
									check_expr(check_expr, s->expression.get());
									self(self, s->initializer.get());
									self(self, s->iteration.get());
									self(self, s->then_branch.get());
									self(self, s->else_branch.get());
									for (const auto& c: s->statements)
										self(self, c.get());
									for (const auto& arm: s->arms)
										self(self, arm.get());
								};
								check_body(check_body, statement.then_branch.get());
								if (clean_body)
								{
									const PlaceId p =
										PlaceForExpression(*statement.condition->first, origin);
									if (p && InRange(p, m_function.places.size()))
									{
										auto_idx_place = p;
										const InstructionId load = Emit(
											VerificationOperation::Load,
											m_function.places[p.value].type,
											origin
										);
										m_function.instructions[load.value].place = p;
										auto_lo_val =
											m_function.instructions[load.value].result;
									}
								}
							}
						}
						auto emit_auto_lower_bound = [&](VerificationInvariantRole role)
						{
							if (!auto_idx_place || !auto_lo_val)
								return;
							const InstructionId cur_load = Emit(
								VerificationOperation::Load,
								m_function.places[auto_idx_place.value].type,
								origin
							);
							m_function.instructions[cur_load.value].place = auto_idx_place;
							const ValueId cmp_ops[2] = {
								auto_lo_val,
								m_function.instructions[cur_load.value].result,
							};
							const ValueId cmp = EmitValue(
								VerificationOperation::LessEqual,
								TypeFor(Type::Bool()),
								origin,
								cmp_ops,
								2
							);
							const InstructionId inv = Emit(
								VerificationOperation::LoopInvariant,
								VerificationTypeId::Invalid(),
								origin,
								&cmp,
								1
							);
							m_function.instructions[inv.value].invariant_role = role;
						};
						const BlockId header    = NewBlock("for.header", origin);
						const BlockId body      = NewBlock("for.body", origin);
						const BlockId iteration = NewBlock("for.iteration", origin);
						const BlockId exit      = NewBlock("for.exit", origin);
						if (!statement.invariants.empty())
							EmitInvariants(
								statement.invariants,
								VerificationInvariantRole::Entry,
								origin
							);
						else
							emit_auto_lower_bound(VerificationInvariantRole::Entry);
						TerminateJump(header, VerificationEdgeKind::Normal, origin);
						SetCurrent(header);
						if (!statement.invariants.empty())
							EmitInvariants(
								statement.invariants,
								VerificationInvariantRole::Assume,
								origin
							);
						else
							emit_auto_lower_bound(VerificationInvariantRole::Assume);
						const bool cond_may_mutate =
							statement.condition
							&& ConditionMayHaveSideEffects(statement.condition.get());
						PlaceId dec_place;
						if (statement.decreases && cond_may_mutate)
							dec_place = EmitDecreasesEntry(*statement.decreases, origin);
						if (statement.condition)
							TerminateBranch(
								LowerCondition(*statement.condition, origin),
								body,
								exit,
								origin,
								true
							);
						else
							TerminateJump(body, VerificationEdgeKind::Normal, origin);
						SetCurrent(body);
						if (statement.decreases && !cond_may_mutate)
							dec_place = EmitDecreasesEntry(*statement.decreases, origin);
						m_loops.push_back(
							LoopTargets{
								exit,
								iteration,
								&statement.invariants,
								statement.decreases.get(),
								dec_place,
								false,
								false,
								m_defer_scopes.size(),
							}
						);
						if (statement.then_branch)
							LowerStatement(*statement.then_branch, origin);
						if (HasCurrent())
							TerminateJump(iteration, VerificationEdgeKind::Normal, origin);
						SetCurrent(iteration);
						if (statement.iteration)
							LowerStatement(*statement.iteration, origin);
						if (HasCurrent())
						{
							if (statement.decreases && dec_place)
								EmitDecreasesCheck(*statement.decreases, dec_place, origin);
							if (!statement.invariants.empty())
								EmitInvariants(
									statement.invariants,
									VerificationInvariantRole::BackEdge,
									origin
								);
							else
								emit_auto_lower_bound(VerificationInvariantRole::BackEdge);
							TerminateJump(header, VerificationEdgeKind::Normal, origin);
						}
						m_loops.pop_back();
						SetCurrent(exit);
						break;
					}
				case Stmt::Kind::Match:
					{
						const ExpressionInfo* subject_info = m_model.Get(statement.expression.get());
						if (subject_info && subject_info->type.kind == Type::Kind::Union)
						{
							const auto union_it = m_model.unions.find(subject_info->type.name);
							const auto arms_it  = m_model.union_match_arms.find(&statement);
							if (union_it == m_model.unions.end()
							    || arms_it == m_model.union_match_arms.end())
								break;
							const UnionSymbol& tagged = union_it->second;
							const Type         tag_type = Type::Integer(
                                tagged.tag_bit_width,
                                false,
                                "u" + std::to_string(tagged.tag_bit_width)
                            );
							const bool    is_direct = IsDirectPlaceChain(*statement.expression);
							const PlaceId subject_place =
								is_direct ? PlaceForExpression(*statement.expression, origin)
								          : PlaceId::Invalid();
							const ValueId subject_val = LowerExpression(*statement.expression, origin);
							ValueId       tag_val;
							if (subject_place)
							{
								const PlaceId tag_place = FieldPlace(subject_place, 0);
								if (tag_place)
								{
									const InstructionId load =
										Emit(VerificationOperation::Load, TypeFor(tag_type), origin);
									m_function.instructions[load.value].place = tag_place;
									tag_val = m_function.instructions[load.value].result;
								}
							}
							if (!tag_val)
								tag_val = EmitValue(
									VerificationOperation::UnionTag,
									TypeFor(tag_type),
									origin,
									&subject_val,
									1
								);
							const BlockId       merge = NewBlock("match.merge", origin);
							const std::uint32_t first_arm =
								static_cast<std::uint32_t>(m_function.blocks.size());
							const std::uint32_t first_edge =
								static_cast<std::uint32_t>(m_function.edges.size());
							for (std::size_t index = 0; index < statement.arms.size(); ++index)
							{
								const BlockId    arm = NewBlock("match.arm", origin);
								VerificationEdge edge;
								edge.to     = arm;
								edge.origin = origin;
								if (index >= arms_it->second.size() || !arms_it->second[index])
									edge.kind = VerificationEdgeKind::Default;
								else
								{
									edge.kind       = VerificationEdgeKind::Case;
									edge.case_lower = arms_it->second[index]->tag;
									edge.case_upper = arms_it->second[index]->tag;
								}
								m_function.edges.push_back(edge);
							}
							TerminateSwitch(tag_val, first_edge, origin);
							for (std::size_t index = 0; index < statement.arms.size(); ++index)
							{
								SetCurrent(BlockId::FromIndex(first_arm + index));
								if (index < arms_it->second.size() && arms_it->second[index]
								    && arms_it->second[index]->has_payload
								    && !arms_it->second[index]->binding_name.empty())
								{
									const UnionMatchArmInfo& arm_info = *arms_it->second[index];
									const SymbolId           bind_sym = EnsureSymbol(
                                        arm_info.binding_symbol,
                                        arm_info.binding_name,
                                        arm_info.payload_type,
                                        VerificationSymbolKind::Local,
                                        origin,
                                        false
                                    );
									const PlaceId bind_place =
										m_function.symbols[bind_sym.value].place;
									const PlaceId src_payload_place =
										subject_place
											? FieldPlace(subject_place, 1u + arm_info.tag)
											: PlaceId::Invalid();
									if (src_payload_place)
									{
										if (arm_info.payload_type.kind == Type::Kind::Struct)
										{
											CopyAggregatePlace(
												arm_info.payload_type,
												bind_place,
												src_payload_place,
												origin
											);
											const auto struct_it =
												m_model.structs.find(arm_info.payload_type.name);
											if (struct_it != m_model.structs.end()
											    && struct_it->second.contains_invariants)
												EmitStructInvariantsForPlace(
													arm_info.payload_type,
													bind_place,
													VerificationInvariantRole::Assume,
													origin,
													true
												);
										}
										else if (arm_info.payload_type.kind == Type::Kind::Union)
										{
											CopyAggregatePlace(
												arm_info.payload_type,
												bind_place,
												src_payload_place,
												origin
											);
										}
										else
										{
											const InstructionId load = Emit(
												VerificationOperation::Load,
												TypeFor(arm_info.payload_type),
												origin
											);
											m_function.instructions[load.value].place =
												src_payload_place;
											const ValueId val =
												m_function.instructions[load.value].result;
											const InstructionId st = Emit(
												VerificationOperation::Store,
												VerificationTypeId::Invalid(),
												origin,
												&val,
												1
											);
											m_function.instructions[st.value].place = bind_place;
											if (TypeContainsSliceOrPointer(
													arm_info.payload_type,
													m_model
												)
											    && InRange(bind_place, m_function.places.size()))
											{
												const RegionId dr =
													m_function.places[bind_place.value].region;
												const RegionId sr =
													InRange(
														src_payload_place,
														m_function.places.size()
													)
														? m_function.places[src_payload_place.value]
															  .region
														: RegionId::Invalid();
												if (dr)
												{
													if (sr && sr != dr)
														m_function.region_alias_edges.emplace_back(
															dr,
															sr
														);
													else if (!sr)
														m_function.unknown_alias_regions.push_back(
															dr
														);
												}
											}
											AddEffect(
												st,
												VerificationEffect{
													VerificationEffectKind::WritePlace,
													bind_place,
													RegionId::Invalid(),
												}
											);
											if (!arm_info.payload_type.refinement.empty())
											{
												const InstructionId bload = Emit(
													VerificationOperation::Load,
													TypeFor(arm_info.payload_type),
													origin
												);
												m_function.instructions[bload.value].place =
													bind_place;
												EmitRefinementForValue(
													arm_info.payload_type,
													m_function.instructions[bload.value].result,
													VerificationInvariantRole::Assume,
													origin
												);
											}
										}
									}
									else
									{
										const InstructionId extract = Emit(
											VerificationOperation::UnionPayload,
											TypeFor(arm_info.payload_type),
											origin,
											&subject_val,
											1
										);
										m_function.instructions[extract.value].immediate =
											arm_info.tag;
										const ValueId payload_val =
											m_function.instructions[extract.value].result;
										if (arm_info.payload_type.kind == Type::Kind::Struct)
											StoreStructPlace(
												arm_info.payload_type,
												bind_place,
												payload_val,
												nullptr,
												origin
											);
										else if (arm_info.payload_type.kind == Type::Kind::Union)
											StoreUnionPlace(
												arm_info.payload_type,
												bind_place,
												payload_val,
												nullptr,
												PlaceId::Invalid(),
												origin
											);
										else
										{
											const InstructionId st = Emit(
												VerificationOperation::Store,
												VerificationTypeId::Invalid(),
												origin,
												&payload_val,
												1
											);
											m_function.instructions[st.value].place = bind_place;
											AddEffect(
												st,
												VerificationEffect{
													VerificationEffectKind::WritePlace,
													bind_place,
													RegionId::Invalid(),
												}
											);
											if (!arm_info.payload_type.refinement.empty())
											{
												const InstructionId bload = Emit(
													VerificationOperation::Load,
													TypeFor(arm_info.payload_type),
													origin
												);
												m_function.instructions[bload.value].place =
													bind_place;
												EmitRefinementForValue(
													arm_info.payload_type,
													m_function.instructions[bload.value].result,
													VerificationInvariantRole::Assume,
													origin
												);
											}
										}
										if (TypeContainsSliceOrPointer(
												arm_info.payload_type,
												m_model
											)
										    && InRange(bind_place, m_function.places.size())
										    && m_function.places[bind_place.value].region)
											m_function.unknown_alias_regions.push_back(
												m_function.places[bind_place.value].region
											);
									}
								}
								LowerStatement(*statement.arms[index], origin);
								if (HasCurrent())
									TerminateJump(merge, VerificationEdgeKind::Normal, origin);
							}
							SetCurrent(merge);
							break;
						}
						const ValueId subject = LowerExpression(*statement.expression, origin);
						const BlockId merge = NewBlock("match.merge", origin);
						const std::uint32_t first_arm = static_cast<std::uint32_t>(
							m_function.blocks.size()
						);
						const std::uint32_t first_edge = static_cast<std::uint32_t>(
							m_function.edges.size()
						);
						for (std::size_t index = 0; index < statement.arms.size(); ++index)
						{
							const BlockId arm = NewBlock("match.arm", origin);
							VerificationEdge edge;
							edge.to     = arm;
							edge.origin = origin;
							if (index >= statement.patterns.size() || !statement.patterns[index])
								edge.kind = VerificationEdgeKind::Default;
							else
							{
								edge.kind = VerificationEdgeKind::Case;
								const Expr& pattern = *statement.patterns[index];
								const Expr* first = pattern.kind == Expr::Kind::Range
								                  ? pattern.first.get()
								                  : &pattern;
								const Expr* last = pattern.kind == Expr::Kind::Range
								                 ? pattern.second.get()
								                 : &pattern;
								const ExpressionInfo* first_info = m_model.Get(first);
								const ExpressionInfo* last_info  = m_model.Get(last);
								if (first_info && first_info->signed_constant.known
								    && first_info->signed_constant.value < 0)
								{
									edge.case_lower =
										std::uint64_t{0}
										- static_cast<std::uint64_t>(
											first_info->signed_constant.value
										);
									edge.case_lower_negative = true;
								}
								else if (first_info && first_info->interval.known)
									edge.case_lower = first_info->interval.lower;
								const bool exclusive =
									pattern.kind == Expr::Kind::Range && pattern.text == "..";
								if (last_info && last_info->signed_constant.known
								    && last_info->signed_constant.value < 0)
								{
									edge.case_upper =
										(std::uint64_t{0}
										 - static_cast<std::uint64_t>(
											 last_info->signed_constant.value
										 ))
										+ (exclusive ? 1u : 0u);
									edge.case_upper_negative = true;
								}
								else if (last_info && last_info->interval.known)
								{
									if (exclusive && last_info->interval.upper == 0)
									{
										edge.case_upper          = 1;
										edge.case_upper_negative = true;
									}
									else
										edge.case_upper =
											last_info->interval.upper - (exclusive ? 1u : 0u);
								}
							}
							m_function.edges.push_back(edge);
						}
						TerminateSwitch(subject, first_edge, origin);
						for (std::size_t index = 0; index < statement.arms.size(); ++index)
						{
							SetCurrent(BlockId::FromIndex(first_arm + index));
							LowerStatement(*statement.arms[index], origin);
							if (HasCurrent())
								TerminateJump(merge, VerificationEdgeKind::Normal, origin);
						}
						SetCurrent(merge);
						break;
					}
				case Stmt::Kind::Break:
					if (!m_loops.empty())
					{
						EmitDefersToDepth(m_loops.back().defer_scope_depth, origin);
						if (HasCurrent())
							TerminateJump(
								m_loops.back().break_target,
								VerificationEdgeKind::Break,
								origin
							);
					}
					break;
				case Stmt::Kind::Continue:
					if (!m_loops.empty())
					{
						EmitDefersToDepth(m_loops.back().defer_scope_depth, origin);
						if (HasCurrent())
						{
							if (m_loops.back().check_decreases_on_continue
							    && m_loops.back().decreases && m_loops.back().decreases_place)
								EmitDecreasesCheck(
									*m_loops.back().decreases,
									m_loops.back().decreases_place,
									origin
								);
							if (m_loops.back().check_invariant_on_continue
							    && m_loops.back().invariants && !m_loops.back().invariants->empty())
								EmitInvariants(
									*m_loops.back().invariants,
									VerificationInvariantRole::ContinueEdge,
									origin
								);
							TerminateJump(
								m_loops.back().continue_target,
								VerificationEdgeKind::Continue,
								origin
							);
						}
					}
					break;
				case Stmt::Kind::Goto:
					{
						const auto target = m_model.jump_targets.find(&statement);
						if (target != m_model.jump_targets.end())
						{
							EmitGotoDefers(target->second->span.begin.offset, origin);
							if (HasCurrent())
								if (const BlockId* block = m_labels.Find(target->second))
									TerminateJump(*block, VerificationEdgeKind::Goto, origin);
						}
						break;
					}
				case Stmt::Kind::Label: break;
				case Stmt::Kind::Wrapping:
					++m_wrapping_depth;
					if (statement.then_branch)
						LowerStatement(*statement.then_branch, origin);
					--m_wrapping_depth;
					break;
				case Stmt::Kind::Unsafe:
					++m_unsafe_depth;
					if (statement.then_branch)
						LowerStatement(*statement.then_branch, origin);
					--m_unsafe_depth;
					break;
				case Stmt::Kind::Defer:
					if (!m_defer_scopes.empty() && statement.then_branch)
						m_defer_scopes.back().entries.push_back(
							DeferEntry{
								statement.then_branch.get(),
								statement.span.begin.offset,
								m_wrapping_depth,
								m_unsafe_depth,
							}
						);
					break;
				case Stmt::Kind::Assert:
					if (statement.condition)
					{
						const OriginId assert_origin =
							NewOrigin(statement.condition->span, OriginKind::Contract, origin);
						const ValueId condition = LowerExpression(*statement.condition, assert_origin);
						if (HasCurrent())
							Emit(
								VerificationOperation::Assert,
								VerificationTypeId::Invalid(),
								assert_origin,
								&condition,
								1
							);
					}
					break;
			}
		}

		void FunctionBuilder::Build()
		{
			if (m_global)
			{
				const auto symbol = m_model.globals.find(m_symbol_key);
				if (symbol == m_model.globals.end() || !m_global->value)
					return;
				m_function.return_type = TypeFor(symbol->second.type);
				m_function_origin = NewOrigin(
					m_global->span,
					OriginKind::Global,
					m_owner.m_result.module.origin
				);
				m_function.origin = m_function_origin;
				m_function.entry  = NewBlock("global.entry", m_function_origin);
				SetCurrent(m_function.entry);
				const ValueId init_val = LowerExpression(*m_global->value, m_function_origin);
				if (!symbol->second.type.refinement.empty() && init_val)
					EmitRefinementForValue(
						symbol->second.type,
						init_val,
						VerificationInvariantRole::RefinementCheck,
						m_function_origin
					);
				TerminateReturn(init_val, m_function_origin);
				return;
			}
			if (!m_declaration)
				return;
			const auto symbol = m_model.functions.find(m_symbol_key);
			if (symbol == m_model.functions.end())
				return;
			m_function.return_type = TypeFor(symbol->second.return_type);
			m_function_origin = NewOrigin(
				m_declaration->span,
				OriginKind::Function,
				m_owner.m_result.module.origin
			);
			m_function.origin = m_function_origin;
			m_function.entry = NewBlock("entry", m_function_origin);
			SetCurrent(m_function.entry);
			// Pre-scan the entire function body for address-taken variables (`&x`) BEFORE lowering
			// so indirect pointer writes in loops or earlier blocks always know every escaped place.
			if (m_declaration->body)
			{
				auto scan_expr = [&](const auto& self, const Expr* e) -> void
				{
					if (!e)
						return;
					if (e->kind == Expr::Kind::Unary && e->text == "&" && e->first)
					{
						const Expr* base = e->first.get();
						while (base && (base->kind == Expr::Kind::Member
						                || base->kind == Expr::Kind::Index))
							base = base->first.get();
						if (base)
							if (const ExpressionInfo* bi = m_model.Get(base); bi && bi->symbol)
								m_ast_address_taken_symbols.insert(bi->symbol);
					}
					self(self, e->first.get());
					self(self, e->second.get());
					self(self, e->third.get());
					for (const auto& arg: e->arguments)
						self(self, arg.get());
					for (const auto& item: e->initializers)
						self(self, item.value.get());
				};
				auto scan_stmt = [&](const auto& self, const Stmt* s) -> void
				{
					if (!s)
						return;
					scan_expr(scan_expr, s->condition.get());
					scan_expr(scan_expr, s->expression.get());
					self(self, s->initializer.get());
					self(self, s->iteration.get());
					self(self, s->then_branch.get());
					self(self, s->else_branch.get());
					for (const auto& child: s->statements)
						self(self, child.get());
					for (const auto& arm: s->arms)
						self(self, arm.get());
				};
				scan_stmt(scan_stmt, m_declaration->body.get());
			}
			RegisterParameters();
			RegisterLabels(m_declaration->body.get());
			for (const auto& contract: m_declaration->contracts)
			{
				const OriginId contract_origin = NewOrigin(
					contract->span,
					OriginKind::Contract,
					m_function_origin
				);
				const ValueId condition = LowerExpression(*contract, contract_origin);
				Emit(
					VerificationOperation::Assume,
					VerificationTypeId::Invalid(),
					contract_origin,
					&condition,
					1
				);
			}
			if (FunctionUsesOldOrEnsures())
				RegisterEntrySnapshots();
			if (m_declaration->decreases && m_declaration->body)
				m_fn_decreases_place =
					EmitDecreasesEntry(*m_declaration->decreases, m_function_origin);
			if (m_declaration->body)
				LowerStatement(*m_declaration->body, m_function_origin);
			if (HasCurrent())
			{
				if (!m_declaration->body)
					TerminateUnreachable(m_function_origin);
				else if (symbol->second.return_type.kind == Type::Kind::Void)
				{
					EmitEnsuresChecks(ValueId::Invalid(), m_function_origin);
					TerminateReturn(ValueId::Invalid(), m_function_origin);
				}
				else
					TerminateUnreachable(m_function_origin);
			}
			if (!m_declaration->ensures.empty())
			{
				m_function.has_explicit_ensures = true;
				EmitEnsuresContractBlock();
			}

			// Freeze any `Load(place)` value that is consumed after a subsequent
			// `Store(place)` or `WritePlace(place)` (e.g. `x * addc_u32(2, 0, 0, x)`
			// or `x + f(out x)`), so the prover never confuses the pre-write load
			// with the mutated place's post-write facts.
			{
				std::unordered_set<std::uint32_t> written_places;
				for (const VerificationInstruction& ins: m_function.instructions)
				{
					if (ins.operation == VerificationOperation::Store && ins.place)
						written_places.insert(ins.place.value);
					for (std::uint32_t ei = ins.first_effect;
					     ei < ins.first_effect + ins.effect_count && ei < m_function.effects.size();
					     ++ei)
						if (m_function.effects[ei].kind == VerificationEffectKind::WritePlace
						    && m_function.effects[ei].place)
							written_places.insert(m_function.effects[ei].place.value);
				}
				if (!written_places.empty())
				{
					struct LoadRec
					{
						BlockId       block;
						InstructionId inst;
						std::uint32_t pos;
						PlaceId       place;
						ValueId       val;
					};
					std::vector<LoadRec> loads_to_freeze;
					const std::size_t    num_blocks = m_function.blocks.size();
					std::vector<std::vector<std::pair<std::uint32_t, std::uint32_t>>> block_writes(
						num_blocks
					);
					for (std::size_t bi = 0; bi < num_blocks; ++bi)
					{
						if (m_function.ensures_block
						    && bi == m_function.ensures_block.value)
							continue;
						std::uint32_t pos = 0;
						for (InstructionId iid = m_function.blocks[bi].first_instruction;
						     iid && InRange(iid, m_function.instructions.size());
						     iid = m_function.instructions[iid.value].next, ++pos)
						{
							const VerificationInstruction& ins = m_function.instructions[iid.value];
							if (ins.operation == VerificationOperation::Store && ins.place)
								block_writes[bi].emplace_back(ins.place.value, pos);
							for (std::uint32_t ei = ins.first_effect;
							     ei < ins.first_effect + ins.effect_count
							     && ei < m_function.effects.size();
							     ++ei)
								if (m_function.effects[ei].kind
								        == VerificationEffectKind::WritePlace
								    && m_function.effects[ei].place)
									block_writes[bi].emplace_back(
										m_function.effects[ei].place.value,
										pos
									);
						}
					}
					std::vector<std::vector<std::uint32_t>> succs(num_blocks);
					std::vector<std::vector<std::uint32_t>> preds(num_blocks);
					for (std::size_t bi = 0; bi < num_blocks; ++bi)
					{
						if (m_function.ensures_block
						    && bi == m_function.ensures_block.value)
							continue;
						const VerificationBlock& blk = m_function.blocks[bi];
						for (std::uint32_t ei = 0; ei < blk.terminator.edge_count; ++ei)
						{
							if (blk.terminator.first_edge + ei >= m_function.edges.size())
								continue;
							const BlockId to =
								m_function.edges[blk.terminator.first_edge + ei].to;
							if (to && InRange(to, num_blocks))
							{
								succs[bi].push_back(to.value);
								preds[to.value].push_back(static_cast<std::uint32_t>(bi));
							}
						}
					}
					std::unordered_map<std::uint32_t, std::unordered_set<std::uint32_t>>
						place_write_blocks;
					for (std::size_t bi = 0; bi < num_blocks; ++bi)
						for (const auto& [wp, wpos]: block_writes[bi])
						{
							(void)wpos;
							place_write_blocks[wp].insert(static_cast<std::uint32_t>(bi));
						}

					std::vector<std::vector<std::pair<std::uint32_t, std::uint32_t>>> val_uses(
						m_function.values.size()
					);
					std::vector<std::vector<std::uint32_t>> val_derived(m_function.values.size());
					for (std::size_t bi = 0; bi < num_blocks; ++bi)
					{
						if (m_function.ensures_block
						    && bi == m_function.ensures_block.value)
							continue;
						std::uint32_t pos = 0;
						for (InstructionId iid = m_function.blocks[bi].first_instruction;
						     iid && InRange(iid, m_function.instructions.size());
						     iid = m_function.instructions[iid.value].next, ++pos)
						{
							const VerificationInstruction& ins = m_function.instructions[iid.value];
							for (std::uint32_t oi = 0; oi < ins.operand_count; ++oi)
							{
								const ValueId op = m_function.operands[ins.first_operand + oi];
								if (InRange(op, val_uses.size()))
								{
									val_uses[op.value].emplace_back(
										static_cast<std::uint32_t>(bi),
										pos
									);
									if (ins.result && InRange(ins.result, val_derived.size()))
										val_derived[op.value].push_back(ins.result.value);
								}
							}
							for (std::uint32_t pi = 0; pi < ins.phi_input_count; ++pi)
							{
								const VerificationPhiInput& phi_in =
									m_function.phi_inputs[ins.first_phi_input + pi];
								const ValueId pv = phi_in.value;
								if (InRange(pv, val_uses.size()))
								{
									const std::uint32_t use_b =
										phi_in.predecessor && InRange(phi_in.predecessor, num_blocks)
											? phi_in.predecessor.value
											: static_cast<std::uint32_t>(bi);
									const std::uint32_t use_p =
										phi_in.predecessor && InRange(phi_in.predecessor, num_blocks)
											? UINT32_MAX
											: pos;
									val_uses[pv.value].emplace_back(use_b, use_p);
									if (ins.result && InRange(ins.result, val_derived.size()))
										val_derived[pv.value].push_back(ins.result.value);
								}
							}
						}
						if (const ValueId tv = m_function.blocks[bi].terminator.value;
						    InRange(tv, val_uses.size()))
							val_uses[tv.value].emplace_back(
								static_cast<std::uint32_t>(bi),
								UINT32_MAX
							);
					}
					auto has_intervening_write = [&](std::uint32_t place_val,
					                                 std::uint32_t def_bi,
					                                 std::uint32_t def_pos,
					                                 std::uint32_t use_bi,
					                                 std::uint32_t use_pos) -> bool
					{
						const auto pwb_it = place_write_blocks.find(place_val);
						if (pwb_it == place_write_blocks.end() || pwb_it->second.empty())
							return false;
						if (def_bi == use_bi)
						{
							if (use_pos > def_pos)
							{
								for (const auto& [wp, wpos]: block_writes[def_bi])
									if (wp == place_val && wpos > def_pos && wpos < use_pos)
										return true;
								return false;
							}
							// Use precedes def in the same block (loop back-edge).
							for (const auto& [wp, wpos]: block_writes[def_bi])
								if (wp == place_val && (wpos > def_pos || wpos < use_pos))
									return true;
							// Check any block on a cycle from def_bi back to def_bi.
							std::vector<std::uint8_t>  fwd(num_blocks, 0);
							std::vector<std::uint32_t> fq;
							for (std::uint32_t s: succs[def_bi])
								if (!fwd[s])
								{
									fwd[s] = 1;
									fq.push_back(s);
								}
							for (std::size_t qi = 0; qi < fq.size(); ++qi)
								for (std::uint32_t s: succs[fq[qi]])
									if (!fwd[s])
									{
										fwd[s] = 1;
										fq.push_back(s);
									}
							if (!fwd[def_bi])
								return false;
							std::vector<std::uint8_t>  bwd(num_blocks, 0);
							std::vector<std::uint32_t> bq;
							for (std::uint32_t p: preds[def_bi])
								if (!bwd[p])
								{
									bwd[p] = 1;
									bq.push_back(p);
								}
							for (std::size_t qi = 0; qi < bq.size(); ++qi)
								for (std::uint32_t p: preds[bq[qi]])
									if (!bwd[p])
									{
										bwd[p] = 1;
										bq.push_back(p);
									}
							for (std::uint32_t wb: pwb_it->second)
								if (wb != def_bi && fwd[wb] && bwd[wb])
									return true;
							return false;
						}
						// Cross-block use: check tail of def_bi and head of use_bi.
						for (const auto& [wp, wpos]: block_writes[def_bi])
							if (wp == place_val && wpos > def_pos)
								return true;
						for (const auto& [wp, wpos]: block_writes[use_bi])
							if (wp == place_val && wpos < use_pos)
								return true;
						bool any_other_wb = false;
						for (std::uint32_t wb: pwb_it->second)
							if (wb != def_bi && wb != use_bi)
							{
								any_other_wb = true;
								break;
							}
						if (!any_other_wb)
							return false;
						// Check if any block writing `place_val` lies strictly between
						// `def_bi` and `use_bi` on a path not passing through `use_bi` early.
						std::vector<std::uint8_t>  fwd(num_blocks, 0);
						std::vector<std::uint32_t> fq;
						for (std::uint32_t s: succs[def_bi])
							if (s != use_bi && !fwd[s])
							{
								fwd[s] = 1;
								fq.push_back(s);
							}
						for (std::size_t qi = 0; qi < fq.size(); ++qi)
							for (std::uint32_t s: succs[fq[qi]])
								if (s != use_bi && !fwd[s])
								{
									fwd[s] = 1;
									fq.push_back(s);
								}
						std::vector<std::uint8_t>  bwd(num_blocks, 0);
						std::vector<std::uint32_t> bq;
						for (std::uint32_t p: preds[use_bi])
							if (p != def_bi && !bwd[p])
							{
								bwd[p] = 1;
								bq.push_back(p);
							}
						for (std::size_t qi = 0; qi < bq.size(); ++qi)
							for (std::uint32_t p: preds[bq[qi]])
								if (p != def_bi && !bwd[p])
								{
									bwd[p] = 1;
									bq.push_back(p);
								}
						for (std::uint32_t wb: pwb_it->second)
							if (wb != def_bi && wb != use_bi && fwd[wb] && bwd[wb])
								return true;
						return false;
					};
					for (std::size_t bi = 0; bi < num_blocks; ++bi)
					{
						if (m_function.ensures_block
						    && bi == m_function.ensures_block.value)
							continue;
						std::uint32_t pos = 0;
						for (InstructionId iid = m_function.blocks[bi].first_instruction;
						     iid && InRange(iid, m_function.instructions.size());
						     iid = m_function.instructions[iid.value].next, ++pos)
						{
							const VerificationInstruction& ins = m_function.instructions[iid.value];
							if (ins.operation != VerificationOperation::Load || !ins.place
							    || !ins.result || written_places.count(ins.place.value) == 0)
								continue;
							if (InRange(ins.place, m_function.places.size()))
							{
								const SymbolId psym = m_function.places[ins.place.value].symbol;
								if (InRange(psym, m_function.symbols.size())
								    && m_function.symbols[psym.value].kind
								           == VerificationSymbolKind::EntrySnapshot)
									continue;
							}
							// Check transitive SSA uses of `ins.result` so derived expressions
							// like `(x + 1)` or `s.len` evaluated before an intervening write
							// trigger load freezing without needlessly freezing unmodified paths.
							bool                              needs_freeze = false;
							std::vector<std::uint32_t>        q{ins.result.value};
							std::unordered_set<std::uint32_t> visited{ins.result.value};
							for (std::size_t qi = 0; qi < q.size() && !needs_freeze; ++qi)
							{
								const std::uint32_t cur_v = q[qi];
								for (const auto& [ubi, upos]: val_uses[cur_v])
								{
									if (has_intervening_write(
											ins.place.value,
											static_cast<std::uint32_t>(bi),
											pos,
											ubi,
											upos
										))
									{
										needs_freeze = true;
										break;
									}
								}
								if (!needs_freeze)
									for (std::uint32_t dv: val_derived[cur_v])
										if (visited.insert(dv).second)
											q.push_back(dv);
							}
							if (needs_freeze)
								loads_to_freeze.push_back(
									LoadRec{
										BlockId::FromIndex(static_cast<std::uint32_t>(bi)),
										iid,
										pos,
										ins.place,
										ins.result,
									}
								);
						}
					}
					std::uint32_t snap_seq = 0;
					for (const LoadRec& lr: loads_to_freeze)
					{
						const VerificationTypeId ltype =
							m_function.instructions[lr.inst.value].type;
						const OriginId lorig =
							m_function.instructions[lr.inst.value].origin;
						const std::string snap_name =
							"$load_snap." + std::to_string(snap_seq++);
						const SymbolId snap_sym =
							SymbolId::FromIndex(static_cast<std::uint32_t>(
								m_function.symbols.size()
							));
						const PlaceId snap_place =
							PlaceId::FromIndex(static_cast<std::uint32_t>(
								m_function.places.size()
							));
						VerificationPlace vp;
						vp.symbol = snap_sym;
						vp.type   = ltype;
						vp.origin = lorig;
						if (InRange(lr.place, m_function.places.size()))
							vp.kind = m_function.places[lr.place.value].kind;
						m_function.places.push_back(vp);
						VerificationSymbol vs;
						vs.kind   = VerificationSymbolKind::Local;
						vs.name   = String(snap_name);
						vs.type   = ltype;
						vs.place  = snap_place;
						vs.origin = lorig;
						m_function.symbols.push_back(vs);

						const std::uint32_t st_op_first =
							static_cast<std::uint32_t>(m_function.operands.size());
						m_function.operands.push_back(lr.val);
						const std::uint32_t st_eff_first =
							static_cast<std::uint32_t>(m_function.effects.size());
						m_function.effects.push_back(
							VerificationEffect{
								VerificationEffectKind::WritePlace,
								snap_place,
								RegionId::Invalid(),
							}
						);
						const InstructionId st_id = InstructionId::FromIndex(
							static_cast<std::uint32_t>(m_function.instructions.size())
						);
						const bool l_wrap   = m_function.instructions[lr.inst.value].in_wrapping;
						const bool l_unsafe = m_function.instructions[lr.inst.value].in_unsafe;
						VerificationInstruction st_ins;
						st_ins.operation     = VerificationOperation::Store;
						st_ins.block         = lr.block;
						st_ins.place         = snap_place;
						st_ins.origin        = lorig;
						st_ins.in_wrapping   = l_wrap;
						st_ins.in_unsafe     = l_unsafe;
						st_ins.first_operand = st_op_first;
						st_ins.operand_count = 1;
						st_ins.first_effect  = st_eff_first;
						st_ins.effect_count  = 1;

						const InstructionId ld_id = InstructionId::FromIndex(
							static_cast<std::uint32_t>(m_function.instructions.size() + 1)
						);
						const ValueId v_snap = ValueId::FromIndex(
							static_cast<std::uint32_t>(m_function.values.size())
						);
						m_function.values.push_back(
							VerificationValue{ltype, ld_id, lorig}
						);
						VerificationInstruction ld_ins;
						ld_ins.operation   = VerificationOperation::Load;
						ld_ins.block       = lr.block;
						ld_ins.type        = ltype;
						ld_ins.result      = v_snap;
						ld_ins.place       = snap_place;
						ld_ins.origin      = lorig;
						ld_ins.in_wrapping = l_wrap;
						ld_ins.in_unsafe   = l_unsafe;

						const InstructionId old_next =
							m_function.instructions[lr.inst.value].next;
						st_ins.next                                 = ld_id;
						ld_ins.next                                 = old_next;
						m_function.instructions[lr.inst.value].next = st_id;
						m_function.instructions.push_back(st_ins);
						m_function.instructions.push_back(ld_ins);
						if (!old_next)
							m_function.blocks[lr.block.value].last_instruction = ld_id;

						for (std::size_t ii = 0; ii < m_function.instructions.size(); ++ii)
						{
							if (ii == st_id.value)
								continue;
							const VerificationInstruction& ins = m_function.instructions[ii];
							for (std::uint32_t oi = 0; oi < ins.operand_count; ++oi)
							{
								ValueId& op = m_function.operands[ins.first_operand + oi];
								if (op != lr.val)
									continue;
								if (ins.operation == VerificationOperation::Call && ins.callee
								    && InRange(ins.callee, m_owner.m_result.module.functions.size()))
								{
									const VerificationFunction& cf =
										m_owner.m_result.module.functions[ins.callee.value];
									std::uint32_t pi     = 0;
									bool          is_out = false;
									for (const VerificationSymbol& ps: cf.symbols)
									{
										if (ps.kind != VerificationSymbolKind::Parameter)
											continue;
										if (pi == oi)
										{
											is_out = ps.out;
											break;
										}
										++pi;
									}
									if (is_out)
										continue;
								}
								op = v_snap;
							}
						}
						for (VerificationBlock& blk: m_function.blocks)
							if (blk.terminator.value == lr.val)
								blk.terminator.value = v_snap;
					}
				}
			}
		}

		SourceSpan OriginSpan(
			const VerificationModule& module,
			OriginId                 origin
		)
		{
			return InRange(origin, module.origins.size()) ? module.origins[origin.value].span
			                                                : SourceSpan{};
		}

		void AddIssue(
			std::vector<VerificationIRIssue>& issues,
			const VerificationModule&         module,
			OriginId                         origin,
			std::string                      message
		)
		{
			issues.push_back(VerificationIRIssue{OriginSpan(module, origin), std::move(message)});
		}

		bool TypeIsBool(const VerificationModule& module, VerificationTypeId type)
		{
			return InRange(type, module.types.size())
			    && module.types[type.value].kind == VerificationTypeKind::Bool;
		}
	}  // namespace

	std::string_view VerificationModule::String(VerificationStringId id) const
	{
		if (!InRange(id, strings.size()))
			return {};
		const VerificationString& record = strings[id.value];
		if (record.offset > string_bytes.size()
		    || record.length > string_bytes.size() - record.offset)
			return {};
		return std::string_view(string_bytes.data() + record.offset, record.length);
	}

	VerificationBuildResult BuildVerificationIR(const Module& module, const SemanticModel& model)
	{
		return ModuleBuilder().Build(module, model);
	}

	std::vector<VerificationIRIssue> VerifyVerificationIR(const VerificationModule& module)
	{
		std::vector<VerificationIRIssue> issues;
		if (!InRange(module.origin, module.origins.size()))
			issues.push_back(VerificationIRIssue{{}, "module has no valid source provenance"});
		if (!InRange(module.name, module.strings.size()))
			issues.push_back(VerificationIRIssue{{}, "module has an invalid name string ID"});

		for (std::size_t index = 0; index < module.strings.size(); ++index)
		{
			const VerificationString& string = module.strings[index];
			if (string.offset > module.string_bytes.size()
			    || string.length > module.string_bytes.size() - string.offset)
				issues.push_back(VerificationIRIssue{{}, "string table record is out of bounds"});
		}
		for (std::size_t index = 0; index < module.origins.size(); ++index)
		{
			const VerificationOrigin& origin = module.origins[index];
			if (origin.parent
			    && (!InRange(origin.parent, module.origins.size()) || origin.parent.value >= index))
				issues.push_back(
					VerificationIRIssue{origin.span, "source provenance has an invalid parent"}
				);
		}
		for (const VerificationType& type: module.types)
		{
			if (type.element && !InRange(type.element, module.types.size()))
				issues.push_back(VerificationIRIssue{{}, "type has an invalid element type ID"});
			if (type.name && !InRange(type.name, module.strings.size()))
				issues.push_back(VerificationIRIssue{{}, "type has an invalid name string ID"});
		}
		for (const VerificationEnum& enumeration: module.enums)
		{
			if (!InRange(enumeration.name, module.strings.size()))
				issues.push_back(VerificationIRIssue{{}, "enum has an invalid name string ID"});
			if (!InRange(enumeration.type, module.types.size()))
				AddIssue(issues, module, enumeration.origin, "enum has an invalid type ID");
			if (enumeration.first_case > module.enum_case_values.size()
			    || enumeration.case_count
			           > module.enum_case_values.size() - enumeration.first_case)
				AddIssue(issues, module, enumeration.origin, "enum case range is out of bounds");
		}
		for (std::size_t function_index = 0; function_index < module.functions.size(); ++function_index)
		{
			const VerificationFunction& function = module.functions[function_index];
			auto issue = [&](OriginId origin, std::string message)
			{
				AddIssue(issues, module, origin, std::move(message));
			};
			if (!function.id || function.id.value != function_index)
				issue(function.origin, "function IDs are not dense and ordered");
			if (!InRange(function.name, module.strings.size()))
				issue(function.origin, "function has an invalid name string ID");
			if (!InRange(function.return_type, module.types.size()))
				issue(function.origin, "function has an invalid return type ID");
			if (!InRange(function.origin, module.origins.size()))
				issue(function.origin, "function has no valid source provenance");
			if (!InRange(function.entry, function.blocks.size()))
			{
				issue(function.origin, "defined function has no valid entry block");
				continue;
			}
			if (function.ensures_block && !InRange(function.ensures_block, function.blocks.size()))
				issue(function.origin, "function has an invalid ensures contract block");

			for (std::size_t symbol_index = 0; symbol_index < function.symbols.size(); ++symbol_index)
			{
				const VerificationSymbol& symbol = function.symbols[symbol_index];
				if (!InRange(symbol.name, module.strings.size()))
					issue(symbol.origin, "symbol has an invalid name string ID");
				if (!InRange(symbol.type, module.types.size()))
					issue(symbol.origin, "symbol has an invalid type ID");
				if (!InRange(symbol.place, function.places.size()))
					issue(symbol.origin, "symbol has an invalid place ID");
				else if (function.places[symbol.place.value].symbol.value != symbol_index)
					issue(symbol.origin, "symbol and place identities disagree");
				if (!InRange(symbol.origin, module.origins.size()))
					issue(symbol.origin, "symbol has no valid source provenance");
			}
			for (const VerificationPlace& place: function.places)
			{
				if (!InRange(place.symbol, function.symbols.size()))
					issue(place.origin, "place has an invalid symbol ID");
				if (!InRange(place.type, module.types.size()))
					issue(place.origin, "place has an invalid type ID");
				if (place.region && !InRange(place.region, function.regions.size()))
					issue(place.origin, "place has an invalid region ID");
			}
			for (const VerificationRegion& region: function.regions)
			{
				if (region.kind != VerificationRegionKind::Unknown
				    && !InRange(region.root, function.symbols.size()))
					issue(region.origin, "region has an invalid root symbol ID");
				if (region.parent && !InRange(region.parent, function.regions.size()))
					issue(region.origin, "region has an invalid parent region ID");
			}

			struct OwnedEdge
			{
				std::uint32_t index = 0;
				BlockId       owner;
			};
			std::vector<std::size_t> predecessor_counts(function.blocks.size(), 0);
			std::vector<std::size_t> successor_counts(function.blocks.size(), 0);
			std::vector<OwnedEdge>   owned_edges;
			std::vector<bool>        edge_seen(function.edges.size(), false);
			std::vector<bool>        instruction_seen(function.instructions.size(), false);
			std::vector<std::uint32_t> instruction_position(
				function.instructions.size(),
				0
			);
			owned_edges.reserve(function.edges.size());
			for (std::size_t block_index = 0; block_index < function.blocks.size(); ++block_index)
			{
				const VerificationBlock& block = function.blocks[block_index];
				if (!InRange(block.name, module.strings.size()))
					issue(block.origin, "block has an invalid name string ID");
				if (!InRange(block.origin, module.origins.size()))
					issue(block.origin, "block has no valid source provenance");
				InstructionId current = block.first_instruction;
				InstructionId previous;
				std::uint32_t position = 0;
				while (current)
				{
					if (!InRange(current, function.instructions.size()))
					{
						issue(block.origin, "block instruction chain contains an invalid ID");
						break;
					}
					if (instruction_seen[current.value])
					{
						issue(block.origin, "instruction occurs more than once in block chains");
						break;
					}
					instruction_seen[current.value] = true;
					instruction_position[current.value] = position++;
					const VerificationInstruction& instruction = function.instructions[current.value];
					if (instruction.block.value != block_index)
						issue(instruction.origin, "instruction refers to the wrong containing block");
					previous = current;
					current  = instruction.next;
				}
				if (block.last_instruction != previous)
					issue(block.origin, "block last-instruction link is inconsistent");

				const VerificationTerminator& terminator = block.terminator;
				if (terminator.kind == VerificationTerminatorKind::Invalid)
					issue(block.origin, "block has no terminator");
				if (!InRange(terminator.origin, module.origins.size()))
					issue(block.origin, "terminator has no valid source provenance");
				if (terminator.first_edge > function.edges.size()
				    || terminator.edge_count > function.edges.size() - terminator.first_edge)
				{
					issue(terminator.origin, "terminator edge range is out of bounds");
					continue;
				}
				const auto expected_edges = [&]() -> std::uint32_t
				{
					switch (terminator.kind)
					{
						case VerificationTerminatorKind::Jump: return 1;
						case VerificationTerminatorKind::Branch: return 2;
						case VerificationTerminatorKind::Return:
						case VerificationTerminatorKind::Unreachable: return 0;
						case VerificationTerminatorKind::Invalid:
						case VerificationTerminatorKind::Switch: return terminator.edge_count;
					}
					return terminator.edge_count;
				}();
				if (terminator.edge_count != expected_edges)
					issue(terminator.origin, "terminator has the wrong number of CFG edges");
				if (terminator.kind == VerificationTerminatorKind::Branch
				    && (!InRange(terminator.value, function.values.size())
				        || !TypeIsBool(module, function.values[terminator.value.value].type)))
					issue(terminator.origin, "branch condition is not a valid bool SSA value");
				if ((terminator.kind == VerificationTerminatorKind::Return
				     || terminator.kind == VerificationTerminatorKind::Switch)
				    && terminator.value && !InRange(terminator.value, function.values.size()))
					issue(terminator.origin, "terminator uses an invalid SSA value");
				std::uint32_t true_edges = 0;
				std::uint32_t false_edges = 0;
				std::uint32_t default_edges = 0;
				for (std::uint32_t edge_index = terminator.first_edge;
				     edge_index < terminator.first_edge + terminator.edge_count;
				     ++edge_index)
				{
					const VerificationEdge& edge = function.edges[edge_index];
					if (!InRange(edge.origin, module.origins.size()))
						issue(block.origin, "CFG edge has no valid source provenance");
					const bool first_owner = !edge_seen[edge_index];
					if (!first_owner)
						issue(edge.origin, "CFG edge occurs in more than one terminator range");
					else
						edge_seen[edge_index] = true;
					if (edge.from.value != block_index)
						issue(edge.origin, "CFG edge has the wrong source block");
					if (!InRange(edge.to, function.blocks.size()))
					{
						issue(edge.origin, "CFG edge has an invalid destination block");
						continue;
					}
					if (first_owner)
					{
						owned_edges.push_back(
							OwnedEdge{edge_index, BlockId::FromIndex(block_index)}
						);
						++successor_counts[block_index];
						++predecessor_counts[edge.to.value];
					}
					if ((edge.kind == VerificationEdgeKind::True
					     || edge.kind == VerificationEdgeKind::False)
					    && edge.condition != terminator.value)
						issue(edge.origin, "conditional CFG edge does not use its branch condition");
					if ((edge.kind == VerificationEdgeKind::Case
					     || edge.kind == VerificationEdgeKind::Default)
					    && edge.condition != terminator.value)
						issue(edge.origin, "switch CFG edge does not use its subject value");
					true_edges += edge.kind == VerificationEdgeKind::True;
					false_edges += edge.kind == VerificationEdgeKind::False;
					default_edges += edge.kind == VerificationEdgeKind::Default;
					if (edge.kind == VerificationEdgeKind::Case)
					{
						const bool empty_range =
							edge.case_lower_negative != edge.case_upper_negative
								? (!edge.case_lower_negative && edge.case_upper_negative)
								: (edge.case_lower_negative
								       ? edge.case_lower < edge.case_upper
								       : edge.case_lower > edge.case_upper);
						if (empty_range)
							issue(edge.origin, "switch case edge has an empty range");
					}
				}
				if (terminator.kind == VerificationTerminatorKind::Branch
				    && (true_edges != 1 || false_edges != 1))
					issue(terminator.origin, "branch must have one true and one false edge");
				if (terminator.kind == VerificationTerminatorKind::Switch && default_edges > 1)
					issue(terminator.origin, "switch has more than one default edge");
			}
			for (std::size_t index = 0; index < edge_seen.size(); ++index)
				if (!edge_seen[index])
					issue(function.edges[index].origin, "CFG edge is not owned by any terminator");
			for (std::size_t index = 0; index < instruction_seen.size(); ++index)
				if (!instruction_seen[index])
					issue(function.instructions[index].origin, "instruction is not owned by any block");

			const std::size_t block_count = function.blocks.size();
			std::vector<std::size_t> predecessor_offsets(block_count + 1, 0);
			std::vector<std::size_t> successor_offsets(block_count + 1, 0);
			for (std::size_t block = 0; block < block_count; ++block)
			{
				predecessor_offsets[block + 1] =
					predecessor_offsets[block] + predecessor_counts[block];
				successor_offsets[block + 1] =
					successor_offsets[block] + successor_counts[block];
			}
			std::vector<BlockId> predecessor_nodes(owned_edges.size());
			std::vector<BlockId> successor_nodes(owned_edges.size());
			std::vector<std::size_t> predecessor_cursor = predecessor_offsets;
			std::vector<std::size_t> successor_cursor = successor_offsets;
			for (const OwnedEdge& owned: owned_edges)
			{
				const VerificationEdge& edge = function.edges[owned.index];
				predecessor_nodes[predecessor_cursor[edge.to.value]++] = owned.owner;
				successor_nodes[successor_cursor[owned.owner.value]++] = edge.to;
			}

			// Compute reverse postorder without recursion.  The old verifier kept a
			// block_count-by-block_count dominance matrix; this flat graph plus an
			// immediate-dominator tree is linear in CFG storage.
			struct DfsFrame
			{
				BlockId     block;
				std::size_t next_successor = 0;
			};
			std::vector<bool> reachable(block_count, false);
			std::vector<DfsFrame> dfs;
			std::vector<BlockId> reverse_postorder;
			dfs.reserve(block_count);
			reverse_postorder.reserve(block_count);
			reachable[function.entry.value] = true;
			dfs.push_back(DfsFrame{function.entry, successor_offsets[function.entry.value]});
			while (!dfs.empty())
			{
				DfsFrame& frame = dfs.back();
				const std::size_t end = successor_offsets[frame.block.value + 1];
				if (frame.next_successor < end)
				{
					const BlockId successor = successor_nodes[frame.next_successor++];
					if (!reachable[successor.value])
					{
						reachable[successor.value] = true;
						dfs.push_back(
							DfsFrame{successor, successor_offsets[successor.value]}
						);
					}
					continue;
				}
				reverse_postorder.push_back(frame.block);
				dfs.pop_back();
			}
			std::reverse(reverse_postorder.begin(), reverse_postorder.end());
			const std::size_t NoOrder = std::numeric_limits<std::size_t>::max();
			std::vector<std::size_t> rpo_index(block_count, NoOrder);
			for (std::size_t index = 0; index < reverse_postorder.size(); ++index)
				rpo_index[reverse_postorder[index].value] = index;

			std::vector<BlockId> immediate_dominator(block_count, BlockId::Invalid());
			immediate_dominator[function.entry.value] = function.entry;
			auto intersect_dominators = [&](BlockId first, BlockId second)
			{
				while (first != second)
				{
					while (rpo_index[first.value] > rpo_index[second.value])
						first = immediate_dominator[first.value];
					while (rpo_index[second.value] > rpo_index[first.value])
						second = immediate_dominator[second.value];
				}
				return first;
			};
			bool dominators_changed = true;
			while (dominators_changed)
			{
				dominators_changed = false;
				for (std::size_t order = 1; order < reverse_postorder.size(); ++order)
				{
					const BlockId block = reverse_postorder[order];
					BlockId next = BlockId::Invalid();
					for (std::size_t index = predecessor_offsets[block.value];
					     index < predecessor_offsets[block.value + 1];
					     ++index)
					{
						const BlockId predecessor = predecessor_nodes[index];
						if (!reachable[predecessor.value]
						    || !immediate_dominator[predecessor.value])
							continue;
						next = next ? intersect_dominators(predecessor, next) : predecessor;
					}
					if (next && immediate_dominator[block.value] != next)
					{
						immediate_dominator[block.value] = next;
						dominators_changed = true;
					}
				}
			}

			std::vector<std::size_t> child_counts(block_count, 0);
			for (BlockId block: reverse_postorder)
				if (block != function.entry && immediate_dominator[block.value])
					++child_counts[immediate_dominator[block.value].value];
			std::vector<std::size_t> child_offsets(block_count + 1, 0);
			for (std::size_t block = 0; block < block_count; ++block)
				child_offsets[block + 1] = child_offsets[block] + child_counts[block];
			std::vector<BlockId> children(reverse_postorder.empty() ? 0 : reverse_postorder.size() - 1);
			std::vector<std::size_t> child_cursor = child_offsets;
			for (BlockId block: reverse_postorder)
				if (block != function.entry && immediate_dominator[block.value])
					children[child_cursor[immediate_dominator[block.value].value]++] = block;

			std::vector<std::size_t> dominator_preorder(block_count, NoOrder);
			std::vector<std::size_t> dominator_postorder(block_count, NoOrder);
			std::vector<DfsFrame> dominator_dfs;
			std::size_t dominator_clock = 0;
			dominator_preorder[function.entry.value] = dominator_clock++;
			dominator_dfs.push_back(
				DfsFrame{function.entry, child_offsets[function.entry.value]}
			);
			while (!dominator_dfs.empty())
			{
				DfsFrame& frame = dominator_dfs.back();
				const std::size_t end = child_offsets[frame.block.value + 1];
				if (frame.next_successor < end)
				{
					const BlockId child = children[frame.next_successor++];
					dominator_preorder[child.value] = dominator_clock++;
					dominator_dfs.push_back(DfsFrame{child, child_offsets[child.value]});
					continue;
				}
				dominator_postorder[frame.block.value] = dominator_clock++;
				dominator_dfs.pop_back();
			}

			auto value_dominates = [&](ValueId value, BlockId use_block, InstructionId use_instruction)
			{
				if (!InRange(value, function.values.size())
				    || !InRange(use_block, function.blocks.size()))
					return false;
				const VerificationValue& definition = function.values[value.value];
				if (!InRange(definition.definition, function.instructions.size()))
					return false;
				if (!instruction_seen[definition.definition.value])
					return false;
				const BlockId definition_block = function.instructions[definition.definition.value].block;
				if (!InRange(definition_block, function.blocks.size()))
					return false;
				if (!reachable[use_block.value])
					return true;
				if (definition_block == use_block)
					return !use_instruction
					    || instruction_position[definition.definition.value]
					         < instruction_position[use_instruction.value];
				return reachable[definition_block.value]
				    && dominator_preorder[definition_block.value] <= dominator_preorder[use_block.value]
				    && dominator_postorder[use_block.value]
				           <= dominator_postorder[definition_block.value];
			};

			for (std::size_t block = 0; block < block_count; ++block)
			{
				const VerificationTerminator& terminator = function.blocks[block].terminator;
				if (terminator.value
				    && !value_dominates(
					   terminator.value,
					   BlockId::FromIndex(static_cast<std::uint32_t>(block)),
					   InstructionId::Invalid()
				   ))
					issue(terminator.origin, "terminator SSA value does not dominate its use");
			}

			std::vector<std::uint32_t> cfg_predecessor_seen(block_count, 0);
			std::vector<std::uint32_t> phi_predecessor_seen(block_count, 0);
			std::uint32_t phi_generation = 0;

			for (std::size_t instruction_index = 0;
			     instruction_index < function.instructions.size();
			     ++instruction_index)
			{
				const InstructionId instruction_id = InstructionId::FromIndex(instruction_index);
				const VerificationInstruction& instruction = function.instructions[instruction_index];
				if (!InRange(instruction.origin, module.origins.size()))
					issue(instruction.origin, "instruction has no valid source provenance");
				if (!InRange(instruction.block, function.blocks.size()))
					issue(instruction.origin, "instruction has an invalid block ID");
				if (ProducesValue(instruction.operation))
				{
					if (!InRange(instruction.result, function.values.size()))
						issue(instruction.origin, "value-producing instruction has no valid result");
					else if (function.values[instruction.result.value].definition != instruction_id)
						issue(instruction.origin, "SSA value points at a different definition");
					else if (function.values[instruction.result.value].type != instruction.type)
						issue(instruction.origin, "SSA value and instruction types disagree");
					if (!InRange(instruction.type, module.types.size()))
						issue(instruction.origin, "value-producing instruction has an invalid type");
				}
				else if (instruction.result)
					issue(instruction.origin, "non-value instruction unexpectedly defines an SSA value");
				if (instruction.first_operand > function.operands.size()
				    || instruction.operand_count
				           > function.operands.size() - instruction.first_operand)
					issue(instruction.origin, "instruction operand range is out of bounds");
				else
					for (std::uint32_t operand_index = instruction.first_operand;
					     operand_index < instruction.first_operand + instruction.operand_count;
					     ++operand_index)
					{
						const ValueId operand = function.operands[operand_index];
						if (!value_dominates(operand, instruction.block, instruction_id))
							issue(instruction.origin, "SSA operand does not dominate its use");
					}
				if (instruction.operation == VerificationOperation::Phi)
				{
					if (instruction.first_phi_input > function.phi_inputs.size()
					    || instruction.phi_input_count
					           > function.phi_inputs.size() - instruction.first_phi_input)
					{
						issue(instruction.origin, "phi input range is out of bounds");
					}
					else if (InRange(instruction.block, function.blocks.size()))
					{
						if (++phi_generation == 0)
						{
							std::fill(cfg_predecessor_seen.begin(), cfg_predecessor_seen.end(), 0);
							std::fill(phi_predecessor_seen.begin(), phi_predecessor_seen.end(), 0);
							phi_generation = 1;
						}
						const std::size_t predecessor_begin =
							predecessor_offsets[instruction.block.value];
						const std::size_t predecessor_end =
							predecessor_offsets[instruction.block.value + 1];
						for (std::size_t index = predecessor_begin; index < predecessor_end; ++index)
							cfg_predecessor_seen[predecessor_nodes[index].value] = phi_generation;
						for (std::uint32_t input_index = instruction.first_phi_input;
						     input_index
						     < instruction.first_phi_input + instruction.phi_input_count;
						     ++input_index)
						{
							const VerificationPhiInput& input = function.phi_inputs[input_index];
							if (!InRange(input.predecessor, function.blocks.size()))
							{
								issue(instruction.origin, "phi has an invalid predecessor block");
								continue;
							}
							if (cfg_predecessor_seen[input.predecessor.value] != phi_generation)
								issue(instruction.origin, "phi input block is not a CFG predecessor");
							if (phi_predecessor_seen[input.predecessor.value] == phi_generation)
								issue(instruction.origin, "phi contains a duplicate predecessor");
							phi_predecessor_seen[input.predecessor.value] = phi_generation;
							if (!value_dominates(
									input.value,
									input.predecessor,
									InstructionId::Invalid()
								))
								issue(instruction.origin, "phi input value does not dominate its edge");
						}
						if (instruction.phi_input_count != predecessor_end - predecessor_begin)
							issue(instruction.origin, "phi does not have exactly one input per predecessor");
					}
				}
				else if (instruction.phi_input_count != 0)
					issue(instruction.origin, "non-phi instruction unexpectedly has phi inputs");
				if (instruction.first_effect > function.effects.size()
				    || instruction.effect_count > function.effects.size() - instruction.first_effect)
					issue(instruction.origin, "instruction effect range is out of bounds");
				else
					for (std::uint32_t effect_index = instruction.first_effect;
					     effect_index < instruction.first_effect + instruction.effect_count;
					     ++effect_index)
					{
						const VerificationEffect& effect = function.effects[effect_index];
						if (effect.kind == VerificationEffectKind::WritePlace
						    && !InRange(effect.place, function.places.size()))
							issue(instruction.origin, "write-place effect has an invalid place ID");
						if ((effect.kind == VerificationEffectKind::ReadRegion
						     || effect.kind == VerificationEffectKind::WriteRegion)
						    && !InRange(effect.region, function.regions.size()))
							issue(instruction.origin, "region effect has an invalid region ID");
					}
				if (instruction.place && !InRange(instruction.place, function.places.size()))
					issue(instruction.origin, "instruction has an invalid place ID");
				if (instruction.region && !InRange(instruction.region, function.regions.size()))
					issue(instruction.origin, "instruction has an invalid region ID");
				if (instruction.operation == VerificationOperation::Call)
				{
					if (instruction.in_wrapping)
						issue(instruction.origin, "call instruction occurs inside a wrapping region");
					if (!instruction.callee && !instruction.member)
						issue(instruction.origin, "call has neither a callee function nor a hosted name");
					if (instruction.callee && !InRange(instruction.callee, module.functions.size()))
						issue(instruction.origin, "call has an invalid callee function ID");
				}
				if (instruction.operation == VerificationOperation::SubSlice
				    && instruction.operand_count != 3)
					issue(instruction.origin, "subslice instruction must have three operands");
				if ((instruction.operation == VerificationOperation::Assert
				     || instruction.operation == VerificationOperation::EnsuresCheck
				     || instruction.operation == VerificationOperation::EnsuresClause)
				    && instruction.operand_count != 1)
					issue(
						instruction.origin,
						"assert/ensures instruction must have one condition operand"
					);
				if (instruction.operation == VerificationOperation::TerminationCheck
				    && instruction.operand_count != 1 && instruction.operand_count != 2)
					issue(
						instruction.origin,
						"termination check must have one or two operands"
					);
				if (instruction.sub_block
				    && !InRange(instruction.sub_block, function.blocks.size()))
					issue(instruction.origin, "instruction has an invalid sub-block ID");
				if (instruction.operation == VerificationOperation::SpecCall)
				{
					if (!instruction.callee
					    || !InRange(instruction.callee, module.functions.size())
					    || !module.functions[instruction.callee.value].is_spec)
						issue(instruction.origin, "spec call must target a declared spec function");
				}
				if (instruction.operation == VerificationOperation::LemmaCall)
				{
					if (!instruction.callee
					    || !InRange(instruction.callee, module.functions.size())
					    || !module.functions[instruction.callee.value].is_lemma)
						issue(instruction.origin, "lemma call must target a declared lemma");
					if (instruction.result)
						issue(instruction.origin, "lemma call unexpectedly produces an SSA value");
				}
				if (instruction.operation == VerificationOperation::Forall)
				{
					if (instruction.operand_count != 2)
						issue(instruction.origin, "forall specification must have two bound operands");
					if (!instruction.place || !InRange(instruction.place, function.places.size()))
						issue(instruction.origin, "forall specification has no valid quantifier place");
					if (!instruction.sub_block
					    || !InRange(instruction.sub_block, function.blocks.size()))
						issue(instruction.origin, "forall specification has no valid body block");
					const VerificationType* result_type =
						InRange(instruction.type, module.types.size())
							? &module.types[instruction.type.value]
							: nullptr;
					if (!result_type || result_type->kind != VerificationTypeKind::Bool)
						issue(instruction.origin, "forall specification must have bool type");
				}
				if (IsCheckedOperation(instruction.operation) && instruction.in_wrapping)
					issue(instruction.origin, "checked arithmetic operation is marked as wrapping");
				if (IsWrappingOperation(instruction.operation) && !instruction.in_wrapping)
					issue(instruction.origin, "wrapping arithmetic operation lacks a wrapping region");
				const bool augmented_operation =
					instruction.operation == VerificationOperation::FloatingAdd
					|| instruction.operation == VerificationOperation::FloatingSubtract
					|| instruction.operation == VerificationOperation::FloatingMultiply
					|| instruction.operation == VerificationOperation::FloatingDivide
					|| instruction.operation == VerificationOperation::CheckedAdd
					|| instruction.operation == VerificationOperation::WrappingAdd
					|| instruction.operation == VerificationOperation::CheckedSubtract
					|| instruction.operation == VerificationOperation::WrappingSubtract
					|| instruction.operation == VerificationOperation::CheckedMultiply
					|| instruction.operation == VerificationOperation::WrappingMultiply
					|| instruction.operation == VerificationOperation::Divide
					|| instruction.operation == VerificationOperation::Remainder
					|| instruction.operation == VerificationOperation::BitAnd
					|| instruction.operation == VerificationOperation::BitOr
					|| instruction.operation == VerificationOperation::BitXor
					|| instruction.operation == VerificationOperation::CheckedShiftLeft
					|| instruction.operation == VerificationOperation::WrappingShiftLeft
					|| instruction.operation == VerificationOperation::ShiftRight;
				if (instruction.is_augmented_assignment && !augmented_operation)
					issue(instruction.origin, "augmented-assignment marker is on an invalid operation");
				if (instruction.operation == VerificationOperation::LoopInvariant)
				{
					if (instruction.invariant_role == VerificationInvariantRole::None)
						issue(instruction.origin, "loop invariant has no edge role");
					if (instruction.operand_count != 1)
						issue(instruction.origin, "loop invariant must have one condition operand");
				}
				else if (instruction.operation == VerificationOperation::StructInvariant
				         || instruction.operation == VerificationOperation::RefinementCheck)
				{
					if (instruction.invariant_role == VerificationInvariantRole::None)
						issue(instruction.origin, "invariant/refinement check has no role");
					if (instruction.operand_count != 1)
						issue(
							instruction.origin,
							"invariant/refinement check must have one condition operand"
						);
				}
				else if (instruction.invariant_role != VerificationInvariantRole::None)
					issue(instruction.origin, "non-invariant instruction has a loop-invariant role");
			}
			for (std::size_t value_index = 0; value_index < function.values.size(); ++value_index)
			{
				const VerificationValue& value = function.values[value_index];
				if (!InRange(value.definition, function.instructions.size()))
					issue(value.origin, "SSA value has an invalid defining instruction");
				if (!InRange(value.type, module.types.size()))
					issue(value.origin, "SSA value has an invalid type");
				if (!InRange(value.origin, module.origins.size()))
					issue(value.origin, "SSA value has no valid source provenance");
			}
		}
		return issues;
	}

	std::string DumpVerificationIR(const VerificationModule& module)
	{
		std::ostringstream output;
		output << "verification_module " << module.String(module.name) << "\n";
		for (const VerificationFunction& function: module.functions)
		{
			output << "function @" << module.String(function.name) << " f" << function.id.value;
			if (function.is_spec)
				output << " spec";
			else if (function.is_lemma)
				output << " lemma";
			if (function.is_extern)
			{
				output << " extern\n";
				continue;
			}
			output << " {\n";
			for (std::size_t block_index = 0; block_index < function.blocks.size(); ++block_index)
			{
				const VerificationBlock& block = function.blocks[block_index];
				output << "  b" << block_index << " " << module.String(block.name) << ":\n";
				for (InstructionId instruction_id = block.first_instruction;
				     instruction_id;
				     instruction_id = function.instructions[instruction_id.value].next)
				{
					const VerificationInstruction& instruction =
						function.instructions[instruction_id.value];
					output << "    ";
					if (instruction.result)
						output << "v" << instruction.result.value << " = ";
					output << OperationName(instruction.operation);
					for (std::uint32_t index = instruction.first_operand;
					     index < instruction.first_operand + instruction.operand_count;
					     ++index)
						output << (index == instruction.first_operand ? " " : ", ") << "v"
						       << function.operands[index].value;
					if (instruction.operation == VerificationOperation::Phi)
						for (std::uint32_t index = instruction.first_phi_input;
						     index < instruction.first_phi_input + instruction.phi_input_count;
						     ++index)
						{
							const VerificationPhiInput& input = function.phi_inputs[index];
							output << (index == instruction.first_phi_input ? " " : ", ") << "[b"
							       << input.predecessor.value << ": v" << input.value.value << "]";
						}
					if (instruction.operation == VerificationOperation::IntegerConstant
					    || instruction.operation == VerificationOperation::BoolConstant
					    || instruction.operation == VerificationOperation::Parameter)
						output << " " << (instruction.immediate_negative ? "-" : "")
						       << instruction.immediate;
					if (instruction.place)
						output << " place" << instruction.place.value;
					if (instruction.operation == VerificationOperation::Forall
					    && instruction.sub_block)
						output << " body=b" << instruction.sub_block.value
						       << (instruction.immediate != 0 ? " [inclusive]" : " [exclusive]");
					if (instruction.callee)
						output << " @" << module.String(module.functions[instruction.callee.value].name);
					else if (instruction.member)
						output << " ." << module.String(instruction.member);
					if (instruction.in_wrapping)
						output << " [wrapping]";
					if (instruction.is_augmented_assignment)
						output << " [augmented]";
					if (instruction.invariant_role != VerificationInvariantRole::None)
						output << " [invariant:" << InvariantRoleName(instruction.invariant_role) << "]";
					for (std::uint32_t index = instruction.first_effect;
					     index < instruction.first_effect + instruction.effect_count;
					     ++index)
						output << " effect" << static_cast<unsigned>(function.effects[index].kind);
					output << "\n";
				}
				const VerificationTerminator& terminator = block.terminator;
				output << "    ";
				switch (terminator.kind)
				{
					case VerificationTerminatorKind::Invalid: output << "<invalid>"; break;
					case VerificationTerminatorKind::Jump: output << "jump"; break;
					case VerificationTerminatorKind::Branch:
						output << "branch v" << terminator.value.value;
						break;
					case VerificationTerminatorKind::Switch:
						output << "switch v" << terminator.value.value;
						break;
					case VerificationTerminatorKind::Return:
						output << "return";
						if (terminator.value)
							output << " v" << terminator.value.value;
						break;
					case VerificationTerminatorKind::Unreachable: output << "unreachable"; break;
				}
				for (std::uint32_t edge_index = terminator.first_edge;
				     edge_index < terminator.first_edge + terminator.edge_count;
				     ++edge_index)
				{
					const VerificationEdge& edge = function.edges[edge_index];
					output << (edge_index == terminator.first_edge ? " " : ", ") << EdgeName(edge.kind)
					       << "->b" << edge.to.value;
					if (edge.kind == VerificationEdgeKind::Case)
						output << "[" << (edge.case_lower_negative ? "-" : "") << edge.case_lower
						       << "..=" << (edge.case_upper_negative ? "-" : "") << edge.case_upper
						       << "]";
				}
				output << "\n";
			}
			output << "}\n";
		}
		return output.str();
	}
}  // namespace Rhenium
