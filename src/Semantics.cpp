#include "Semantics.h"

#include "ForeignABI.h"
#include "Literals.h"
#include "StandardLibrary.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <algorithm>
#include <cctype>
#include <limits>
#include <sstream>
#include <unordered_set>

namespace Rhenium
{
	namespace
	{
		__extension__ using Int128  = __int128;
		__extension__ using UInt128 = unsigned __int128;

		bool IsIntegerTypeName(const std::string& name)
		{
			if (name == "usize" || name == "isize")
			{
				return true;
			}
			if (name.size() < 2 || (name[0] != 'u' && name[0] != 'i'))
			{
				return false;
			}
			return std::all_of(
				name.begin() + 1,
				name.end(),
				[](char value) { return std::isdigit(static_cast<unsigned char>(value)) != 0; }
			);
		}

		std::uint32_t FloatTypeWidth(std::string_view name)
		{
			if (name == "float16")
				return 16;
			if (name == "float32")
				return 32;
			if (name == "float64")
				return 64;
			if (name == "float128")
				return 128;
			return 0;
		}

		bool IsFloatTypeName(std::string_view name) { return FloatTypeWidth(name) != 0; }

		bool IsCTypeAliasName(std::string_view name)
		{
			return name == "c_char" || name == "c_schar" || name == "c_uchar" || name == "c_short"
			    || name == "c_ushort" || name == "c_int" || name == "c_uint" || name == "c_long"
			    || name == "c_ulong" || name == "c_longlong" || name == "c_ulonglong"
			    || name == "c_size_t" || name == "c_ssize_t" || name == "c_void";
		}

		enum class TargetFeatureArch : std::uint8_t
		{
			Invalid,
			X86,
			AArch64,
			Both,
		};

		TargetFeatureArch ClassifyTargetFeature(std::string_view feat)
		{
			if (feat == "aes")
				return TargetFeatureArch::Both;
			if (feat == "ssse3" || feat == "sse4.1" || feat == "sse4.2" || feat == "popcnt"
			    || feat == "pclmul" || feat == "avx" || feat == "fma" || feat == "avx2"
			    || feat == "bmi1" || feat == "bmi2" || feat == "adx" || feat == "sha"
			    || feat == "avx512f" || feat == "avx512dq" || feat == "avx512bw"
			    || feat == "avx512vl")
				return TargetFeatureArch::X86;
			if (feat == "neon" || feat == "pmull" || feat == "sha2" || feat == "crc"
			    || feat == "dotprod" || feat == "sve")
				return TargetFeatureArch::AArch64;
			return TargetFeatureArch::Invalid;
		}

		bool ValidateTargetFeatureList(
			const std::vector<std::string>& features,
			std::string&                    error_out
		)
		{
			bool saw_x86     = false;
			bool saw_aarch64 = false;
			for (const std::string& feat: features)
			{
				const TargetFeatureArch arch = ClassifyTargetFeature(feat);
				if (arch == TargetFeatureArch::Invalid)
				{
					error_out = "unknown CPU target feature `" + feat + "`";
					return false;
				}
				if (arch == TargetFeatureArch::X86)
					saw_x86 = true;
				else if (arch == TargetFeatureArch::AArch64)
					saw_aarch64 = true;
			}
			if (saw_x86 && saw_aarch64)
			{
				error_out =
					"cannot mix x86-64 and AArch64 features in the same `target_feature` or "
					"`cpu_has` specification";
				return false;
			}
			return true;
		}

		bool ParseTargetFeatureSpec(
			std::string_view          raw_literal,
			std::vector<std::string>& out,
			std::string&              error_out
		)
		{
			const DecodedByteLiteral decoded = DecodeByteLiteral(raw_literal);
			if (!decoded.valid)
			{
				error_out = "invalid string literal in CPU feature specification";
				return false;
			}
			const std::string text(decoded.bytes.begin(), decoded.bytes.end());
			std::size_t       pos = 0;
			while (pos <= text.size())
			{
				const std::size_t comma = text.find(',', pos);
				const std::size_t end   = comma == std::string::npos ? text.size() : comma;
				std::size_t       lo    = pos;
				std::size_t       hi    = end;
				while (lo < hi && (text[lo] == ' ' || text[lo] == '\t'))
					++lo;
				while (hi > lo && (text[hi - 1] == ' ' || text[hi - 1] == '\t'))
					--hi;
				if (hi > lo)
					out.push_back(text.substr(lo, hi - lo));
				if (comma == std::string::npos)
					break;
				pos = comma + 1;
			}
			if (out.empty())
			{
				error_out = "CPU feature specification must name at least one feature";
				return false;
			}
			return ValidateTargetFeatureList(out, error_out);
		}

		void ExpandTargetFeatureSet(std::unordered_set<std::string>& features)
		{
			bool changed = true;
			while (changed)
			{
				changed     = false;
				auto imply  = [&](const char* from, const char* to)
				{
					if (features.count(from) != 0 && features.insert(to).second)
						changed = true;
				};
				imply("avx512bw", "avx512f");
				imply("avx512dq", "avx512f");
				imply("avx512vl", "avx512f");
				imply("avx512f", "avx2");
				imply("avx512f", "fma");
				imply("avx2", "avx");
				imply("fma", "avx");
				imply("avx", "sse4.2");
				imply("sse4.2", "sse4.1");
				imply("sse4.1", "ssse3");
				imply("pmull", "neon");
				imply("sha2", "neon");
				imply("dotprod", "neon");
				imply("sve", "neon");
			}
		}

		void ExtractGuaranteedCpuFeatures(
			const SemanticModel&      model,
			const Expr*               expr,
			bool                      polarity,
			std::vector<std::string>& out
		)
		{
			if (!expr)
				return;
			if (expr->kind == Expr::Kind::Unary && expr->text == "!" && expr->first)
			{
				ExtractGuaranteedCpuFeatures(model, expr->first.get(), !polarity, out);
				return;
			}
			if (expr->kind == Expr::Kind::Binary && expr->first && expr->second)
			{
				if (polarity && expr->text == "&&")
				{
					ExtractGuaranteedCpuFeatures(model, expr->first.get(), true, out);
					ExtractGuaranteedCpuFeatures(model, expr->second.get(), true, out);
				}
				else if (!polarity && expr->text == "||")
				{
					ExtractGuaranteedCpuFeatures(model, expr->first.get(), false, out);
					ExtractGuaranteedCpuFeatures(model, expr->second.get(), false, out);
				}
				return;
			}
			if ((IsUnshadowedBuiltinCall(model, expr, "likely")
			     || IsUnshadowedBuiltinCall(model, expr, "unlikely"))
			    && expr->arguments.size() == 1 && expr->arguments[0])
			{
				ExtractGuaranteedCpuFeatures(model, expr->arguments[0].get(), polarity, out);
				return;
			}
			if (polarity
			    && (IsUnshadowedBuiltinCall(model, expr, "cpu_has")
			        || IsUnshadowedBuiltinCall(model, expr, "target_has"))
			    && expr->arguments.size() == 1 && expr->arguments[0]
			    && expr->arguments[0]->kind == Expr::Kind::String)
			{
				std::vector<std::string> parsed;
				std::string              err;
				if (ParseTargetFeatureSpec(expr->arguments[0]->text, parsed, err))
					out.insert(out.end(), parsed.begin(), parsed.end());
			}
		}

		bool StatementAlwaysExitsWithoutGoto(const Stmt* statement)
		{
			if (!statement)
				return false;
			switch (statement->kind)
			{
				case Stmt::Kind::Return:
				case Stmt::Kind::Break:
				case Stmt::Kind::Continue:
					return true;
				case Stmt::Kind::Block:
					for (const auto& child: statement->statements)
					{
						if (child && child->kind == Stmt::Kind::Label)
							return false;
						if (StatementAlwaysExitsWithoutGoto(child.get()))
							return true;
					}
					return false;
				case Stmt::Kind::If:
					return StatementAlwaysExitsWithoutGoto(statement->then_branch.get())
					    && StatementAlwaysExitsWithoutGoto(statement->else_branch.get());
				case Stmt::Kind::Wrapping:
				case Stmt::Kind::Unsafe:
					return StatementAlwaysExitsWithoutGoto(statement->then_branch.get());
				default:
					return false;
			}
		}

		struct BuiltinIntrinsicDescriptor
		{
			std::string_view name;
			bool             is_pure;
			bool             is_unsafe;
		};

		// Driven directly by spec/builtins.def via BuiltinsCatalog.inc.
		constexpr BuiltinIntrinsicDescriptor kBuiltinIntrinsics[] = {
#define RHN_INTRINSIC(id, iname, category, sig, is_pure, is_unsafe, summary) \
			{iname, is_pure, is_unsafe},
#include "BuiltinsCatalog.inc"
		};

		const BuiltinIntrinsicDescriptor* FindBuiltinIntrinsicDescriptor(std::string_view name)
		{
			for (const BuiltinIntrinsicDescriptor& descriptor: kBuiltinIntrinsics)
				if (descriptor.name == name)
					return &descriptor;
			return nullptr;
		}

		bool IsBuiltinPureIntrinsicName(std::string_view name)
		{
			const BuiltinIntrinsicDescriptor* descriptor = FindBuiltinIntrinsicDescriptor(name);
			return descriptor != nullptr && descriptor->is_pure;
		}

		bool IsBuiltinUnsafeIntrinsicName(std::string_view name)
		{
			const BuiltinIntrinsicDescriptor* descriptor = FindBuiltinIntrinsicDescriptor(name);
			return descriptor != nullptr && descriptor->is_unsafe;
		}

		bool IsBuiltinTypeName(const std::string& name)
		{
			return IsIntegerTypeName(name) || IsFloatTypeName(name) || IsCTypeAliasName(name)
			    || Type::ParseBuiltinVectorTypeName(name).has_value() || name == "float8"
			    || name == "bool" || name == "void";
		}

		bool HasForeignEnumName(const Type& type, std::string& invalid_name)
		{
			if (type.kind == Type::Kind::Enum && !IsForeignIdentifier(type.name))
			{
				invalid_name = type.name;
				return true;
			}
			return type.element && HasForeignEnumName(*type.element, invalid_name);
		}

		bool HasForeignEnumCase(
			const Type&          type,
			const SemanticModel& model,
			std::string&         invalid_name
		)
		{
			if (type.kind == Type::Kind::Enum)
			{
				const auto enumeration = model.enums.find(type.name);
				if (enumeration != model.enums.end() && enumeration->second.declaration)
					for (const EnumCase& item: enumeration->second.declaration->cases)
						if (!IsForeignIdentifier(item.name))
						{
							invalid_name = item.name;
							return true;
						}
			}
			return type.element && HasForeignEnumCase(*type.element, model, invalid_name);
		}

		bool ModuleHasForeignKeywords(std::string_view module, std::string& invalid_name)
		{
			std::size_t begin = 0;
			while (begin < module.size())
			{
				const std::size_t      dot = module.find('.', begin);
				const std::size_t      end = dot == std::string_view::npos ? module.size() : dot;
				const std::string_view component = module.substr(begin, end - begin);
				if (!IsForeignIdentifier(component))
				{
					invalid_name.assign(component);
					return true;
				}
				if (dot == std::string_view::npos)
					break;
				begin = dot + 1;
			}
			return false;
		}

		std::size_t ModuleComponentCount(std::string_view module)
		{
			if (module.empty())
				return 0;
			return static_cast<std::size_t>(std::count(module.begin(), module.end(), '.')) + 1;
		}

		std::size_t ForeignParameterCount(const FunctionSymbol& function)
		{
			std::size_t count = 0;
			for (const ParameterSymbol& parameter: function.parameters)
				count += parameter.type.kind == Type::Kind::Slice && !parameter.out ? 2 : 1;
			return count;
		}

		std::uint64_t UnsignedMaximum(std::uint32_t width)
		{
			return width >= 64 ? std::numeric_limits<std::uint64_t>::max()
			                   : ((std::uint64_t{1} << width) - 1);
		}

		std::uint64_t IntegerMaximum(const Type& type)
		{
			if (type.kind == Type::Kind::Enum && type.element)
			{
				return IntegerMaximum(*type.element);
			}
			if (type.kind != Type::Kind::Integer || type.bit_width == 0)
			{
				return 0;
			}
			if (!type.is_signed)
			{
				return UnsignedMaximum(type.bit_width);
			}
			return UnsignedMaximum(type.bit_width - 1);
		}

		std::uint32_t PositiveValueBits(const Type& type)
		{
			if (type.kind == Type::Kind::Enum && type.element)
				return PositiveValueBits(*type.element);
			if (!type.IsConcreteInteger() && type.kind != Type::Kind::Enum)
				return 0;
			if (type.bit_width == 0)
				return 0;
			return type.bit_width - (type.is_signed ? 1u : 0u);
		}

		bool FitsPositiveBits(std::uint64_t value, std::uint32_t bits)
		{
			if (bits >= 64)
				return true;
			if (bits == 0)
				return value == 0;
			return value <= ((std::uint64_t{1} << bits) - 1);
		}

		bool FitsNegativeMagnitude(std::uint64_t magnitude, const Type& target)
		{
			if (magnitude == 0)
				return true;
			if (!target.IsConcreteInteger() || !target.is_signed || target.bit_width == 0)
				return false;
			if (target.bit_width > 64)
				return true;
			if (target.bit_width == 64)
				return magnitude <= (std::uint64_t{1} << 63);
			return magnitude <= (std::uint64_t{1} << (target.bit_width - 1));
		}

		std::optional<Int128> ExactWideConstant(const ExpressionInfo& info)
		{
			if (info.signed_constant.known)
				return static_cast<Int128>(info.signed_constant.value);
			if (info.interval.known && info.interval.lower == info.interval.upper)
				return static_cast<Int128>(info.interval.lower);
			return std::nullopt;
		}

		Int128 BoundToWide(std::uint64_t magnitude, bool negative)
		{
			return negative ? -static_cast<Int128>(magnitude) : static_cast<Int128>(magnitude);
		}

		struct TypeLayout
		{
			std::uint64_t size  = 0;
			std::uint64_t align = 0;
		};

		std::optional<TypeLayout> ComputeTypeLayout(const Type& type, const SemanticModel& model)
		{
			switch (type.kind)
			{
				case Type::Kind::Bool: return TypeLayout{1, 1};
				case Type::Kind::Integer:
				case Type::Kind::Enum:
					{
						if (type.bit_width == 0)
							return std::nullopt;
						if (type.bit_width <= 8)
							return TypeLayout{1, 1};
						if (type.bit_width <= 16)
							return TypeLayout{2, 2};
						if (type.bit_width <= 32)
							return TypeLayout{4, 4};
						if (type.bit_width <= 64)
							return TypeLayout{8, 8};
						if (type.bit_width <= 128)
							return TypeLayout{16, 16};
						const std::uint64_t bytes = (static_cast<std::uint64_t>(type.bit_width) + 7u) / 8u;
						const std::uint64_t aligned = ((bytes + 15u) / 16u) * 16u;
						return TypeLayout{aligned, 16};
					}
				case Type::Kind::Float:
					{
						const std::uint64_t bytes = type.bit_width / 8u;
						return bytes == 0 ? std::nullopt : std::optional<TypeLayout>(TypeLayout{bytes, bytes});
					}
				case Type::Kind::Vector:
					{
						if (!type.element || type.array_length == 0)
							return std::nullopt;
						const auto elem = ComputeTypeLayout(*type.element, model);
						if (!elem)
							return std::nullopt;
						const std::uint64_t size  = type.array_length * elem->size;
						const std::uint64_t align = std::min<std::uint64_t>(size, 64);
						return TypeLayout{size, std::max<std::uint64_t>(1, align)};
					}
				case Type::Kind::VectorMask:
					{
						if (type.array_length == 0)
							return std::nullopt;
						const std::uint64_t bytes =
							std::max<std::uint64_t>(1, (type.array_length + 7u) / 8u);
						return TypeLayout{bytes, bytes};
					}
				case Type::Kind::Pointer: return TypeLayout{8, 8};
				case Type::Kind::Slice: return TypeLayout{16, 8};
				case Type::Kind::Array:
					{
						if (!type.element)
							return std::nullopt;
						const auto element = ComputeTypeLayout(*type.element, model);
						if (!element)
							return std::nullopt;
						if (element->size != 0
						    && type.array_length
						           > static_cast<std::uint64_t>(
										 std::numeric_limits<std::int64_t>::max()
									 )
						                 / element->size)
							return std::nullopt;
						return TypeLayout{type.array_length * element->size, element->align};
					}
				case Type::Kind::Struct:
					{
						const auto found = model.structs.find(type.name);
						if (found == model.structs.end() || !found->second.layout_valid)
							return std::nullopt;
						return TypeLayout{found->second.size, found->second.align};
					}
				case Type::Kind::Union:
					{
						const auto found = model.unions.find(type.name);
						if (found == model.unions.end() || !found->second.layout_valid)
							return std::nullopt;
						return TypeLayout{found->second.size, found->second.align};
					}
				case Type::Kind::Void:
				case Type::Kind::Null:
				case Type::Kind::Error:
				case Type::Kind::UntypedInteger:
				case Type::Kind::UntypedFloat:
				case Type::Kind::DynamicArray: return std::nullopt;
			}
			return std::nullopt;
		}

		bool StatementAlwaysDiverges(const Stmt* statement)
		{
			if (!statement)
				return false;
			switch (statement->kind)
			{
				case Stmt::Kind::Return:
				case Stmt::Kind::Break:
				case Stmt::Kind::Continue:
				case Stmt::Kind::Goto: return true;
				case Stmt::Kind::Block:
					{
						bool diverged = false;
						for (const auto& child: statement->statements)
						{
							if (!child)
								continue;
							if (child->kind == Stmt::Kind::Label)
							{
								diverged = false;
								continue;
							}
							if (!diverged && StatementAlwaysDiverges(child.get()))
								diverged = true;
						}
						return diverged;
					}
				case Stmt::Kind::If:
					return statement->then_branch && statement->else_branch
					    && StatementAlwaysDiverges(statement->then_branch.get())
					    && StatementAlwaysDiverges(statement->else_branch.get());
				case Stmt::Kind::Match:
					if (statement->arms.empty())
						return false;
					for (const auto& arm: statement->arms)
						if (!StatementAlwaysDiverges(arm.get()))
							return false;
					return true;
				case Stmt::Kind::Wrapping:
				case Stmt::Kind::Unsafe:
					return StatementAlwaysDiverges(statement->then_branch.get());
				default: return false;
			}
		}

		std::uint64_t SaturatingAdd(std::uint64_t a, std::uint64_t b)
		{
			constexpr std::uint64_t kMax = std::numeric_limits<std::uint64_t>::max();
			return a > kMax - b ? kMax : a + b;
		}

		void AddStackSlot(std::uint64_t& bytes, std::uint64_t size, std::uint64_t align)
		{
			const std::uint64_t effective_align = std::max<std::uint64_t>(1, align);
			const std::uint64_t rem             = bytes % effective_align;
			if (rem != 0)
				bytes = SaturatingAdd(bytes, effective_align - rem);
			bytes = SaturatingAdd(bytes, size);
		}

		bool IsComparison(const std::string& operation)
		{
			return operation == "==" || operation == "!=" || operation == "<" || operation == "<="
			    || operation == ">" || operation == ">=";
		}

		bool IsArithmetic(const std::string& operation)
		{
			return operation == "+" || operation == "-" || operation == "*" || operation == "/"
			    || operation == "%" || operation == "&" || operation == "|" || operation == "^";
		}

		bool IsShift(const std::string& operation)
		{
			return operation == "<<" || operation == ">>";
		}

		constexpr std::size_t kMaxCheckNestingDepth = 512;
		const char            kUnknownSliceOrigin   = 0;
		const char            kLiteralSliceOrigin   = 0;

		struct CheckDepthGuard
		{
			std::size_t& depth;

			explicit CheckDepthGuard(std::size_t& depth_ref)
				: depth(depth_ref)
			{
				++depth;
			}

			~CheckDepthGuard() { --depth; }
		};

		void CollectExactSliceOrigins(
			const Expr*                      expr,
			const SemanticModel&             model,
			std::unordered_set<const void*>& out,
			std::size_t                      depth = 0
		)
		{
			if (!expr || depth > 64)
			{
				out.insert(&kUnknownSliceOrigin);
				return;
			}
			switch (expr->kind)
			{
				case Expr::Kind::ByteString:
				case Expr::Kind::String:
					out.insert(&kLiteralSliceOrigin);
					return;
				case Expr::Kind::Conditional:
					CollectExactSliceOrigins(expr->second.get(), model, out, depth + 1);
					CollectExactSliceOrigins(expr->third.get(), model, out, depth + 1);
					return;
				case Expr::Kind::Index:
					{
						if (!expr->first || !expr->second)
						{
							out.insert(&kUnknownSliceOrigin);
							return;
						}
						const ExpressionInfo* base_info = model.Get(expr->first.get());
						const ExpressionInfo* res_info  = model.Get(expr);
						const bool            is_subslice =
							expr->second->kind == Expr::Kind::Range
							|| (res_info && res_info->type.kind == Type::Kind::Slice
							    && base_info
							    && (base_info->type.kind == Type::Kind::Slice
							        || base_info->type.kind == Type::Kind::Array
							        || base_info->type.kind == Type::Kind::DynamicArray)
							    && base_info->type.element
							    && base_info->type.element->kind != Type::Kind::Slice
							    && base_info->type.element->kind != Type::Kind::Pointer);
						if (is_subslice && base_info
						    && (base_info->type.kind == Type::Kind::Slice
						        || base_info->type.kind == Type::Kind::Array
						        || base_info->type.kind == Type::Kind::DynamicArray))
						{
							CollectExactSliceOrigins(expr->first.get(), model, out, depth + 1);
							return;
						}
						out.insert(&kUnknownSliceOrigin);
						return;
					}
				case Expr::Kind::Member:
					{
						if (!expr->first)
						{
							out.insert(&kUnknownSliceOrigin);
							return;
						}
						const ExpressionInfo* base_info = model.Get(expr->first.get());
						const ExpressionInfo* res_info  = model.Get(expr);
						if (base_info && base_info->type.kind != Type::Kind::Pointer && res_info
						    && (res_info->type.kind == Type::Kind::Array
						        || res_info->type.kind == Type::Kind::DynamicArray
						        || res_info->type.kind == Type::Kind::Struct))
						{
							CollectExactSliceOrigins(expr->first.get(), model, out, depth + 1);
							return;
						}
						out.insert(&kUnknownSliceOrigin);
						return;
					}
				case Expr::Kind::Name:
					{
						const ExpressionInfo* info = model.Get(expr);
						if (!info || !info->symbol)
						{
							out.insert(&kUnknownSliceOrigin);
							return;
						}
						if (info->type.kind == Type::Kind::Pointer)
						{
							out.insert(&kUnknownSliceOrigin);
							return;
						}
						const auto git = model.globals.find(expr->text);
						if (git != model.globals.end() && git->second.symbol == info->symbol)
						{
							if (git->second.type.kind == Type::Kind::Array
							    || git->second.type.kind == Type::Kind::Struct)
								out.insert(info->symbol);
							else
								out.insert(&kUnknownSliceOrigin);
							return;
						}
						out.insert(info->symbol);
						return;
					}
				default:
					out.insert(&kUnknownSliceOrigin);
					return;
			}
		}

		void ExpandFrameOriginSymbols(
			const void*                                                            sym,
			const std::unordered_map<const void*, std::unordered_set<const void*>>& origins,
			std::unordered_set<const void*>&                                       visited,
			std::unordered_set<const void*>&                                       out
		)
		{
			if (!sym || !visited.insert(sym).second)
				return;
			out.insert(sym);
			const auto it = origins.find(sym);
			if (it != origins.end())
				for (const void* parent: it->second)
					ExpandFrameOriginSymbols(parent, origins, visited, out);
		}

		void CollectFrameRoots(
			const Expr*                                                            expression,
			const SemanticModel&                                                   model,
			const std::unordered_map<const void*, std::unordered_set<const void*>>& origins,
			std::unordered_set<const void*>&                                       out
		)
		{
			if (!expression)
				return;
			switch (expression->kind)
			{
				case Expr::Kind::Member:
				case Expr::Kind::Index:
				case Expr::Kind::Unary:
					CollectFrameRoots(expression->first.get(), model, origins, out);
					return;
				case Expr::Kind::Conditional:
					CollectFrameRoots(expression->second.get(), model, origins, out);
					CollectFrameRoots(expression->third.get(), model, origins, out);
					return;
				case Expr::Kind::CompoundLiteral:
					for (const Expr::InitializerItem& item: expression->initializers)
						CollectFrameRoots(item.value.get(), model, origins, out);
					return;
				case Expr::Kind::Call:
					for (const auto& arg: expression->arguments)
						CollectFrameRoots(arg.get(), model, origins, out);
					return;
				default: break;
			}
			const ExpressionInfo* info = model.Get(expression);
			if (!info || !info->symbol)
				return;
			std::unordered_set<const void*> visited;
			ExpandFrameOriginSymbols(info->symbol, origins, visited, out);
		}

		bool IsTargetThroughSliceOrPointer(const Expr* expression, const SemanticModel& model)
		{
			const Expr* current = expression;
			while (current)
			{
				if (current->kind == Expr::Kind::Unary && current->text == "*")
					return true;
				if (current->kind == Expr::Kind::Index && current->first)
				{
					const ExpressionInfo* base = model.Get(current->first.get());
					if (base
					    && (base->type.kind == Type::Kind::Slice
					        || base->type.kind == Type::Kind::Pointer))
						return true;
					current = current->first.get();
					continue;
				}
				if (current->kind == Expr::Kind::Member && current->first)
				{
					const ExpressionInfo* base = model.Get(current->first.get());
					if (base && base->type.kind == Type::Kind::Pointer)
						return true;
					current = current->first.get();
					continue;
				}
				break;
			}
			return false;
		}

		bool IsIndexOrDerefWrite(const Expr* expression)
		{
			const Expr* current = expression;
			while (current)
			{
				if (current->kind == Expr::Kind::Index)
					return true;
				if (current->kind == Expr::Kind::Unary && current->text == "*")
					return true;
				if (current->kind == Expr::Kind::Member)
				{
					current = current->first.get();
					continue;
				}
				break;
			}
			return false;
		}

		bool ExpressionMayHaveSideEffects(const Expr* expression)
		{
			if (!expression)
				return false;
			if (expression->kind == Expr::Kind::Call)
				return true;
			if (ExpressionMayHaveSideEffects(expression->first.get())
			    || ExpressionMayHaveSideEffects(expression->second.get())
			    || ExpressionMayHaveSideEffects(expression->third.get()))
				return true;
			for (const auto& argument: expression->arguments)
				if (ExpressionMayHaveSideEffects(argument.get()))
					return true;
			for (const auto& item: expression->initializers)
				if (ExpressionMayHaveSideEffects(item.value.get()))
					return true;
			return false;
		}

		bool Terminates(const Stmt* statement)
		{
			if (statement == nullptr)
			{
				return false;
			}
			if (statement->kind == Stmt::Kind::Return || statement->kind == Stmt::Kind::Break
			    || statement->kind == Stmt::Kind::Continue || statement->kind == Stmt::Kind::Goto)
			{
				return true;
			}
			if (statement->kind == Stmt::Kind::Block)
			{
				return !statement->statements.empty()
				    && Terminates(statement->statements.back().get());
			}
			if (statement->kind == Stmt::Kind::Wrapping)
				return Terminates(statement->then_branch.get());
			if (statement->kind == Stmt::Kind::If)
			{
				return Terminates(statement->then_branch.get())
				    && Terminates(statement->else_branch.get());
			}
			if (statement->kind == Stmt::Kind::Match)
			{
				if (!statement->exhaustive || statement->arms.empty())
					return false;
				return std::all_of(
					statement->arms.begin(),
					statement->arms.end(),
					[](const auto& arm) { return Terminates(arm.get()); }
				);
			}
			return false;
		}

		const Expr* RegionBase(const Expr* expression)
		{
			if (!expression)
				return nullptr;
			if (expression->kind == Expr::Kind::Name)
				return expression;
			if ((expression->kind == Expr::Kind::Index || expression->kind == Expr::Kind::Member)
			    && expression->first)
				return RegionBase(expression->first.get());
			return nullptr;
		}

		const void* RegionRoot(const Expr* expression, const SemanticModel& model)
		{
			const Expr*           base = RegionBase(expression);
			const ExpressionInfo* info = model.Get(base);
			return info ? info->symbol : nullptr;
		}

	}  // namespace

	Type Type::Error() { return {}; }

	Type Type::UntypedInteger()
	{
		Type type;
		type.kind = Kind::UntypedInteger;
		return type;
	}

	Type Type::UntypedFloat()
	{
		Type type;
		type.kind = Kind::UntypedFloat;
		type.name = "floating-point literal";
		return type;
	}

	Type Type::Null()
	{
		Type type;
		type.kind = Kind::Null;
		type.name = "null";
		return type;
	}

	Type Type::Void()
	{
		Type type;
		type.kind = Kind::Void;
		type.name = "void";
		return type;
	}

	Type Type::Bool()
	{
		Type type;
		type.kind      = Kind::Bool;
		type.bit_width = 1;
		type.name      = "bool";
		return type;
	}

	Type Type::Integer(std::uint32_t width, bool signedness, std::string integer_name)
	{
		Type type;
		type.kind      = Kind::Integer;
		type.bit_width = width;
		type.is_signed = signedness;
		type.name      = integer_name.empty() ? (signedness ? "i" : "u") + std::to_string(width)
		                                      : std::move(integer_name);
		return type;
	}

	Type Type::Float(std::uint32_t width)
	{
		if (width != 16 && width != 32 && width != 64 && width != 128)
			return Error();
		Type type;
		type.kind      = Kind::Float;
		type.bit_width = width;
		type.name      = "float" + std::to_string(width);
		return type;
	}

	Type Type::Vector(Type element_type, std::uint64_t lanes)
	{
		Type type;
		type.kind         = Kind::Vector;
		type.array_length = lanes;
		type.bit_width    = static_cast<std::uint32_t>(element_type.bit_width * lanes);
		type.is_signed    = element_type.is_signed;
		type.is_secret    = element_type.is_secret;
		const std::string elem_prefix =
			element_type.kind == Kind::Float
				? ("f" + std::to_string(element_type.bit_width))
				: element_type.name;
		type.name    = elem_prefix + "x" + std::to_string(lanes);
		type.element = std::make_shared<Type>(element_type.WithoutSecret());
		return type;
	}

	Type Type::VectorMask(std::uint64_t lanes)
	{
		Type type;
		type.kind         = Kind::VectorMask;
		type.array_length = lanes;
		type.bit_width    = static_cast<std::uint32_t>(lanes);
		type.name         = "mask" + std::to_string(lanes);
		return type;
	}

	std::optional<Type> Type::ParseBuiltinVectorTypeName(std::string_view name)
	{
		if (name.rfind("mask", 0) == 0 && name.size() > 4)
		{
			const std::string_view rest = name.substr(4);
			if (rest == "2")
				return VectorMask(2);
			if (rest == "4")
				return VectorMask(4);
			if (rest == "8")
				return VectorMask(8);
			if (rest == "16")
				return VectorMask(16);
			if (rest == "32")
				return VectorMask(32);
			if (rest == "64")
				return VectorMask(64);
			return std::nullopt;
		}
		const std::size_t x_pos = name.find('x');
		if (x_pos == std::string_view::npos || x_pos < 2 || x_pos + 1 >= name.size())
			return std::nullopt;
		const std::string_view elem_sv  = name.substr(0, x_pos);
		const std::string_view lanes_sv = name.substr(x_pos + 1);
		std::uint64_t          lanes    = 0;
		for (char c: lanes_sv)
		{
			if (c < '0' || c > '9')
				return std::nullopt;
			lanes = lanes * 10 + static_cast<std::uint64_t>(c - '0');
			if (lanes > 64)
				return std::nullopt;
		}
		if (lanes != 2 && lanes != 4 && lanes != 8 && lanes != 16 && lanes != 32 && lanes != 64)
			return std::nullopt;
		Type elem;
		if (elem_sv == "u8")
			elem = Integer(8, false, "u8");
		else if (elem_sv == "i8")
			elem = Integer(8, true, "i8");
		else if (elem_sv == "u16")
			elem = Integer(16, false, "u16");
		else if (elem_sv == "i16")
			elem = Integer(16, true, "i16");
		else if (elem_sv == "u32")
			elem = Integer(32, false, "u32");
		else if (elem_sv == "i32")
			elem = Integer(32, true, "i32");
		else if (elem_sv == "u64")
			elem = Integer(64, false, "u64");
		else if (elem_sv == "i64")
			elem = Integer(64, true, "i64");
		else if (elem_sv == "f32")
			elem = Float(32);
		else if (elem_sv == "f64")
			elem = Float(64);
		else
			return std::nullopt;
		const std::uint64_t total_bits = elem.bit_width * lanes;
		if (total_bits != 64 && total_bits != 128 && total_bits != 256 && total_bits != 512)
			return std::nullopt;
		return Vector(std::move(elem), lanes);
	}

	Type Type::Array(Type element_type, std::uint64_t length)
	{
		Type type;
		type.kind         = Kind::Array;
		type.array_length = length;
		type.element      = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::DynamicArray(Type element_type)
	{
		Type type;
		type.kind    = Kind::DynamicArray;
		type.element = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::Slice(Type element_type, bool element_const)
	{
		Type type;
		type.kind     = Kind::Slice;
		type.is_const = element_const;
		type.element  = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::Pointer(Type element_type, bool element_const)
	{
		Type type;
		type.kind     = Kind::Pointer;
		type.is_const = element_const;
		type.element  = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::Enumeration(std::string enum_name, Type underlying)
	{
		Type type;
		type.kind      = Kind::Enum;
		type.name      = std::move(enum_name);
		type.bit_width = underlying.bit_width;
		type.is_signed = underlying.is_signed;
		type.element   = std::make_shared<Type>(std::move(underlying));
		return type;
	}

	Type Type::Structure(std::string struct_name)
	{
		Type type;
		type.kind = Kind::Struct;
		type.name = std::move(struct_name);
		return type;
	}

	Type Type::TaggedUnion(std::string union_name)
	{
		Type type;
		type.kind = Kind::Union;
		type.name = std::move(union_name);
		return type;
	}

	std::string Type::ToString() const
	{
		const std::string secret_prefix = is_secret ? "secret " : "";
		if (!refinement.empty())
			return secret_prefix + refinement;
		switch (kind)
		{
			case Kind::Error: return "<error>";
			case Kind::UntypedInteger: return "integer literal";
			case Kind::UntypedFloat: return "floating-point literal";
			case Kind::Null: return "null";
			case Kind::Void: return "void";
			case Kind::Bool: return secret_prefix + "bool";
			case Kind::Integer: return secret_prefix + name;
			case Kind::Float: return secret_prefix + name;
			case Kind::Vector:
			case Kind::VectorMask: return secret_prefix + name;
			case Kind::Array:
				return secret_prefix + (element ? element->ToString() : "<error>") + '['
				     + std::to_string(array_length) + ']';
			case Kind::DynamicArray:
				return secret_prefix + (element ? element->ToString() : "<error>") + "[*]";
			case Kind::Slice:
				return std::string(is_const ? "const " : "")
				     + (element ? element->ToString() : "<error>") + "[]";
			case Kind::Pointer:
				return std::string(is_const ? "const " : "")
				     + (element ? element->ToString() : "<error>") + '*';
			case Kind::Enum:
			case Kind::Struct:
			case Kind::Union: return secret_prefix + name;
		}
		return "<error>";
	}

	bool Type::operator==(const Type& other) const
	{
		if (kind != other.kind)
		{
			return false;
		}
		switch (kind)
		{
			case Kind::Error: return true;
			case Kind::UntypedInteger:
			case Kind::UntypedFloat:
			case Kind::Null:
			case Kind::Void: return true;
			case Kind::Bool: return is_secret == other.is_secret;
			case Kind::Integer:
				return bit_width == other.bit_width && is_signed == other.is_signed
				    && is_secret == other.is_secret;
			case Kind::Float: return bit_width == other.bit_width && is_secret == other.is_secret;
			case Kind::Vector:
				return array_length == other.array_length && is_secret == other.is_secret
				    && element && other.element && *element == *other.element;
			case Kind::VectorMask:
				return array_length == other.array_length && is_secret == other.is_secret;
			case Kind::Enum:
			case Kind::Struct:
			case Kind::Union: return name == other.name && is_secret == other.is_secret;
			case Kind::Array:
				return array_length == other.array_length && is_secret == other.is_secret
				    && element && other.element && *element == *other.element;
			case Kind::DynamicArray:
				return is_secret == other.is_secret && element && other.element
				    && *element == *other.element;
			case Kind::Slice:
			case Kind::Pointer:
				return is_const == other.is_const && is_secret == other.is_secret && element
				    && other.element && *element == *other.element;
		}
		return false;
	}

	const ExpressionInfo* SemanticModel::Get(const Expr* expression) const
	{
		const auto found = expressions.find(expression);
		return found == expressions.end() ? nullptr : &found->second;
	}

	ExpressionInfo* SemanticModel::Get(const Expr* expression)
	{
		const auto found = expressions.find(expression);
		return found == expressions.end() ? nullptr : &found->second;
	}

	SemanticModel TypeChecker::Check(
		const Module&                                       module,
		std::vector<std::shared_ptr<LoadedModuleInterface>> imports,
		const CheckOptions&                                 options
	)
	{
		m_model         = {};
		m_check_options = options;
		m_scopes.clear();
		m_module_canonical_to_alias.clear();
		m_current_function = nullptr;
		m_current_import_alias.clear();
		m_loop_depth       = 0;
		m_wrapping_depth   = 0;
		m_unsafe_depth     = 0;
		m_contract_depth   = 0;

		// Index available loaded interfaces by module name and verify cross-dependency hashes.
		std::unordered_map<std::string, std::shared_ptr<LoadedModuleInterface>> by_name;
		std::unordered_map<std::string, std::uint64_t>                          loaded_hashes;
		for (auto& iface: imports)
		{
			if (!iface || !iface->module)
				continue;
			loaded_hashes[iface->module_name] = iface->interface_hash;
			by_name[iface->module_name]       = iface;
		}

		std::unordered_set<std::string> seen_aliases;
		std::unordered_set<std::string> seen_modules;
		for (const ImportDecl& imp: module.imports)
		{
			if (!imp.module_name.empty() && imp.module_name == module.name)
			{
				AddError(imp.module_span, "module cannot import itself: `" + imp.module_name + "`");
				continue;
			}
			if (!seen_aliases.insert(imp.alias).second)
			{
				AddError(
					imp.alias_span,
					"duplicate import alias `" + imp.alias + "`",
					"use `import " + imp.module_name + " as <alias>;` to disambiguate"
				);
				continue;
			}
			if (!seen_modules.insert(imp.module_name).second)
			{
				AddError(imp.module_span, "duplicate import of module `" + imp.module_name + "`");
				continue;
			}
			const auto found = by_name.find(imp.module_name);
			if (found == by_name.end())
			{
				AddError(
					imp.module_span,
					"cannot find module interface for `" + imp.module_name + "`",
					"build the dependency with `--emit-interface` and pass `-I <dir>`"
				);
				continue;
			}
			std::shared_ptr<LoadedModuleInterface> loaded = found->second;
			for (const InterfaceDependency& dep: loaded->dependencies)
			{
				const auto dep_it = loaded_hashes.find(dep.module_name);
				if (dep_it != loaded_hashes.end() && dep_it->second != dep.interface_hash)
					AddError(
						imp.module_span,
						"stale module interface: `" + loaded->module_name
							+ "` was built against a different interface of `" + dep.module_name
							+ "`",
						"rebuild `" + loaded->module_name + "` against the current `"
							+ dep.module_name + ".rhi`"
					);
			}
			loaded->alias = imp.alias;
			m_model.import_aliases.emplace(imp.alias, imp.module_name);
			m_module_canonical_to_alias[loaded->module_name] = imp.alias;
			m_model.imported_modules.push_back(std::move(loaded));
		}

		// Register transitive dependency interfaces (loaded by the driver for
		// canonical type/symbol resolution inside direct imports) under an internal
		// non-colliding prefix so consumer aliases can never hijack them.
		for (auto& iface: imports)
		{
			if (!iface || !iface->module || seen_modules.count(iface->module_name) != 0)
				continue;
			if (m_module_canonical_to_alias.count(iface->module_name) != 0)
				continue;
			const std::string internal_alias = "@mod." + iface->module_name;
			iface->alias                     = internal_alias;
			m_module_canonical_to_alias[iface->module_name] = internal_alias;
			m_model.imported_modules.push_back(iface);
		}

		// Order imported modules topologically (dependencies before dependents) so
		// cross-module types/enums/globals referenced via canonical module names
		// are always registered before any dependent interface declares its signatures.
		{
			std::unordered_map<std::string, std::shared_ptr<LoadedModuleInterface>> mod_map;
			for (const auto& iface: m_model.imported_modules)
				mod_map[iface->module_name] = iface;
			std::vector<std::shared_ptr<LoadedModuleInterface>> ordered;
			ordered.reserve(m_model.imported_modules.size());
			std::unordered_map<std::string, int> state;
			auto visit = [&](auto&& self, const std::shared_ptr<LoadedModuleInterface>& iface) -> void
			{
				if (!iface)
					return;
				int& st = state[iface->module_name];
				if (st != 0)
					return;
				st = 1;
				for (const InterfaceDependency& dep: iface->dependencies)
				{
					if (const auto dit = mod_map.find(dep.module_name); dit != mod_map.end())
						self(self, dit->second);
				}
				st = 2;
				ordered.push_back(iface);
			};
			for (const auto& iface: m_model.imported_modules)
				visit(visit, iface);
			m_model.imported_modules = std::move(ordered);
		}

		for (const auto& iface: m_model.imported_modules)
		{
			m_current_import_alias = iface->alias;
			DeclareTopLevel(*iface->module, iface->alias, iface->module_name);
		}
		m_current_import_alias.clear();
		DeclareTopLevel(module, {}, module.name);
		ValidatePublicVisibility(module);
		ComputeContractPurity();
		ComputeInferredGlobalReads();

		PushScope();
		std::unordered_set<std::string> initialized_globals;
		for (const auto& iface: m_model.imported_modules)
		{
			m_current_import_alias = iface->alias;
			for (const auto& declaration: iface->module->declarations)
			{
				if (declaration->kind == Decl::Kind::Global && declaration->global
				    && declaration->global->value)
				{
					const std::string key    = iface->alias + "." + declaration->global->name;
					const auto        symbol = m_model.globals.find(key);
					if (symbol != m_model.globals.end())
					{
						ExpressionInfo value =
							CheckExpression(*declaration->global->value, &symbol->second.type);
						MakeAssignable(
							*declaration->global->value,
							value,
							symbol->second.type,
							"imported global constant initializer"
						);
						initialized_globals.insert(key);
					}
				}
			}
		}
		m_current_import_alias.clear();
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind == Decl::Kind::Global && declaration->global
			    && declaration->global->value)
			{
				const auto symbol = m_model.globals.find(declaration->global->name);
				if (symbol != m_model.globals.end())
				{
					ExpressionInfo value =
						CheckExpression(*declaration->global->value, &symbol->second.type);
					if (MakeAssignable(
							*declaration->global->value,
							value,
							symbol->second.type,
							"global constant initializer"
						)
					    && !value.type.IsError())
					{
						ValidateGlobalConstant(*declaration->global->value, initialized_globals);
					}
					initialized_globals.insert(declaration->global->name);
				}
			}
		}
		PopScope();

		for (const auto& iface: m_model.imported_modules)
		{
			m_current_import_alias = iface->alias;
			CheckTypeAliases(*iface->module, iface->alias);
			CheckStructInvariants(*iface->module, iface->alias);
		}
		m_current_import_alias.clear();
		CheckTypeAliases(module);
		CheckStructInvariants(module);

		for (const auto& iface: m_model.imported_modules)
		{
			m_current_import_alias = iface->alias;
			for (const auto& declaration: iface->module->declarations)
				if (declaration->kind == Decl::Kind::Function && declaration->function)
					CheckFunction(
						*declaration->function,
						iface->alias + "." + declaration->function->name
					);
		}
		m_current_import_alias.clear();
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind == Decl::Kind::Function && declaration->function)
			{
				CheckFunction(*declaration->function, declaration->function->name);
			}
		}
		if (!HasErrors(m_model.diagnostics))
		{
			AnalyzeTerminationCycles(module);
			AnalyzeStackBudgets(module);
		}
		m_model.type_checked = !HasErrors(m_model.diagnostics);
		return std::move(m_model);
	}

	std::optional<TypeChecker::ConstExtentValue> TypeChecker::EvaluateConstExtentTyped(
		const Expr&                      expr,
		std::unordered_set<const void*>& visiting,
		bool                             allow_locals
	)
	{
		auto parse_int_type_spec = [](const std::string& tname,
		                              std::uint32_t&     width,
		                              bool&              is_signed) -> bool
		{
			if (tname == "usize")
			{
				width     = 64;
				is_signed = false;
				return true;
			}
			if (tname == "isize")
			{
				width     = 64;
				is_signed = true;
				return true;
			}
			if (tname.size() < 2 || (tname[0] != 'u' && tname[0] != 'i'))
				return false;
			try
			{
				const unsigned long parsed = std::stoul(tname.substr(1));
				if (parsed == 0 || parsed > 65535)
					return false;
				width     = static_cast<std::uint32_t>(parsed);
				is_signed = (tname[0] == 'i');
				return true;
			}
			catch (...)
			{
				return false;
			}
		};
		auto fits_width = [](std::uint64_t val, std::uint32_t width, bool is_signed) -> bool
		{
			if (width == 0)
				return true;
			const std::uint32_t pos_bits = width - (is_signed ? 1u : 0u);
			return FitsPositiveBits(val, pos_bits);
		};
		switch (expr.kind)
		{
			case Expr::Kind::Integer:
				{
					if (!expr.integer_literal_valid)
						return std::nullopt;
					const std::string_view suffix = expr.IntegerSuffix();
					if (suffix.empty())
						return ConstExtentValue{expr.integer_value, 0, false};
					std::uint32_t width     = 0;
					bool          is_signed = false;
					if (!parse_int_type_spec(std::string(suffix), width, is_signed))
						return std::nullopt;
					if (!fits_width(expr.integer_value, width, is_signed))
						return std::nullopt;
					return ConstExtentValue{expr.integer_value, width, is_signed};
				}
			case Expr::Kind::Name:
				{
					const bool eff_allow_locals = allow_locals && !m_in_global_extent_eval;
					// Check local `const` integer bindings first (only when evaluating in local
					// lexical scope, never when expanding a module-level global's initializer).
					if (eff_allow_locals)
					if (const Variable* local = LookupVariable(expr.text))
					{
						if (local->is_mutable || !local->type.IsConcreteInteger())
							return std::nullopt;
						if (const auto* decl_stmt = static_cast<const Stmt*>(local->symbol);
						    decl_stmt && decl_stmt->kind == Stmt::Kind::Variable
						    && decl_stmt->is_const && decl_stmt->expression)
						{
							// If the initializer was already type-checked, trust only its
							// checked constant interval (preventing wrapping/overflowing
							// `const u8 n = 255u8 + 2` from being re-evaluated untyped!).
							if (const ExpressionInfo* init_info =
							        m_model.Get(decl_stmt->expression.get()))
							{
								if (init_info->interval.known
								    && init_info->interval.lower == init_info->interval.upper
								    && fits_width(
									    init_info->interval.lower,
									    local->type.bit_width,
									    local->type.is_signed
								    ))
									return ConstExtentValue{
										init_info->interval.lower,
										local->type.bit_width,
										local->type.is_signed,
									};
								return std::nullopt;
							}
							if (visiting.insert(local->symbol).second)
							{
								const auto v = EvaluateConstExtentTyped(
									*decl_stmt->expression,
									visiting,
									true
								);
								visiting.erase(local->symbol);
								if (v
								    && fits_width(
									    v->value,
									    local->type.bit_width,
									    local->type.is_signed
								    ))
									return ConstExtentValue{
										v->value,
										local->type.bit_width,
										local->type.is_signed,
									};
							}
						}
						return std::nullopt;
					}
					// Check module-scoped / imported global `const` declarations.
					auto lookup_global = [&](const std::string& key)
						-> std::optional<ConstExtentValue>
					{
						const auto it = m_model.globals.find(key);
						if (it == m_model.globals.end() || !it->second.declaration
						    || !it->second.declaration->value)
							return std::nullopt;
						if (!visiting.insert(it->second.declaration).second)
							return std::nullopt;
						const std::string saved_alias = m_current_import_alias;
						if (it->second.is_imported)
						{
							for (const auto& iface: m_model.imported_modules)
								if (iface->module_name == it->second.origin_module)
								{
									m_current_import_alias = iface->alias;
									break;
								}
						}
						const bool saved_in_global = m_in_global_extent_eval;
						m_in_global_extent_eval    = true;
						const auto v = EvaluateConstExtentTyped(
							*it->second.declaration->value,
							visiting,
							false
						);
						m_in_global_extent_eval = saved_in_global;
						m_current_import_alias  = saved_alias;
						visiting.erase(it->second.declaration);
						if (!v)
							return std::nullopt;
						std::uint32_t g_width  = v->bit_width;
						bool          g_signed = v->is_signed;
						if (it->second.type.IsConcreteInteger())
						{
							g_width  = it->second.type.bit_width;
							g_signed = it->second.type.is_signed;
						}
						else if (it->second.declaration->type.kind == TypeSyntax::Kind::Named)
						{
							std::uint32_t pw = 0;
							bool          ps = false;
							if (parse_int_type_spec(it->second.declaration->type.name, pw, ps))
							{
								g_width  = pw;
								g_signed = ps;
							}
						}
						if (!fits_width(v->value, g_width, g_signed))
							return std::nullopt;
						return ConstExtentValue{v->value, g_width, g_signed};
					};
					if (!m_current_import_alias.empty())
						if (auto v = lookup_global(m_current_import_alias + "." + expr.text))
							return v;
					return lookup_global(expr.text);
				}
			case Expr::Kind::Member:
				{
					if (expr.first && expr.first->kind == Expr::Kind::Name)
					{
						// Qualified imported global constant: `mod.CONST`.
						const std::string qname = expr.first->text + "." + expr.text;
						const auto        it    = m_model.globals.find(qname);
						if (it != m_model.globals.end() && it->second.declaration
						    && it->second.declaration->value)
						{
							if (!visiting.insert(it->second.declaration).second)
								return std::nullopt;
							const std::string saved_alias = m_current_import_alias;
							for (const auto& iface: m_model.imported_modules)
								if (iface->module_name == it->second.origin_module)
								{
									m_current_import_alias = iface->alias;
									break;
								}
							const bool saved_in_global = m_in_global_extent_eval;
							m_in_global_extent_eval    = true;
							const auto v = EvaluateConstExtentTyped(
								*it->second.declaration->value,
								visiting,
								false
							);
							m_in_global_extent_eval = saved_in_global;
							m_current_import_alias  = saved_alias;
							visiting.erase(it->second.declaration);
							if (!v)
								return std::nullopt;
							std::uint32_t g_width  = v->bit_width;
							bool          g_signed = v->is_signed;
							if (it->second.type.IsConcreteInteger())
							{
								g_width  = it->second.type.bit_width;
								g_signed = it->second.type.is_signed;
							}
							if (!fits_width(v->value, g_width, g_signed))
								return std::nullopt;
							return ConstExtentValue{v->value, g_width, g_signed};
						}
					}
					if (expr.text == "lanes" && expr.first && expr.first->kind == Expr::Kind::Name)
					{
						if (const auto vt = Type::ParseBuiltinVectorTypeName(expr.first->text))
							return ConstExtentValue{vt->array_length, 64, false};
						if (allow_locals && !m_in_global_extent_eval)
							if (const Variable* local = LookupVariable(expr.first->text);
							    local && (local->type.IsVector() || local->type.IsVectorMask()))
								return ConstExtentValue{local->type.array_length, 64, false};
					}
					if (expr.text == "len" && expr.first && expr.first->kind == Expr::Kind::Name)
					{
						if (allow_locals && !m_in_global_extent_eval)
							if (const Variable* local = LookupVariable(expr.first->text);
							    local && local->type.kind == Type::Kind::Array)
								return ConstExtentValue{local->type.array_length, 64, false};
						auto global_array_len =
							[&](const std::string& key) -> std::optional<ConstExtentValue>
						{
							const auto it = m_model.globals.find(key);
							if (it == m_model.globals.end())
								return std::nullopt;
							if (it->second.type.kind == Type::Kind::Array)
								return ConstExtentValue{it->second.type.array_length, 64, false};
							if (it->second.declaration
							    && it->second.declaration->type.kind == TypeSyntax::Kind::Array)
							{
								if (it->second.declaration->type.array_length_expr)
								{
									if (!visiting.insert(it->second.declaration).second)
										return std::nullopt;
									const bool saved_in_global = m_in_global_extent_eval;
									m_in_global_extent_eval    = true;
									const auto v = EvaluateConstExtentTyped(
										*it->second.declaration->type.array_length_expr,
										visiting,
										false
									);
									m_in_global_extent_eval = saved_in_global;
									visiting.erase(it->second.declaration);
									return v ? std::optional<ConstExtentValue>(
												   ConstExtentValue{v->value, 64, false}
											   )
									         : std::nullopt;
								}
								return ConstExtentValue{
									it->second.declaration->type.array_length,
									64,
									false,
								};
							}
							return std::nullopt;
						};
						if (!m_current_import_alias.empty())
							if (auto v = global_array_len(
									m_current_import_alias + "." + expr.first->text
								))
								return v;
						if (auto v = global_array_len(expr.first->text))
							return v;
					}
					return std::nullopt;
				}
			case Expr::Kind::Unary:
				if (expr.text == "+" && expr.first)
					return EvaluateConstExtentTyped(*expr.first, visiting, allow_locals);
				return std::nullopt;
			case Expr::Kind::Binary:
				{
					if (!expr.first || !expr.second)
						return std::nullopt;
					const auto lhs =
						EvaluateConstExtentTyped(*expr.first, visiting, allow_locals);
					const auto rhs =
						EvaluateConstExtentTyped(*expr.second, visiting, allow_locals);
					if (!lhs || !rhs)
						return std::nullopt;
					const std::uint64_t a = lhs->value;
					const std::uint64_t b = rhs->value;
					if (expr.text == "<<" || expr.text == ">>")
					{
						if (rhs->bit_width != 0 && rhs->is_signed)
							return std::nullopt;
						const std::uint32_t lw = lhs->bit_width;
						const bool          ls = lhs->is_signed;
						if (b >= (lw != 0 ? lw : 64u))
							return std::nullopt;
						std::uint64_t res = 0;
						if (expr.text == "<<")
						{
							if (a == 0)
								res = 0;
							else if (b >= 64
							         || a > (std::numeric_limits<std::uint64_t>::max() >> b))
								return std::nullopt;
							else
								res = a << b;
						}
						else
						{
							res = b >= 64 ? std::uint64_t{0} : (a >> b);
						}
						if (!fits_width(res, lw, ls))
							return std::nullopt;
						return ConstExtentValue{res, lw, ls};
					}
					if (lhs->bit_width != 0 && rhs->bit_width != 0
					    && (lhs->bit_width != rhs->bit_width
					        || lhs->is_signed != rhs->is_signed))
						return std::nullopt;
					const std::uint32_t res_w =
						lhs->bit_width != 0 ? lhs->bit_width : rhs->bit_width;
					const bool res_s =
						lhs->bit_width != 0 ? lhs->is_signed : rhs->is_signed;
					if (!fits_width(a, res_w, res_s) || !fits_width(b, res_w, res_s))
						return std::nullopt;
					std::optional<std::uint64_t> res;
					if (expr.text == "+")
					{
						if (b <= std::numeric_limits<std::uint64_t>::max() - a)
							res = a + b;
					}
					else if (expr.text == "-")
					{
						if (a >= b)
							res = a - b;
					}
					else if (expr.text == "*")
					{
						if (a == 0 || b <= std::numeric_limits<std::uint64_t>::max() / a)
							res = a * b;
					}
					else if (expr.text == "/")
					{
						if (b != 0)
							res = a / b;
					}
					else if (expr.text == "%")
					{
						if (b != 0)
							res = a % b;
					}
					else if (expr.text == "&")
						res = a & b;
					else if (expr.text == "|")
						res = a | b;
					else if (expr.text == "^")
						res = a ^ b;
					if (!res || !fits_width(*res, res_w, res_s))
						return std::nullopt;
					return ConstExtentValue{*res, res_w, res_s};
				}
			case Expr::Kind::Call:
				if (expr.first && expr.first->kind == Expr::Kind::Name
				    && expr.arguments.size() == 1 && IsIntegerTypeName(expr.first->text))
				{
					const auto inner =
						EvaluateConstExtentTyped(*expr.arguments[0], visiting, allow_locals);
					if (!inner)
						return std::nullopt;
					std::uint32_t width     = 64;
					bool          is_signed = false;
					if (!parse_int_type_spec(expr.first->text, width, is_signed))
						return std::nullopt;
					if (!fits_width(inner->value, width, is_signed))
						return std::nullopt;
					return ConstExtentValue{inner->value, width, is_signed};
				}
				return std::nullopt;
			case Expr::Kind::Sizeof:
			case Expr::Kind::Alignof:
				if (expr.type_operand)
				{
					const Type t = ResolveType(*expr.type_operand);
					if (const auto layout = ComputeTypeLayout(t, m_model))
						return ConstExtentValue{
							expr.kind == Expr::Kind::Sizeof ? layout->size : layout->align,
							64,
							false,
						};
				}
				return std::nullopt;
			default: return std::nullopt;
		}
	}

	std::optional<std::uint64_t> TypeChecker::EvaluateConstExtent(
		const Expr&                      expr,
		std::unordered_set<const void*>& visiting
	)
	{
		const auto typed = EvaluateConstExtentTyped(expr, visiting);
		return typed ? std::optional<std::uint64_t>(typed->value) : std::nullopt;
	}

	namespace
	{
		Type PropagateSecret(const Type& type)
		{
			if (type.IsError() || type.kind == Type::Kind::Void)
				return type;
			if ((type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray
			     || type.kind == Type::Kind::Slice || type.kind == Type::Kind::Pointer)
			    && type.element)
			{
				Type copy    = type;
				copy.element = std::make_shared<Type>(PropagateSecret(*type.element));
				return copy;
			}
			return type.WithSecret(true);
		}
	}  // namespace

	Type TypeChecker::ResolveType(const TypeSyntax& syntax)
	{
		CheckDepthGuard depth_guard(m_check_depth);
		if (m_check_depth > kMaxCheckNestingDepth)
		{
			if (!m_depth_error_reported)
			{
				m_depth_error_reported = true;
				AddError(
					syntax.span,
					"type nesting depth exceeds compiler limit of "
						+ std::to_string(kMaxCheckNestingDepth)
				);
			}
			return Type::Error();
		}
		auto apply_secret = [&](Type resolved) -> Type
		{
			if (!syntax.is_secret || resolved.IsError())
				return resolved;
			if (resolved.kind == Type::Kind::Void || resolved.IsFloat() || resolved.IsFloatVector()
			    || TypeContainsFloat(resolved))
			{
				AddError(
					syntax.span,
					"`secret` qualifier is not supported on `" + resolved.ToString() + "`",
					"floating-point hardware is not constant-time on subnormals; use integer or "
					"integer-vector `secret` types without floating-point members"
				);
				return Type::Error();
			}
			return PropagateSecret(resolved);
		};
		if (syntax.kind == TypeSyntax::Kind::Array)
		{
			if (!syntax.element)
				return Type::Error();
			Type elem = ResolveType(*syntax.element);
			std::uint64_t len = syntax.array_length;
			if (syntax.array_length_expr)
			{
				std::unordered_set<const void*> visiting;
				const auto const_len = EvaluateConstExtent(*syntax.array_length_expr, visiting);
				if (!const_len)
				{
					AddError(
						syntax.array_length_expr->span,
						"array length must be a compile-time constant non-negative integer",
						"use a literal or `const` integer expression, or declare a local "
						"runtime-sized array"
					);
					return Type::Error();
				}
				len = *const_len;
			}
			if (!elem.IsError())
			{
				if (const auto elem_layout = ComputeTypeLayout(elem, m_model);
				    elem_layout && elem_layout->size != 0
				    && len
				           > static_cast<std::uint64_t>(
								 std::numeric_limits<std::int64_t>::max()
							 )
				                 / elem_layout->size)
				{
					AddError(
						syntax.span,
						"fixed array size overflows address space",
						"reduce the array length so element_size * length fits in `isize`"
					);
					return Type::Error();
				}
			}
			return apply_secret(Type::Array(std::move(elem), len));
		}
		if (syntax.kind == TypeSyntax::Kind::Slice)
		{
			return syntax.element ? Type::Slice(ResolveType(*syntax.element), syntax.is_const)
			                      : Type::Error();
		}
		if (syntax.kind == TypeSyntax::Kind::Pointer)
		{
			return syntax.element ? Type::Pointer(ResolveType(*syntax.element), syntax.is_const)
			                      : Type::Error();
		}
		if (syntax.name == "void" || syntax.name == "c_void")
			return apply_secret(Type::Void());
		if (syntax.name == "bool")
			return apply_secret(Type::Bool());
		if (syntax.name == "usize" || syntax.name == "c_size_t")
			return apply_secret(Type::Integer(64, false, "usize"));
		if (syntax.name == "isize" || syntax.name == "c_ssize_t")
			return apply_secret(Type::Integer(64, true, "isize"));
		if (syntax.name == "c_char" || syntax.name == "c_schar")
			return apply_secret(Type::Integer(8, true, "i8"));
		if (syntax.name == "c_uchar")
			return apply_secret(Type::Integer(8, false, "u8"));
		if (syntax.name == "c_short")
			return apply_secret(Type::Integer(16, true, "i16"));
		if (syntax.name == "c_ushort")
			return apply_secret(Type::Integer(16, false, "u16"));
		if (syntax.name == "c_int")
			return apply_secret(Type::Integer(32, true, "i32"));
		if (syntax.name == "c_uint")
			return apply_secret(Type::Integer(32, false, "u32"));
		if (syntax.name == "c_long" || syntax.name == "c_longlong")
			return apply_secret(Type::Integer(64, true, "i64"));
		if (syntax.name == "c_ulong" || syntax.name == "c_ulonglong")
			return apply_secret(Type::Integer(64, false, "u64"));
		if (const std::uint32_t width = FloatTypeWidth(syntax.name))
			return apply_secret(Type::Float(width));
		if (const auto vec_type = Type::ParseBuiltinVectorTypeName(syntax.name))
			return apply_secret(*vec_type);
		if (syntax.name == "float8")
		{
			AddError(
				syntax.span,
				"`float8` does not identify a floating-point format",
				"8-bit floating point has multiple incompatible encodings; a future type must name "
				"its exponent and significand format explicitly"
			);
			return Type::Error();
		}
		if (IsIntegerTypeName(syntax.name))
		{
			try
			{
				const unsigned long width = std::stoul(syntax.name.substr(1));
				if (width == 0 || width > 65535)
				{
					AddError(syntax.span, "integer width must be between 1 and 65535 bits");
					return Type::Error();
				}
				return apply_secret(Type::Integer(
					static_cast<std::uint32_t>(width),
					syntax.name[0] == 'i',
					syntax.name
				));
			}
			catch (...)
			{
				AddError(syntax.span, "invalid integer type `" + syntax.name + "`");
				return Type::Error();
			}
		}
		if (!m_current_import_alias.empty())
		{
			std::string scoped;
			const std::size_t last_dot = syntax.name.rfind('.');
			if (last_dot == std::string::npos)
			{
				scoped = m_current_import_alias + "." + syntax.name;
			}
			else
			{
				const std::string mod_part  = syntax.name.substr(0, last_dot);
				const std::string type_part = syntax.name.substr(last_dot + 1);
				if (const auto map_it = m_module_canonical_to_alias.find(mod_part);
				    map_it != m_module_canonical_to_alias.end())
					scoped = map_it->second + "." + type_part;
				else if (mod_part == m_current_import_alias)
					scoped = syntax.name;
			}
			if (!scoped.empty())
			{
				if (const auto enumeration = m_model.enums.find(scoped);
				    enumeration != m_model.enums.end())
					return apply_secret(enumeration->second.type);
				if (const auto structure = m_model.structs.find(scoped);
				    structure != m_model.structs.end())
					return apply_secret(structure->second.type);
				if (const auto tagged_union = m_model.unions.find(scoped);
				    tagged_union != m_model.unions.end())
					return apply_secret(tagged_union->second.type);
				if (m_model.type_aliases.count(scoped) != 0)
					return apply_secret(ResolveTypeAlias(scoped));
			}
			AddError(syntax.span, "unknown type `" + syntax.name + "`");
			return Type::Error();
		}
		const auto enumeration = m_model.enums.find(syntax.name);
		if (enumeration != m_model.enums.end())
		{
			return apply_secret(enumeration->second.type);
		}
		const auto structure = m_model.structs.find(syntax.name);
		if (structure != m_model.structs.end())
		{
			return apply_secret(structure->second.type);
		}
		const auto tagged_union = m_model.unions.find(syntax.name);
		if (tagged_union != m_model.unions.end())
		{
			return apply_secret(tagged_union->second.type);
		}
		if (m_model.type_aliases.count(syntax.name) != 0)
		{
			return apply_secret(ResolveTypeAlias(syntax.name));
		}
		AddError(syntax.span, "unknown type `" + syntax.name + "`");
		return Type::Error();
	}

	Type TypeChecker::ResolveTypeAlias(const std::string& key)
	{
		const auto found = m_model.type_aliases.find(key);
		if (found == m_model.type_aliases.end())
			return Type::Error();
		TypeAliasSymbol& sym = found->second;
		if (sym.resolve_state == 2)
			return sym.resolved_type;
		if (sym.resolve_state == 1)
		{
			AddError(
				sym.declaration ? sym.declaration->span : SourceSpan{},
				"cyclic type alias `" + key + "`"
			);
			sym.resolved_type = Type::Error();
			sym.resolve_state = 2;
			return Type::Error();
		}
		sym.resolve_state = 1;
		const std::string saved_alias = m_current_import_alias;
		if (sym.is_imported)
		{
			const std::size_t dot = key.find('.');
			m_current_import_alias = dot != std::string::npos ? key.substr(0, dot) : std::string{};
		}
		else
		{
			m_current_import_alias.clear();
		}
		Type base = sym.declaration ? ResolveType(sym.declaration->base_type) : Type::Error();
		m_current_import_alias = saved_alias;
		if (base.kind == Type::Kind::Void)
		{
			AddError(
				sym.declaration ? sym.declaration->base_type.span : SourceSpan{},
				"`type` alias base type cannot be `void`"
			);
			base = Type::Error();
		}
		else if (base.kind == Type::Kind::DynamicArray)
		{
			AddError(
				sym.declaration ? sym.declaration->base_type.span : SourceSpan{},
				"`type` alias base type cannot be a runtime-sized array"
			);
			base = Type::Error();
		}
		sym.parent_refinement = base.refinement;
		sym.base_type         = base;
		sym.resolved_type     = base;
		if (!base.IsError()
		    && (sym.has_predicate || sym.is_must_use || !sym.parent_refinement.empty()))
		{
			sym.resolved_type.refinement = key;
		}
		sym.resolve_state = 2;
		return sym.resolved_type;
	}

	Type TypeChecker::ResolveLocalType(const Stmt& statement)
	{
		if (!statement.array_extent)
			return ResolveType(statement.type);
		if (statement.type.kind != TypeSyntax::Kind::Array || !statement.type.element)
		{
			AddError(
				statement.type.span,
				"runtime-sized array extent does not describe an outermost array"
			);
			return Type::Error();
		}

		Type element = ResolveType(*statement.type.element);
		if (element.kind == Type::Kind::Void || element.kind == Type::Kind::Slice
		    || element.kind == Type::Kind::DynamicArray)
		{
			AddError(
				statement.type.element->span,
				"runtime-sized array element type must have fixed inline storage",
				"void, slices, and another runtime-sized array cannot be inline elements"
			);
			return Type::Error();
		}

		auto contains_function_call = [&](const auto& self, const Expr* expression) -> bool
		{
			if (expression == nullptr)
				return false;
			if (expression->kind == Expr::Kind::Call && expression->first
			    && expression->first->kind == Expr::Kind::Name
			    && !IsIntegerTypeName(expression->first->text)
			    && !IsFloatTypeName(expression->first->text) && expression->first->text != "float8"
			    && expression->first->text != "bool"
			    && m_model.enums.count(expression->first->text) == 0)
				return true;
			if (self(self, expression->first.get()) || self(self, expression->second.get())
			    || self(self, expression->third.get()))
				return true;
			for (const auto& argument: expression->arguments)
				if (self(self, argument.get()))
					return true;
			return false;
		};
		if (contains_function_call(contains_function_call, statement.array_extent.get()))
			AddError(
				statement.array_extent->span,
				"runtime array extent must be call-free",
				"compute a function result in a scalar local before declaring the array"
			);

		ExpressionInfo extent = CheckExpression(*statement.array_extent);
		if (extent.type.is_secret)
			AddError(
				statement.array_extent->span,
				"cannot allocate runtime array with `secret` length",
				"allocation size leaks through memory usage and timing; use a fixed upper bound "
				"or public length"
			);
		if (extent.type.kind == Type::Kind::UntypedInteger)
		{
			const Type usize_type = Type::Integer(64, false, "usize");
			MakeAssignable(*statement.array_extent, extent, usize_type, "runtime array extent");
		}
		if (extent.type.IsError())
			return Type::Error();
		if (!extent.type.IsConcreteInteger() || extent.type.is_signed)
		{
			AddError(
				statement.array_extent->span,
				"runtime array extent must have an unsigned integer type",
				"got " + extent.type.ToString()
			);
			return Type::Error();
		}
		// If the extent is a compile-time constant integer (e.g. `const usize N = 256; u8[N] buf;`)
		// and there is no fallible heap `else` handler, promote to a fixed stack array with zero
		// `calloc` overhead so C-style `#define N 256; u8 buf[N];` ports stay stack-allocated.
		if (!statement.else_branch)
		{
			std::unordered_set<const void*> visiting;
			if (const auto const_len = EvaluateConstExtent(*statement.array_extent, visiting))
			{
				if (const auto elem_layout = ComputeTypeLayout(element, m_model);
				    elem_layout && elem_layout->size != 0
				    && *const_len
				           > static_cast<std::uint64_t>(
								 std::numeric_limits<std::int64_t>::max()
							 )
				                 / elem_layout->size)
				{
					AddError(
						statement.array_extent->span,
						"fixed array size overflows address space",
						"reduce the array length so element_size * length fits in `isize`"
					);
					return Type::Error();
				}
				return Type::Array(std::move(element), *const_len);
			}
		}
		return Type::DynamicArray(std::move(element));
	}

	void TypeChecker::DeclareTopLevel(
		const Module&      module,
		const std::string& import_alias,
		const std::string& origin_module
	)
	{
		const bool is_imported = !import_alias.empty();
		auto qual = [&](const std::string& raw) -> std::string
		{ return is_imported ? import_alias + "." + raw : raw; };
		std::unordered_set<std::string> names;
		std::unordered_set<const Decl*> duplicate_declarations;
		for (const auto& declaration: module.declarations)
		{
			const std::string* name = nullptr;
			if (declaration->function)
				name = &declaration->function->name;
			else if (declaration->enumeration)
				name = &declaration->enumeration->name;
			else if (declaration->structure)
				name = &declaration->structure->name;
			else if (declaration->tagged_union)
				name = &declaration->tagged_union->name;
			else if (declaration->type_alias)
				name = &declaration->type_alias->name;
			else if (declaration->global)
				name = &declaration->global->name;
			if (name != nullptr && !names.insert(*name).second)
			{
				AddError(declaration->span, "duplicate top-level declaration `" + *name + "`");
				duplicate_declarations.insert(declaration.get());
			}
		}

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Enum || !declaration->enumeration)
			{
				continue;
			}
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const EnumDecl& enumeration = *declaration->enumeration;
			if (IsBuiltinTypeName(enumeration.name))
			{
				AddError(
					enumeration.span,
					"top-level name `" + enumeration.name + "` is reserved as a type name"
				);
				continue;
			}
			if (IsRuntimeReservedName(enumeration.name))
			{
				AddError(
					enumeration.span,
					"top-level name `" + enumeration.name + "` is reserved by the runtime"
				);
				continue;
			}
			const std::string key = qual(enumeration.name);
			if (m_model.enums.count(key) != 0)
			{
				AddError(enumeration.span, "duplicate enum declaration `" + enumeration.name + "`");
				continue;
			}
			Type underlying = ResolveType(enumeration.underlying_type);
			if (!underlying.IsConcreteInteger())
			{
				AddError(
					enumeration.underlying_type.span,
					"enum underlying type must be an integer type"
				);
				underlying = Type::Integer(32, false, "u32");
			}
			EnumSymbol symbol;
			symbol.declaration   = &enumeration;
			symbol.name          = key;
			symbol.type          = Type::Enumeration(key, underlying);
			symbol.is_pub        = enumeration.is_pub || is_imported;
			symbol.is_must_use   = enumeration.is_must_use;
			symbol.is_imported   = is_imported;
			symbol.origin_module = origin_module;
			const std::uint64_t maximum       = IntegerMaximum(underlying);
			std::uint64_t       next          = 0;
			std::int64_t        next_signed   = 0;
			bool                next_is_valid = true;
			const std::int64_t  signed_min    =
				underlying.is_signed && underlying.bit_width > 0
					? (underlying.bit_width >= 64
					       ? std::numeric_limits<std::int64_t>::min()
					       : static_cast<std::int64_t>(
								 std::uint64_t{0}
								 - (std::uint64_t{1} << (underlying.bit_width - 1))
							 ))
					: 0;
			const std::int64_t  signed_max    =
				underlying.is_signed && underlying.bit_width >= 64
					? std::numeric_limits<std::int64_t>::max()
					: static_cast<std::int64_t>(maximum);
			for (const EnumCase& item: enumeration.cases)
			{
				if (item.value)
				{
					const bool is_neg_lit = item.value->kind == Expr::Kind::Unary
					                     && item.value->text == "-" && item.value->first
					                     && item.value->first->kind == Expr::Kind::Integer;
					if (item.value->kind != Expr::Kind::Integer && !is_neg_lit)
						AddError(item.value->span, "enum case value must be an integer literal");
					else if (is_neg_lit && !underlying.is_signed)
					{
						AddError(
							item.value->span,
							"enum case value does not fit " + underlying.ToString()
						);
						next_is_valid = false;
					}
					else
					{
						const Expr& lit_expr = is_neg_lit ? *item.value->first : *item.value;
						if (!lit_expr.integer_literal_valid)
							AddError(
								item.value->span,
								"invalid enum case value",
								ParseIntegerLiteral(lit_expr.text).error
							);
						else
						{
							const std::string_view suffix = lit_expr.IntegerSuffix();
							if (!suffix.empty())
							{
								const Type explicit_type =
									ResolveType(TypeSyntax::Named(suffix, lit_expr.span));
								if (!explicit_type.IsError() && explicit_type != underlying)
									AddError(
										item.value->span,
										"enum case value suffix must match the underlying type",
										"expected " + underlying.ToString() + ", got "
											+ explicit_type.ToString()
									);
							}
							if (underlying.is_signed)
							{
								if (is_neg_lit)
								{
									const std::uint64_t max_neg_mag =
										underlying.bit_width >= 64
											? (std::uint64_t{1} << 63)
											: (std::uint64_t{1} << (underlying.bit_width - 1));
									if (lit_expr.integer_value > max_neg_mag)
									{
										next_is_valid = false;
									}
									else
									{
										next_signed = static_cast<std::int64_t>(
											std::uint64_t{0} - lit_expr.integer_value
										);
										next_is_valid = true;
									}
								}
								else if (lit_expr.integer_value > static_cast<std::uint64_t>(signed_max))
								{
									next_is_valid = false;
								}
								else
								{
									next_signed   = static_cast<std::int64_t>(lit_expr.integer_value);
									next_is_valid = true;
								}
							}
							else
							{
								next          = lit_expr.integer_value;
								next_is_valid = true;
							}
						}
					}
				}
				if (underlying.is_signed)
				{
					if (!next_is_valid || next_signed < signed_min || next_signed > signed_max)
					{
						AddError(item.span, "enum case value does not fit " + underlying.ToString());
						next_signed = signed_max;
					}
					if (!symbol.cases
					         .emplace(item.name, static_cast<std::uint64_t>(next_signed))
					         .second)
						AddError(item.span, "duplicate enum case `" + item.name + "`");
					if (next_signed == signed_max)
						next_is_valid = false;
					else
						++next_signed;
				}
				else
				{
					if (!next_is_valid || next > maximum)
					{
						AddError(item.span, "enum case value does not fit " + underlying.ToString());
						next = maximum;
					}
					if (!symbol.cases.emplace(item.name, next).second)
						AddError(item.span, "duplicate enum case `" + item.name + "`");
					if (next == maximum)
						next_is_valid = false;
					else
						++next;
				}
			}
			m_model.enums.emplace(key, std::move(symbol));
		}

		// Register struct names first so fields may reference structs declared later.
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Struct || !declaration->structure)
				continue;
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const StructDecl& structure = *declaration->structure;
			if (IsBuiltinTypeName(structure.name))
			{
				AddError(
					structure.span,
					"top-level name `" + structure.name + "` is reserved as a type name"
				);
				continue;
			}
			if (IsRuntimeReservedName(structure.name))
			{
				AddError(
					structure.span,
					"top-level name `" + structure.name + "` is reserved by the runtime"
				);
				continue;
			}
			const std::string key = qual(structure.name);
			StructSymbol      symbol;
			symbol.declaration    = &structure;
			symbol.name           = key;
			symbol.type           = Type::Structure(key);
			symbol.has_invariants = !structure.invariants.empty();
			symbol.is_consume     = structure.is_consume;
			symbol.is_opaque      = structure.is_opaque;
			symbol.is_pub         = structure.is_pub || is_imported;
			symbol.is_must_use    = structure.is_must_use;
			symbol.is_imported    = is_imported;
			symbol.origin_module  = origin_module;
			if (!m_model.structs.emplace(key, std::move(symbol)).second)
				AddError(structure.span, "duplicate struct declaration `" + structure.name + "`");
		}

		// Register union names first so structs and unions may reference each other in any order.
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Union || !declaration->tagged_union)
				continue;
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const UnionDecl& tagged_union = *declaration->tagged_union;
			if (IsBuiltinTypeName(tagged_union.name))
			{
				AddError(
					tagged_union.span,
					"top-level name `" + tagged_union.name + "` is reserved as a type name"
				);
				continue;
			}
			if (IsRuntimeReservedName(tagged_union.name))
			{
				AddError(
					tagged_union.span,
					"top-level name `" + tagged_union.name + "` is reserved by the runtime"
				);
				continue;
			}
			const std::string key = qual(tagged_union.name);
			UnionSymbol       symbol;
			symbol.declaration   = &tagged_union;
			symbol.name          = key;
			symbol.type          = Type::TaggedUnion(key);
			symbol.is_pub        = tagged_union.is_pub || is_imported;
			symbol.is_must_use   = tagged_union.is_must_use;
			symbol.is_imported   = is_imported;
			symbol.origin_module = origin_module;
			if (!m_model.unions.emplace(key, std::move(symbol)).second)
				AddError(
					tagged_union.span,
					"duplicate union declaration `" + tagged_union.name + "`"
				);
		}

		// Pre-register global `const` declarations before resolving type aliases, struct
		// fields, and union variants so named `const` extents (e.g. `const usize N = 32;
		// struct Ring { u8[N] buf; }`) resolve in any declaration order.
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Global || !declaration->global)
				continue;
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const GlobalDecl& global = *declaration->global;
			if (IsBuiltinTypeName(global.name))
			{
				AddError(
					global.span,
					"top-level name `" + global.name + "` is reserved as a type name"
				);
				continue;
			}
			if (IsRuntimeReservedName(global.name))
			{
				AddError(
					global.span,
					"top-level name `" + global.name + "` is reserved by the runtime"
				);
				continue;
			}
			const std::string key = qual(global.name);
			GlobalSymbol      symbol;
			symbol.declaration   = &global;
			symbol.name          = global.name;
			symbol.symbol        = &global;
			symbol.is_pub        = global.is_pub || is_imported;
			symbol.is_imported   = is_imported;
			symbol.origin_module = origin_module;
			symbol.link_name     = symbol.is_pub ? MangleModuleSymbol(origin_module, global.name)
			                                     : global.name;
			if (!m_model.globals.emplace(key, std::move(symbol)).second)
			{
				AddError(global.span, "duplicate global declaration `" + global.name + "`");
			}
		}

		// Register type aliases and refinement types before resolving struct/union/function types.
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::TypeAlias || !declaration->type_alias)
				continue;
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const TypeAliasDecl& alias = *declaration->type_alias;
			if (IsBuiltinTypeName(alias.name))
			{
				AddError(
					alias.span,
					"top-level name `" + alias.name + "` is reserved as a type name"
				);
				continue;
			}
			if (IsRuntimeReservedName(alias.name))
			{
				AddError(
					alias.span,
					"top-level name `" + alias.name + "` is reserved by the runtime"
				);
				continue;
			}
			const std::string key = qual(alias.name);
			TypeAliasSymbol   symbol;
			symbol.declaration   = &alias;
			symbol.name          = key;
			symbol.has_predicate = alias.predicate != nullptr;
			symbol.is_must_use   = alias.is_must_use;
			symbol.is_pub        = alias.is_pub || is_imported;
			symbol.is_imported   = is_imported;
			symbol.origin_module = origin_module;
			if (!m_model.type_aliases.emplace(key, std::move(symbol)).second)
				AddError(alias.span, "duplicate type declaration `" + alias.name + "`");
		}
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::TypeAlias || !declaration->type_alias)
				continue;
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			ResolveTypeAlias(qual(declaration->type_alias->name));
		}

		// Resolve struct fields and union variants.
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Struct || !declaration->structure)
				continue;
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const StructDecl& structure = *declaration->structure;
			auto              found     = m_model.structs.find(qual(structure.name));
			if (found == m_model.structs.end())
				continue;
			StructSymbol& symbol = found->second;
			if (structure.is_opaque)
				continue;
			if (structure.fields.empty())
				AddError(
					structure.span,
					"struct `" + structure.name + "` must declare at least one field"
				);
			for (const StructField& field: structure.fields)
			{
				Type field_type = ResolveType(field.type);
				if (field_type.kind == Type::Kind::Void)
					AddError(field.type.span, "struct field type cannot be void");
				else if (field_type.kind == Type::Kind::DynamicArray)
					AddError(
						field.type.span,
						"struct field must have fixed inline storage",
						"runtime-sized arrays cannot be struct fields; use a slice `T[]`"
					);
				const std::uint32_t field_index =
					static_cast<std::uint32_t>(symbol.fields.size());
				if (!symbol.field_indices.emplace(field.name, field_index).second)
					AddError(
						field.name_span,
						"duplicate field `" + field.name + "` in struct `" + structure.name + "`"
					);
				symbol.fields.push_back(
					StructFieldSymbol{field.name, std::move(field_type), field_index, 0, field.is_const}
				);
			}
		}

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Union || !declaration->tagged_union)
				continue;
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const UnionDecl& tagged_union = *declaration->tagged_union;
			auto             found        = m_model.unions.find(qual(tagged_union.name));
			if (found == m_model.unions.end())
				continue;
			UnionSymbol& symbol = found->second;
			if (tagged_union.variants.empty())
				AddError(
					tagged_union.span,
					"union `" + tagged_union.name + "` must declare at least one variant"
				);
			for (const UnionVariant& variant: tagged_union.variants)
			{
				Type variant_type = ResolveType(variant.type);
				if (variant_type.kind == Type::Kind::DynamicArray)
					AddError(
						variant.type.span,
						"union variant must have fixed inline storage",
						"runtime-sized arrays cannot be union variants; use a slice `T[]`"
					);
				const std::uint32_t tag = static_cast<std::uint32_t>(symbol.variants.size());
				if (!symbol.variant_indices.emplace(variant.name, tag).second)
					AddError(
						variant.name_span,
						"duplicate variant `" + variant.name + "` in union `" + tagged_union.name
							+ "`"
					);
				symbol.variants.push_back(
					UnionVariantSymbol{variant.name, std::move(variant_type), tag}
				);
			}
			symbol.tag_bit_width =
				symbol.variants.size() <= 256u ? 8u : symbol.variants.size() <= 65536u ? 16u : 32u;
		}

		// Detect recursive value structs/unions and compute C LP64 layouts + transitive invariants.
		{
			std::unordered_map<std::string, std::uint8_t> state;
			auto align_up = [](std::uint64_t value, std::uint64_t alignment)
				-> std::optional<std::uint64_t>
			{
				if (alignment == 0)
					return std::nullopt;
				const std::uint64_t rem = value % alignment;
				if (rem == 0)
					return value;
				const std::uint64_t pad = alignment - rem;
				if (value > std::numeric_limits<std::uint64_t>::max() - pad)
					return std::nullopt;
				return value + pad;
			};
			auto compute_aggregate = [&](const auto& self, const std::string& name) -> bool
			{
				const std::uint8_t current = state[name];
				const auto         s_it    = m_model.structs.find(name);
				const auto         u_it    = m_model.unions.find(name);
				if (current == 2)
				{
					if (s_it != m_model.structs.end())
						return s_it->second.layout_valid;
					if (u_it != m_model.unions.end())
						return u_it->second.layout_valid;
					return false;
				}
				if (current == 1)
				{
					const SourceSpan span =
						s_it != m_model.structs.end() && s_it->second.declaration
							? s_it->second.declaration->span
						: u_it != m_model.unions.end() && u_it->second.declaration
							? u_it->second.declaration->span
							: SourceSpan{};
					AddError(
						span,
						std::string(s_it != m_model.structs.end() ? "recursive struct type `"
						                                          : "recursive union type `")
							+ name + "` has infinite size"
					);
					return false;
				}
				state[name] = 1;
				bool contains_invariant = false;
				bool contains_consume   = false;
				bool contains_secret    = false;
				auto check_nested_type  = [&](const auto& check_self, const Type& type) -> bool
				{
					if (type.is_secret)
						contains_secret = true;
					if (TypeHasRefinementPredicate(type))
						contains_invariant = true;
					if (type.kind == Type::Kind::Struct)
					{
						auto nested = m_model.structs.find(type.name);
						if (nested == m_model.structs.end() || nested->second.is_opaque
						    || !self(self, type.name))
							return false;
						contains_invariant =
							contains_invariant || nested->second.contains_invariants;
						contains_consume = contains_consume || nested->second.is_consume;
						contains_secret  = contains_secret || nested->second.contains_secret;
						return true;
					}
					if (type.kind == Type::Kind::Union)
					{
						auto nested = m_model.unions.find(type.name);
						if (nested == m_model.unions.end() || !self(self, type.name))
							return false;
						contains_invariant =
							contains_invariant || nested->second.contains_invariants;
						contains_consume = contains_consume || nested->second.contains_consume;
						contains_secret  = contains_secret || nested->second.contains_secret;
						return true;
					}
					if (type.kind == Type::Kind::Array && type.element)
						return check_self(check_self, *type.element);
					if ((type.kind == Type::Kind::Slice || type.kind == Type::Kind::Pointer)
					    && type.element && type.element->is_secret)
						contains_secret = true;
					return !type.IsError() && type.kind != Type::Kind::Void
					    && type.kind != Type::Kind::DynamicArray;
				};

				if (s_it != m_model.structs.end())
				{
					StructSymbol& symbol = s_it->second;
					if (symbol.is_opaque)
					{
						state[name] = 2;
						return false;
					}
					contains_invariant   = symbol.has_invariants;
					std::uint64_t offset    = 0;
					std::uint64_t max_align = 1;
					bool          valid     = !symbol.fields.empty();
					for (std::size_t fi = 0; fi < symbol.fields.size(); ++fi)
					{
						StructFieldSymbol& field = symbol.fields[fi];
						const bool prev_consume  = contains_consume;
						contains_consume         = false;
						if (!check_nested_type(check_nested_type, field.type))
						{
							contains_consume = prev_consume;
							valid            = false;
							continue;
						}
						if (contains_consume)
						{
							const SourceSpan field_span =
								symbol.declaration && fi < symbol.declaration->fields.size()
									? symbol.declaration->fields[fi].type.span
									: SourceSpan{};
							AddError(
								field_span,
								"struct field `" + field.name
									+ "` cannot have linear `consume` type",
								"wrap linear handles in a tagged `union` or manage them directly"
							);
							valid = false;
						}
						contains_consume = prev_consume;
						const auto layout = ComputeTypeLayout(field.type, m_model);
						if (!layout || layout->align == 0)
						{
							valid = false;
							continue;
						}
						const auto aligned_offset = align_up(offset, layout->align);
						if (!aligned_offset)
						{
							valid = false;
							continue;
						}
						offset       = *aligned_offset;
						field.offset = offset;
						if (offset > std::numeric_limits<std::uint64_t>::max() - layout->size)
						{
							valid = false;
							continue;
						}
						offset += layout->size;
						if (layout->align > max_align)
							max_align = layout->align;
					}
					if (valid)
					{
						const auto total = align_up(offset, max_align);
						if (!total
						    || *total > static_cast<std::uint64_t>(
								            std::numeric_limits<std::int64_t>::max()
							            ))
						{
							valid = false;
							if (!symbol.is_imported && symbol.declaration)
								AddError(
									symbol.declaration->span,
									"struct `" + symbol.name + "` size overflows address space",
									"reduce field sizes so total struct size fits in `isize`"
								);
						}
						else
							offset = *total;
					}
					symbol.size                = valid ? offset : 0;
					symbol.align               = valid ? max_align : 1;
					symbol.layout_valid        = valid;
					symbol.contains_invariants = contains_invariant;
					symbol.contains_secret     = contains_secret;
					state[name]                = 2;
					return valid;
				}
				if (u_it != m_model.unions.end())
				{
					UnionSymbol&        symbol    = u_it->second;
					const std::uint64_t tag_bytes = symbol.tag_bit_width / 8u;
					std::uint64_t       payload_size  = 0;
					std::uint64_t       payload_align = 1;
					bool                valid         = !symbol.variants.empty();
					for (const UnionVariantSymbol& variant: symbol.variants)
					{
						if (variant.type.kind == Type::Kind::Void)
							continue;
						if (!check_nested_type(check_nested_type, variant.type))
						{
							valid = false;
							continue;
						}
						const auto layout = ComputeTypeLayout(variant.type, m_model);
						if (!layout || layout->align == 0)
						{
							valid = false;
							continue;
						}
						if (layout->size > payload_size)
							payload_size = layout->size;
						if (layout->align > payload_align)
							payload_align = layout->align;
					}
					std::uint64_t total_size     = 0;
					std::uint64_t total_align    = std::max(tag_bytes, payload_align);
					std::uint64_t payload_offset = tag_bytes;
					if (valid)
					{
						if (payload_size == 0)
						{
							total_size  = tag_bytes;
							total_align = tag_bytes;
						}
						else
						{
							const auto p_off = align_up(tag_bytes, payload_align);
							const auto p_sz  = align_up(payload_size, payload_align);
							if (!p_off || !p_sz
							    || *p_off > std::numeric_limits<std::uint64_t>::max() - *p_sz)
								valid = false;
							else
							{
								payload_offset   = *p_off;
								payload_size     = *p_sz;
								const auto total = align_up(payload_offset + payload_size, total_align);
								if (!total
								    || *total > static_cast<std::uint64_t>(
										            std::numeric_limits<std::int64_t>::max()
									            ))
								{
									valid = false;
									if (!symbol.is_imported && symbol.declaration)
										AddError(
											symbol.declaration->span,
											"union `" + symbol.name
												+ "` size overflows address space",
											"reduce variant sizes so total union size fits in `isize`"
										);
								}
								else
									total_size = *total;
							}
						}
					}
					symbol.payload_size        = valid ? payload_size : 0;
					symbol.payload_align       = valid ? payload_align : 1;
					symbol.payload_offset      = valid ? payload_offset : 0;
					symbol.size                = valid ? total_size : 0;
					symbol.align               = valid ? total_align : 1;
					symbol.layout_valid        = valid;
					symbol.contains_invariants = contains_invariant;
					symbol.contains_consume    = contains_consume;
					symbol.contains_secret     = contains_secret;
					state[name]                = 2;
					return valid;
				}
				state[name] = 2;
				return false;
			};
			for (const auto& declaration: module.declarations)
			{
				if (declaration->kind == Decl::Kind::Struct && declaration->structure)
					compute_aggregate(compute_aggregate, qual(declaration->structure->name));
				else if (declaration->kind == Decl::Kind::Union && declaration->tagged_union)
					compute_aggregate(compute_aggregate, qual(declaration->tagged_union->name));
			}
		}

		for (const auto& declaration: module.declarations)
		{
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			if (declaration->kind == Decl::Kind::Global && declaration->global)
			{
				const GlobalDecl& global = *declaration->global;
				const std::string key    = qual(global.name);
				auto              found  = m_model.globals.find(key);
				if (found == m_model.globals.end() || found->second.declaration != &global)
					continue;
				GlobalSymbol& symbol = found->second;
				symbol.type          = ResolveType(global.type);
				if (TypeContainsSlice(symbol.type))
					AddError(
						global.type.span,
						"global constants cannot contain slices",
						"declare a fixed array `const T[N]` and view it as a slice at use sites"
					);
				if (TypeContainsConsume(symbol.type))
					AddError(
						global.type.span,
						"global constants cannot have linear `consume` type",
						"linear handles must be created and consumed within function scopes"
					);
			}
			else if (declaration->kind == Decl::Kind::Function && declaration->function)
			{
				const FunctionDecl& function = *declaration->function;
				if (IsBuiltinTypeName(function.name))
				{
					AddError(
						function.span,
						"top-level name `" + function.name + "` is reserved as a type name"
					);
					continue;
				}
				if (IsRuntimeReservedName(function.name))
				{
					AddError(
						function.span,
						"top-level name `" + function.name + "` is reserved by the runtime"
					);
					continue;
				}
				const std::string key = qual(function.name);
				FunctionSymbol    symbol;
				symbol.declaration   = &function;
				symbol.name          = function.name;
				symbol.return_type   = ResolveType(function.return_type);
				symbol.result_symbol = &function.return_type;
				symbol.is_pub        = function.is_pub || is_imported;
				symbol.is_imported   = is_imported;
				symbol.origin_module = origin_module;
				if (symbol.return_type.kind == Type::Kind::Array)
					AddError(
						function.return_type.span,
						"by-value array return types are not part of the native ABI",
						"return a slice, struct, union, or scalar, or write through a slice/out "
						"parameter"
					);
				if (function.is_extern && TypeContainsInvariants(symbol.return_type))
					AddError(
						function.return_type.span,
						"extern function cannot return a struct with invariants",
						"foreign code cannot be proved to establish Rhenium struct invariants"
					);
				else if (function.is_extern && TypeContainsSlice(symbol.return_type))
					AddError(
						function.return_type.span,
						"extern function cannot return a slice or aggregate containing slices",
						"foreign code cannot be proved to establish Rhenium slice lifetimes"
					);
				else if (function.is_extern && TypeContainsConsume(symbol.return_type))
					AddError(
						function.return_type.span,
						"extern function cannot return a linear `consume` type",
						"wrap foreign resources in a Rhenium helper returning a `consume struct`"
					);
				if (symbol.return_type.kind == Type::Kind::Struct)
				{
					const auto sit = m_model.structs.find(symbol.return_type.name);
					if (sit != m_model.structs.end() && sit->second.is_opaque)
						AddError(
							function.return_type.span,
							"opaque foreign struct `" + symbol.return_type.name
								+ "` cannot be returned by value",
							"return a pointer `" + symbol.return_type.name + "*` instead"
						);
				}
				symbol.is_extern       = function.is_extern;
				symbol.is_unsafe       = function.is_unsafe;
				symbol.is_spec         = function.is_spec;
				symbol.is_lemma        = function.is_lemma;
				symbol.export_linkage  = function.export_linkage;
				if (!function.target_features.empty())
				{
					std::string feat_error;
					if (!ValidateTargetFeatureList(function.target_features, feat_error))
						AddError(function.span, feat_error);
					else
					{
						std::unordered_set<std::string> seen;
						for (const std::string& feat: function.target_features)
							if (seen.insert(feat).second)
								symbol.target_features.push_back(feat);
					}
					if (function.name == "main" && !is_imported)
						AddError(
							function.span,
							"`main` cannot declare `target_feature(...)`",
							"dispatch into a `target_feature(...)` helper after checking "
							"`cpu_has(...)`"
						);
				}
				if (function.is_spec && symbol.return_type.kind == Type::Kind::Void)
					AddError(
						function.return_type.span,
						"`spec` function cannot have `void` return type",
						"use `lemma` for ghost proof procedures without a return value"
					);
				if (function.is_must_use && symbol.return_type.kind == Type::Kind::Void)
					AddError(
						function.return_type.span,
						"`must_use` cannot be applied to a `void` function"
					);
				symbol.is_must_use = function.is_must_use;
				for (const Parameter& parameter: function.parameters)
				{
					Type type = ResolveType(parameter.type);
					if (type.kind == Type::Kind::Void)
						AddError(parameter.span, "parameter type cannot be void");
					if (type.kind == Type::Kind::Struct)
					{
						const auto sit = m_model.structs.find(type.name);
						if (sit != m_model.structs.end() && sit->second.is_opaque)
							AddError(
								parameter.type.span,
								"opaque foreign struct `" + type.name
									+ "` cannot be passed by value",
								"pass a pointer `" + type.name + "*` or `const " + type.name
									+ "*` instead"
							);
					}
					if (type.kind == Type::Kind::Array)
						AddError(
							parameter.span,
							"by-value array parameters are not part of the native ABI",
							"use `const T[]` or `T[]`; arrays convert to compatible slices at calls"
						);
					if (parameter.noalias && type.kind != Type::Kind::Slice
					    && type.kind != Type::Kind::Pointer)
					{
						AddError(parameter.span, "`noalias` requires a slice or pointer parameter");
					}
					if (parameter.out && type.kind != Type::Kind::Integer
					    && type.kind != Type::Kind::Float && type.kind != Type::Kind::Bool
					    && type.kind != Type::Kind::Enum && type.kind != Type::Kind::Pointer
					    && type.kind != Type::Kind::Struct && type.kind != Type::Kind::Union
					    && type.kind != Type::Kind::Slice && type.kind != Type::Kind::Vector
					    && type.kind != Type::Kind::VectorMask)
					{
						AddError(
							parameter.span,
							"`out` currently requires a scalar, vector, mask, slice, struct, "
							"union, or raw-pointer type",
							"array out-parameter ABI lowering is not implemented"
						);
					}
					if (parameter.is_consume && !TypeContainsConsume(type))
						AddError(
							parameter.span,
							"`consume` parameter qualifier requires a linear `consume` struct or "
							"union type"
						);
					if (parameter.is_consume && (parameter.out || parameter.noalias))
						AddError(
							parameter.span,
							"`consume` cannot be combined with `out` or `noalias`"
						);
					if (parameter.out && TypeContainsConsume(type))
						AddError(
							parameter.span,
							"`out` parameters cannot have linear `consume` type",
							"return the linear handle or a tagged union instead"
						);
					if (function.is_extern && parameter.out
					    && (TypeContainsInvariants(type) || TypeContainsSlice(type)))
						AddError(
							parameter.span,
							"extern function `out` parameter cannot write a slice or struct with "
							"invariants",
							"foreign code cannot be proved to establish Rhenium lifetimes or "
							"invariants"
						);
					if (function.is_extern)
					{
						std::unordered_set<std::string> visited_extern_types;
						auto has_mutable_invariant_view = [&](const auto& self, const Type& t) -> bool
						{
							if ((t.kind == Type::Kind::Slice || t.kind == Type::Kind::Pointer)
							    && t.element)
							{
								if (!t.is_const
								    && (TypeContainsInvariants(*t.element)
								        || TypeContainsRefinementPredicate(*t.element)))
									return true;
								return self(self, *t.element);
							}
							if ((t.kind == Type::Kind::Array || t.kind == Type::Kind::DynamicArray)
							    && t.element)
								return self(self, *t.element);
							if (t.kind == Type::Kind::Struct)
							{
								if (!visited_extern_types.insert("S:" + t.name).second)
									return false;
								const auto fit = m_model.structs.find(t.name);
								if (fit == m_model.structs.end())
									return false;
								for (const StructFieldSymbol& f: fit->second.fields)
									if (self(self, f.type))
										return true;
								return false;
							}
							if (t.kind == Type::Kind::Union)
							{
								if (!visited_extern_types.insert("U:" + t.name).second)
									return false;
								const auto uit = m_model.unions.find(t.name);
								if (uit == m_model.unions.end())
									return false;
								for (const UnionVariantSymbol& v: uit->second.variants)
									if (self(self, v.type))
										return true;
								return false;
							}
							return false;
						};
						if (has_mutable_invariant_view(has_mutable_invariant_view, type))
							AddError(
								parameter.span,
								"extern function cannot accept a mutable slice or pointer to a "
								"refined or invariant-bearing type",
								"pass an unrefined buffer to foreign code and validate into a "
								"refined type"
							);
					}
					if ((function.is_spec || function.is_lemma)
					    && (parameter.out || parameter.is_consume
					        || ((type.kind == Type::Kind::Slice || type.kind == Type::Kind::Pointer)
					            && !type.is_const)))
						AddError(
							parameter.span,
							std::string(function.is_spec ? "`spec`" : "`lemma`")
								+ " parameters must be pure and read-only",
							"remove `out`/`consume` or use `const` slice elements"
						);
					symbol.parameters.push_back(
						ParameterSymbol{
							parameter.name,
							std::move(type),
							&parameter,
							parameter.noalias,
							parameter.out,
							parameter.is_consume,
							parameter.type.is_const,
							parameter.out_fields_known,
							parameter.out_written_field_mask
						}
					);
				}
				if (function.export_linkage != ExportLinkage::None)
				{
					if (TypeContainsSecret(symbol.return_type))
						AddError(
							function.return_type.span,
							"exported C/C++ function cannot return a `secret` value directly",
							"call `declassify(...)` explicitly before crossing the FFI boundary"
						);
					if (function.is_extern)
						AddError(
							function.span,
							"a function cannot be both `export` and `extern`",
							"export defines a foreign symbol; extern declares one supplied "
						    "elsewhere"
						);
					if (!is_imported && !function.body)
						AddError(
							function.span,
							"an exported function must have a body",
							"use `extern` for a foreign function supplied by another object"
						);
					if (!IsForeignIdentifier(function.name))
						AddError(
							function.name_span,
							"exported function name is not a valid C/C++ identifier",
							"rename `" + function.name + "` at the foreign ABI boundary"
						);
					if (function.name == "main")
					{
						if (function.export_linkage == ExportLinkage::Cxx && module.name.empty())
							AddError(
								function.name_span,
								"global `main` cannot be exported with C++ linkage",
								"declare `main` inside a named module namespace or omit `export c++`"
							);
						else if (function.export_linkage == ExportLinkage::C
						         && (symbol.return_type.kind != Type::Kind::Integer
						             || !symbol.return_type.is_signed
						             || symbol.return_type.bit_width != 32))
							AddError(
								function.return_type.span,
								"exported C `main` must return `i32`",
								"hosted C/C++ entry points require an `int` (`i32`) return type"
							);
					}
					if (ForeignParameterCount(symbol) > 127)
						AddError(
							function.span,
							"exported signature exceeds 127 flattened ABI parameters",
							"each slice contributes its pointer and length"
						);
					if (function.export_linkage == ExportLinkage::Cxx)
					{
						std::string invalid_component;
						if (ModuleHasForeignKeywords(module.name, invalid_component))
							AddError(
								function.span,
								"module component `" + invalid_component
									+ "` is not a valid C++ namespace name"
							);
						if (!module.name.empty())
						{
							const std::size_t dot   = module.name.find('.');
							const std::string outer =
								dot == std::string::npos ? module.name : module.name.substr(0, dot);
							if (outer == "std")
								AddError(
									function.span,
									"C++ exports cannot use reserved top-level namespace `std`",
									"rename the module to a non-reserved namespace"
								);
						}
						if (ModuleComponentCount(module.name) > 32)
							AddError(
								function.span,
								"C++ export module nesting exceeds 32 components"
							);
					}
					std::string reason;
					if (!IsForeignABIType(
							symbol.return_type,
							true,
							false,
							function.export_linkage,
							reason,
							&m_model,
							false
						))
						AddError(
							function.return_type.span,
							"exported result type has no supported foreign ABI representation",
							reason
						);
					std::string invalid_enum;
					if (function.export_linkage == ExportLinkage::Cxx
					    && HasForeignEnumName(symbol.return_type, invalid_enum))
						AddError(
							function.return_type.span,
							"enum `" + invalid_enum + "` is not a valid C++ type name"
						);
					if (function.export_linkage == ExportLinkage::Cxx
					    && HasForeignEnumCase(symbol.return_type, m_model, invalid_enum))
						AddError(
							function.return_type.span,
							"enum case `" + invalid_enum + "` is not a valid C++ enumerator name"
						);
					for (std::size_t index = 0; index < symbol.parameters.size(); ++index)
					{
						const ParameterSymbol& parameter = symbol.parameters[index];
						const bool             behind_ptr =
							parameter.out
							|| (parameter.is_const && parameter.type.kind == Type::Kind::Struct);
						reason.clear();
						if (!IsForeignABIType(
								parameter.type,
								false,
								!parameter.out,
								function.export_linkage,
								reason,
								&m_model,
								behind_ptr
							))
							AddError(
								function.parameters[index].type.span,
								"exported parameter type has no supported foreign ABI "
							    "representation",
								reason
							);
						if (function.export_linkage == ExportLinkage::Cxx
						    && HasForeignEnumName(parameter.type, invalid_enum))
							AddError(
								function.parameters[index].type.span,
								"enum `" + invalid_enum + "` is not a valid C++ type name"
							);
						if (function.export_linkage == ExportLinkage::Cxx
						    && HasForeignEnumCase(parameter.type, m_model, invalid_enum))
							AddError(
								function.parameters[index].type.span,
								"enum case `" + invalid_enum
									+ "` is not a valid C++ enumerator name"
							);
					}
				}
				if (function.export_linkage != ExportLinkage::None)
					symbol.link_name = ForeignSymbolName(origin_module, symbol, {}, &m_model);
				else if (symbol.is_pub && function.name != "main" && !function.is_spec
				         && !function.is_lemma && !function.is_extern)
					symbol.link_name = MangleModuleSymbol(origin_module, function.name);
				else
					symbol.link_name = function.name;
				if (!m_model.functions.emplace(key, std::move(symbol)).second)
				{
					AddError(
						function.span,
						"duplicate function declaration `" + function.name + "`"
					);
				}
			}
		}

		// Detect foreign C/C++ struct name collisions across local and imported structs
		// reachable from exported signatures (e.g. a local struct literally named
		// `rhn_3foo3Bar` colliding with imported `foo.Bar`, or colliding with a local enum
		// or exported function name).
		if (!is_imported)
		{
			std::unordered_map<std::string, std::string> cname_to_origin_key;
			std::unordered_set<std::string>              visited_keys;
			auto walk = [&](auto&& self, const Type& ty, SourceSpan span) -> void
			{
				if (ty.kind == Type::Kind::Struct && visited_keys.insert(ty.name).second)
				{
					const std::string cname = ForeignStructName(ty.name, &m_model);
					const auto        sit   = m_model.structs.find(ty.name);
					const std::string canon_id =
						(sit != m_model.structs.end() && sit->second.is_imported)
							? (sit->second.origin_module + "::"
							   + (sit->second.declaration ? sit->second.declaration->name
							                              : ty.name))
							: ("<local>::" + ty.name);
					auto [it, inserted] = cname_to_origin_key.emplace(cname, canon_id);
					if (!inserted && it->second != canon_id)
						AddError(
							span,
							"exported struct `" + ty.name + "` maps to foreign C/C++ name `"
								+ cname + "`, which collides with another exported struct"
						);
					if (const auto eit = m_model.enums.find(cname);
					    eit != m_model.enums.end() && !eit->second.is_imported)
						AddError(
							span,
							"exported struct `" + ty.name + "` maps to foreign C/C++ name `"
								+ cname + "`, which collides with enum `" + cname + "`"
						);
					if (const auto fit = m_model.functions.find(cname);
					    fit != m_model.functions.end() && !fit->second.is_imported
					    && fit->second.export_linkage != ExportLinkage::None)
						AddError(
							span,
							"exported struct `" + ty.name + "` maps to foreign C/C++ name `"
								+ cname + "`, which collides with exported function `" + cname
								+ "`"
						);
					if (sit != m_model.structs.end())
						for (const StructFieldSymbol& f: sit->second.fields)
							self(self, f.type, span);
				}
				if (ty.element)
					self(self, *ty.element, span);
			};
			for (const auto& [fname, fsym]: m_model.functions)
			{
				(void)fname;
				if (fsym.is_imported || fsym.export_linkage == ExportLinkage::None
				    || !fsym.declaration)
					continue;
				walk(walk, fsym.return_type, fsym.declaration->return_type.span);
				for (std::size_t pi = 0; pi < fsym.parameters.size(); ++pi)
					walk(walk, fsym.parameters[pi].type, fsym.declaration->parameters[pi].span);
			}
		}

		// A06: If a module exports both C and C++ symbols and has a named outer C++
		// namespace, diagnose collisions between that namespace and global C functions
		// or C-exported typedefs.
		if (!is_imported && !module.name.empty())
		{
			const std::size_t dot   = module.name.find('.');
			const std::string outer =
				dot == std::string::npos ? module.name : module.name.substr(0, dot);
			bool has_cxx_export = false;
			bool has_c_export   = false;
			for (const auto& declaration: module.declarations)
				if (declaration->kind == Decl::Kind::Function && declaration->function)
				{
					if (declaration->function->export_linkage == ExportLinkage::Cxx)
						has_cxx_export = true;
					else if (declaration->function->export_linkage == ExportLinkage::C)
						has_c_export = true;
				}
			if (has_cxx_export && has_c_export)
			{
				for (const auto& declaration: module.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function
					    || declaration->function->export_linkage != ExportLinkage::C)
						continue;
					if (declaration->function->name == outer)
						AddError(
							declaration->function->name_span,
							"exported C function `" + outer
								+ "` collides with outer C++ module namespace `" + outer + "`",
							"rename the C export or the module namespace"
						);
				}
				std::unordered_set<std::string> c_structs;
				std::unordered_set<std::string> seen_struct_keys;
				auto                            collect_c_structs =
					[&](auto&& self, const Type& ty) -> void
				{
					if (ty.kind == Type::Kind::Struct && seen_struct_keys.insert(ty.name).second)
					{
						c_structs.insert(ForeignStructName(ty.name, &m_model));
						if (const auto sit = m_model.structs.find(ty.name);
						    sit != m_model.structs.end())
							for (const StructFieldSymbol& f: sit->second.fields)
								self(self, f.type);
					}
					if (ty.element)
						self(self, *ty.element);
				};
				for (const auto& [fname, fsym]: m_model.functions)
				{
					(void)fname;
					if (fsym.is_imported || fsym.export_linkage != ExportLinkage::C)
						continue;
					collect_c_structs(collect_c_structs, fsym.return_type);
					for (const ParameterSymbol& p: fsym.parameters)
						collect_c_structs(collect_c_structs, p.type);
				}
				if (c_structs.count(outer) != 0)
				{
					const auto sit = m_model.structs.find(outer);
					AddError(
						sit != m_model.structs.end() && sit->second.declaration
							? sit->second.declaration->name_span
							: module.span,
						"exported C struct `" + outer
							+ "` collides with outer C++ module namespace `" + outer + "`",
						"rename the struct or the module namespace"
					);
				}
			}
		}

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Function || !declaration->function)
				continue;
			const FunctionDecl& function = *declaration->function;
			const auto          found    = m_model.functions.find(qual(function.name));
			if (found == m_model.functions.end() || found->second.declaration != &function)
				continue;
			FunctionSymbol& sym = found->second;
			sym.has_modifies    = function.has_modifies;
			sym.has_reads       = function.has_reads;
			sym.has_decreases   = function.decreases != nullptr;
			sym.modifies_params.assign(sym.parameters.size(), 0);
			if (!function.has_modifies)
			{
				for (std::size_t pi = 0; pi < sym.parameters.size(); ++pi)
				{
					const ParameterSymbol& p = sym.parameters[pi];
					if (p.out || TypeContainsMutableViewOrPointer(p.type))
						sym.modifies_params[pi] = 1;
				}
			}
			else
			{
				for (const auto& target: function.modifies)
				{
					if (!target)
						continue;
					bool matched = false;
					for (std::size_t pi = 0; pi < sym.parameters.size(); ++pi)
					{
						const ParameterSymbol& p = sym.parameters[pi];
						if (p.name != target->text)
							continue;
						matched = true;
						const bool writable =
							p.out || TypeContainsMutableViewOrPointer(p.type);
						if (!writable)
							AddError(
								target->span,
								"parameter `" + target->text
									+ "` is not writable and cannot appear in `modifies`"
							);
						else
							sym.modifies_params[pi] = 1;
						break;
					}
					if (!matched)
						AddError(
							target->span,
							"unknown parameter `" + target->text + "` in `modifies` clause"
						);
				}
			}
			if (!function.has_reads)
			{
				sym.reads_params.assign(sym.parameters.size(), 1);
			}
			else
			{
				sym.reads_params.assign(sym.parameters.size(), 0);
				for (const auto& target: function.reads)
				{
					if (!target)
						continue;
					bool matched = false;
					for (std::size_t pi = 0; pi < sym.parameters.size(); ++pi)
					{
						if (sym.parameters[pi].name != target->text)
							continue;
						matched = true;
						sym.reads_params[pi] = 1;
						break;
					}
					if (!matched)
					{
						const auto g = m_model.globals.find(qual(target->text));
						if (g != m_model.globals.end())
						{
							matched = true;
							sym.reads_globals.insert(g->second.symbol);
						}
					}
					if (!matched)
						AddError(
							target->span,
							"unknown parameter or global `" + target->text + "` in `reads` clause"
						);
				}
			}
		}

		if (is_imported)
			return;
		struct NativeSymbolEntry
		{
			std::string           source_name;
			std::string           symbol_name;
			std::string           origin_module;
			bool                  is_extern   = false;
			bool                  is_imported = false;
			bool                  is_function = false;
			const FunctionSymbol* extern_fn   = nullptr;
		};
		auto extern_sigs_match = [](const FunctionSymbol& a, const FunctionSymbol& b) -> bool
		{
			if (a.return_type != b.return_type || a.parameters.size() != b.parameters.size())
				return false;
			for (std::size_t i = 0; i < a.parameters.size(); ++i)
			{
				const ParameterSymbol& pa = a.parameters[i];
				const ParameterSymbol& pb = b.parameters[i];
				if (pa.type != pb.type || pa.out != pb.out || pa.noalias != pb.noalias
				    || pa.is_consume != pb.is_consume)
					return false;
			}
			return true;
		};
		std::unordered_map<std::string, NativeSymbolEntry> native_symbols;
		for (const auto& [key, global]: m_model.globals)
		{
			if (!global.is_imported || global.link_name.empty())
				continue;
			const auto [it, inserted] = native_symbols.try_emplace(
				global.link_name,
				NativeSymbolEntry{
					key, global.name, global.origin_module, false, true, false, nullptr
				}
			);
			if (!inserted)
			{
				const bool same_origin_global =
					!it->second.is_function && it->second.is_imported
					&& !global.origin_module.empty()
					&& it->second.origin_module == global.origin_module
					&& it->second.symbol_name == global.name;
				if (!same_origin_global)
					AddError(
						module.span,
						"native symbol `" + global.link_name
							+ "` is produced by multiple imported declarations",
						"`" + key + "` collides with `" + it->second.source_name
							+ "` after linkage naming"
					);
			}
		}
		for (const auto& [key, fn]: m_model.functions)
		{
			if (!fn.is_imported || fn.is_spec || fn.is_lemma || fn.link_name.empty())
				continue;
			const auto [it, inserted] = native_symbols.try_emplace(
				fn.link_name,
				NativeSymbolEntry{
					key,
					fn.name,
					fn.origin_module,
					fn.is_extern,
					true,
					true,
					fn.is_extern ? &fn : nullptr
				}
			);
			if (!inserted)
			{
				const bool same_origin_fn =
					it->second.is_function && it->second.is_imported && !fn.origin_module.empty()
					&& it->second.origin_module == fn.origin_module
					&& it->second.symbol_name == fn.name;
				const bool matching_extern =
					fn.is_extern && it->second.is_extern && it->second.extern_fn != nullptr
					&& extern_sigs_match(*it->second.extern_fn, fn);
				if (!same_origin_fn && !matching_extern)
					AddError(
						module.span,
						"native symbol `" + fn.link_name
							+ "` is produced by multiple imported declarations",
						"`" + key + "` collides with `" + it->second.source_name
							+ "` after linkage naming"
					);
			}
		}
		for (const auto& declaration: module.declarations)
		{
			std::string           source_name;
			std::string           native_name;
			SourceSpan            span;
			bool                  is_local_extern = false;
			bool                  is_local_fn     = false;
			const FunctionSymbol* local_extern_fn = nullptr;
			if (declaration->function)
			{
				if (declaration->function->is_spec || declaration->function->is_lemma)
					continue;
				const auto symbol = m_model.functions.find(declaration->function->name);
				if (symbol == m_model.functions.end())
					continue;
				source_name     = declaration->function->name;
				native_name     = symbol->second.link_name;
				span            = declaration->function->name_span;
				is_local_extern = symbol->second.is_extern;
				is_local_fn     = true;
				if (is_local_extern)
					local_extern_fn = &symbol->second;
			}
			else if (declaration->global)
			{
				const auto symbol = m_model.globals.find(declaration->global->name);
				if (symbol == m_model.globals.end())
					continue;
				source_name = declaration->global->name;
				native_name = symbol->second.link_name;
				span        = declaration->global->name_span;
			}
			else
				continue;
			const auto [previous, inserted] = native_symbols.emplace(
				native_name,
				NativeSymbolEntry{
					source_name,
					source_name,
					{},
					is_local_extern,
					false,
					is_local_fn,
					local_extern_fn
				}
			);
			if (!inserted && previous->second.source_name != source_name)
			{
				const bool matching_extern =
					is_local_extern && previous->second.is_extern
					&& previous->second.extern_fn != nullptr && local_extern_fn != nullptr
					&& extern_sigs_match(*previous->second.extern_fn, *local_extern_fn);
				if (!matching_extern)
					AddError(
						span,
						"native symbol `" + native_name + "` is produced by multiple declarations",
						"`" + source_name + "` collides with `" + previous->second.source_name
							+ "` after linkage naming"
					);
			}
		}
	}

	void TypeChecker::ValidatePublicVisibility(const Module& module)
	{
		auto check_public_type = [&](const auto& self,
		                             const Type& type,
		                             const SourceSpan& span,
		                             const std::string& decl_name) -> void
		{
			if (type.element)
				self(self, *type.element, span, decl_name);
			if (type.kind == Type::Kind::Enum)
			{
				const auto it = m_model.enums.find(type.name);
				if (it != m_model.enums.end() && !it->second.is_pub)
					AddError(
						span,
						"public declaration `" + decl_name + "` exposes private enum `" + type.name
							+ "`",
						"mark `" + type.name + "` with `pub` or make `" + decl_name + "` private"
					);
			}
			else if (type.kind == Type::Kind::Struct)
			{
				const auto it = m_model.structs.find(type.name);
				if (it != m_model.structs.end() && !it->second.is_pub)
					AddError(
						span,
						"public declaration `" + decl_name + "` exposes private struct `"
							+ type.name + "`",
						"mark `" + type.name + "` with `pub` or make `" + decl_name + "` private"
					);
			}
			if (!type.refinement.empty())
			{
				const auto it = m_model.type_aliases.find(type.refinement);
				if (it != m_model.type_aliases.end() && !it->second.is_pub)
					AddError(
						span,
						"public declaration `" + decl_name + "` exposes private type `"
							+ type.refinement + "`",
						"mark `" + type.refinement + "` with `pub` or make `" + decl_name
							+ "` private"
					);
			}
			if (type.kind == Type::Kind::Union)
			{
				const auto it = m_model.unions.find(type.name);
				if (it != m_model.unions.end() && !it->second.is_pub)
					AddError(
						span,
						"public declaration `" + decl_name + "` exposes private union `" + type.name
							+ "`",
						"mark `" + type.name + "` with `pub` or make `" + decl_name + "` private"
					);
			}
		};

		auto check_public_expr = [&](const auto&                            self,
		                             const Expr*                            expr,
		                             const std::string&                     decl_name,
		                             const std::unordered_set<std::string>& locals) -> void
		{
			if (!expr)
				return;
			if (expr->kind == Expr::Kind::Name && locals.count(expr->text) == 0)
			{
				if (const auto git = m_model.globals.find(expr->text);
				    git != m_model.globals.end() && !git->second.is_imported && !git->second.is_pub)
				{
					AddError(
						expr->span,
						"public declaration `" + decl_name + "` references private constant `"
							+ expr->text + "`",
						"mark `" + expr->text + "` with `pub` or inline the constant value"
					);
				}
				else if (const auto fit = m_model.functions.find(expr->text);
				         fit != m_model.functions.end() && !fit->second.is_imported
				         && !fit->second.is_pub)
				{
					AddError(
						expr->span,
						"public declaration `" + decl_name + "` references private function `"
							+ expr->text + "`",
						"mark `" + expr->text + "` with `pub` or make `" + decl_name + "` private"
					);
				}
				else if (const auto eit = m_model.enums.find(expr->text);
				         eit != m_model.enums.end() && !eit->second.is_imported
				         && !eit->second.is_pub)
				{
					AddError(
						expr->span,
						"public declaration `" + decl_name + "` exposes private enum `"
							+ expr->text + "`",
						"mark `" + expr->text + "` with `pub` or make `" + decl_name + "` private"
					);
				}
				else if (const auto sit = m_model.structs.find(expr->text);
				         sit != m_model.structs.end() && !sit->second.is_imported
				         && !sit->second.is_pub)
				{
					AddError(
						expr->span,
						"public declaration `" + decl_name + "` exposes private struct `"
							+ expr->text + "`",
						"mark `" + expr->text + "` with `pub` or make `" + decl_name + "` private"
					);
				}
				else if (const auto uit = m_model.unions.find(expr->text);
				         uit != m_model.unions.end() && !uit->second.is_imported
				         && !uit->second.is_pub)
				{
					AddError(
						expr->span,
						"public declaration `" + decl_name + "` exposes private union `"
							+ expr->text + "`",
						"mark `" + expr->text + "` with `pub` or make `" + decl_name + "` private"
					);
				}
				else if (const auto tit = m_model.type_aliases.find(expr->text);
				         tit != m_model.type_aliases.end() && !tit->second.is_imported
				         && !tit->second.is_pub)
				{
					AddError(
						expr->span,
						"public declaration `" + decl_name + "` exposes private type `"
							+ expr->text + "`",
						"mark `" + expr->text + "` with `pub` or make `" + decl_name + "` private"
					);
				}
				return;
			}
			if (expr->kind == Expr::Kind::Forall)
			{
				self(self, expr->first.get(), decl_name, locals);
				self(self, expr->second.get(), decl_name, locals);
				auto inner_locals = locals;
				inner_locals.insert(expr->text);
				self(self, expr->third.get(), decl_name, inner_locals);
				return;
			}
			if (expr->type_operand)
			{
				auto check_ts = [&](const auto& ts_self, const TypeSyntax& ts) -> void
				{
					if (ts.array_length_expr)
						self(self, ts.array_length_expr.get(), decl_name, locals);
					if (ts.element)
						ts_self(ts_self, *ts.element);
				};
				check_ts(check_ts, *expr->type_operand);
				const Type resolved = ResolveType(*expr->type_operand);
				if (!resolved.IsError())
					check_public_type(check_public_type, resolved, expr->type_operand->span, decl_name);
			}
			self(self, expr->first.get(), decl_name, locals);
			self(self, expr->second.get(), decl_name, locals);
			self(self, expr->third.get(), decl_name, locals);
			for (const auto& arg: expr->arguments)
				self(self, arg.get(), decl_name, locals);
			for (const auto& item: expr->initializers)
				self(self, item.value.get(), decl_name, locals);
		};

		auto check_public_stmt = [&](const auto&                      self,
		                             const Stmt*                      stmt,
		                             const std::string&               decl_name,
		                             std::unordered_set<std::string>& locals) -> void
		{
			if (!stmt)
				return;
			check_public_expr(check_public_expr, stmt->array_extent.get(), decl_name, locals);
			check_public_expr(check_public_expr, stmt->expression.get(), decl_name, locals);
			check_public_expr(check_public_expr, stmt->condition.get(), decl_name, locals);
			for (const auto& inv: stmt->invariants)
				check_public_expr(check_public_expr, inv.get(), decl_name, locals);
			check_public_expr(check_public_expr, stmt->decreases.get(), decl_name, locals);
			if (stmt->kind == Stmt::Kind::Variable && !stmt->name.empty())
				locals.insert(stmt->name);
			if (stmt->kind == Stmt::Kind::Block)
			{
				auto block_locals = locals;
				for (const auto& child: stmt->statements)
					self(self, child.get(), decl_name, block_locals);
				return;
			}
			self(self, stmt->initializer.get(), decl_name, locals);
			self(self, stmt->iteration.get(), decl_name, locals);
			self(self, stmt->then_branch.get(), decl_name, locals);
			self(self, stmt->else_branch.get(), decl_name, locals);
			for (const auto& arm: stmt->arms)
			{
				auto arm_locals = locals;
				self(self, arm.get(), decl_name, arm_locals);
			}
		};

		auto check_public_type_syntax = [&](const auto&                            self_ts,
		                                    const TypeSyntax&                      ts,
		                                    const std::string&                     decl_name,
		                                    const std::unordered_set<std::string>& locals) -> void
		{
			if (ts.array_length_expr)
				check_public_expr(check_public_expr, ts.array_length_expr.get(), decl_name, locals);
			if (ts.element)
				self_ts(self_ts, *ts.element, decl_name, locals);
		};

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind == Decl::Kind::Struct && declaration->structure
			    && declaration->structure->is_pub)
			{
				std::unordered_set<std::string> empty_locals;
				for (const auto& f: declaration->structure->fields)
					check_public_type_syntax(
						check_public_type_syntax,
						f.type,
						declaration->structure->name,
						empty_locals
					);
				const auto it = m_model.structs.find(declaration->structure->name);
				if (it != m_model.structs.end())
					for (std::size_t fi = 0; fi < it->second.fields.size(); ++fi)
						check_public_type(
							check_public_type,
							it->second.fields[fi].type,
							declaration->structure->fields[fi].type.span,
							declaration->structure->name
						);
				std::unordered_set<std::string> fields{"self"};
				for (const auto& f: declaration->structure->fields)
					fields.insert(f.name);
				for (const auto& inv: declaration->structure->invariants)
					check_public_expr(
						check_public_expr,
						inv.get(),
						declaration->structure->name,
						fields
					);
			}
			else if (declaration->kind == Decl::Kind::Union && declaration->tagged_union
			         && declaration->tagged_union->is_pub)
			{
				std::unordered_set<std::string> empty_locals;
				for (const auto& v: declaration->tagged_union->variants)
					check_public_type_syntax(
						check_public_type_syntax,
						v.type,
						declaration->tagged_union->name,
						empty_locals
					);
				const auto it = m_model.unions.find(declaration->tagged_union->name);
				if (it != m_model.unions.end())
					for (std::size_t vi = 0; vi < it->second.variants.size(); ++vi)
						check_public_type(
							check_public_type,
							it->second.variants[vi].type,
							declaration->tagged_union->variants[vi].type.span,
							declaration->tagged_union->name
						);
			}
			else if (declaration->kind == Decl::Kind::TypeAlias && declaration->type_alias
			         && declaration->type_alias->is_pub)
			{
				std::unordered_set<std::string> empty_locals;
				check_public_type_syntax(
					check_public_type_syntax,
					declaration->type_alias->base_type,
					declaration->type_alias->name,
					empty_locals
				);
				const auto it = m_model.type_aliases.find(declaration->type_alias->name);
				if (it != m_model.type_aliases.end())
					check_public_type(
						check_public_type,
						it->second.base_type,
						declaration->type_alias->base_type.span,
						declaration->type_alias->name
					);
				std::unordered_set<std::string> alias_locals{"self", "len"};
				check_public_expr(
					check_public_expr,
					declaration->type_alias->predicate.get(),
					declaration->type_alias->name,
					alias_locals
				);
			}
			else if (declaration->kind == Decl::Kind::Global && declaration->global
			         && declaration->global->is_pub)
			{
				std::unordered_set<std::string> empty_locals;
				check_public_type_syntax(
					check_public_type_syntax,
					declaration->global->type,
					declaration->global->name,
					empty_locals
				);
				const auto it = m_model.globals.find(declaration->global->name);
				if (it != m_model.globals.end())
					check_public_type(
						check_public_type,
						it->second.type,
						declaration->global->type.span,
						declaration->global->name
					);
				check_public_expr(
					check_public_expr,
					declaration->global->value.get(),
					declaration->global->name,
					empty_locals
				);
			}
			else if (declaration->kind == Decl::Kind::Function && declaration->function
			         && declaration->function->is_pub)
			{
				std::unordered_set<std::string> empty_locals;
				check_public_type_syntax(
					check_public_type_syntax,
					declaration->function->return_type,
					declaration->function->name,
					empty_locals
				);
				for (const auto& p: declaration->function->parameters)
					check_public_type_syntax(
						check_public_type_syntax,
						p.type,
						declaration->function->name,
						empty_locals
					);
				const auto it = m_model.functions.find(declaration->function->name);
				if (it != m_model.functions.end())
				{
					check_public_type(
						check_public_type,
						it->second.return_type,
						declaration->function->return_type.span,
						declaration->function->name
					);
					for (std::size_t pi = 0; pi < it->second.parameters.size(); ++pi)
						check_public_type(
							check_public_type,
							it->second.parameters[pi].type,
							declaration->function->parameters[pi].type.span,
							declaration->function->name
						);
				}
				std::unordered_set<std::string> param_locals;
				for (const auto& p: declaration->function->parameters)
					param_locals.insert(p.name);
				for (const auto& r: declaration->function->reads)
					check_public_expr(
						check_public_expr,
						r.get(),
						declaration->function->name,
						param_locals
					);
				for (const auto& m: declaration->function->modifies)
					check_public_expr(
						check_public_expr,
						m.get(),
						declaration->function->name,
						param_locals
					);
				for (const auto& c: declaration->function->contracts)
					check_public_expr(
						check_public_expr,
						c.get(),
						declaration->function->name,
						param_locals
					);
				auto ensures_locals = param_locals;
				ensures_locals.insert("result");
				for (const auto& e: declaration->function->ensures)
					check_public_expr(
						check_public_expr,
						e.get(),
						declaration->function->name,
						ensures_locals
					);
				check_public_expr(
					check_public_expr,
					declaration->function->decreases.get(),
					declaration->function->name,
					param_locals
				);
				if (declaration->function->is_spec && declaration->function->body)
				{
					auto spec_locals = param_locals;
					check_public_stmt(
						check_public_stmt,
						declaration->function->body.get(),
						declaration->function->name,
						spec_locals
					);
				}
			}
		}
	}

	void TypeChecker::ComputeContractPurity()
	{
		for (auto& [name, function]: m_model.functions)
		{
			(void)name;
			ComputeContractPurity(function);
		}
	}

	void TypeChecker::ComputeInferredGlobalReads()
	{
		// For defined functions without an explicit `reads` clause, collect all
		// module/imported globals read directly or transitively so callers with
		// `reads` clauses cannot silently read globals through unannotated callees.
		std::unordered_map<std::string, std::vector<std::string>> callees;
		for (auto& kv: m_model.functions)
		{
			const std::string& fn_key = kv.first;
			FunctionSymbol&    fn_sym = kv.second;
			if (fn_sym.has_reads || !fn_sym.declaration || !fn_sym.declaration->body)
				continue;
			std::string import_alias;
			if (fn_sym.is_imported)
			{
				for (const auto& iface: m_model.imported_modules)
					if (iface->module_name == fn_sym.origin_module)
					{
						import_alias = iface->alias;
						break;
					}
			}
			std::vector<std::unordered_set<std::string>> shadowed(1);
			for (const ParameterSymbol& p: fn_sym.parameters)
				shadowed.back().insert(p.name);
			auto is_shadowed = [&](const std::string& name) -> bool
			{
				for (const auto& sc: shadowed)
					if (sc.count(name) != 0)
						return true;
				return false;
			};
			auto walk_expr = [&](const auto& self, const Expr* e) -> void
			{
				if (!e)
					return;
				if (e->kind == Expr::Kind::Name && !is_shadowed(e->text))
				{
					const std::string gkey =
						!import_alias.empty() ? (import_alias + "." + e->text) : e->text;
					if (const auto git = m_model.globals.find(gkey); git != m_model.globals.end())
						fn_sym.reads_globals.insert(git->second.symbol);
				}
				else if (e->kind == Expr::Kind::Member && e->first
				         && e->first->kind == Expr::Kind::Name && !is_shadowed(e->first->text)
				         && m_model.import_aliases.count(e->first->text) != 0)
				{
					const std::string qkey = e->first->text + "." + e->text;
					if (const auto git = m_model.globals.find(qkey); git != m_model.globals.end())
						fn_sym.reads_globals.insert(git->second.symbol);
				}
				else if (e->kind == Expr::Kind::Call && e->first)
				{
					std::string target;
					if (e->first->kind == Expr::Kind::Name)
					{
						const std::string scoped = !import_alias.empty()
						                             ? (import_alias + "." + e->first->text)
						                             : e->first->text;
						if (m_model.functions.count(scoped) != 0)
							target = scoped;
						else if (m_model.functions.count(e->first->text) != 0)
							target = e->first->text;
					}
					else if (e->first->kind == Expr::Kind::Member && e->first->first
					         && e->first->first->kind == Expr::Kind::Name)
					{
						const std::string qkey = e->first->first->text + "." + e->first->text;
						if (m_model.functions.count(qkey) != 0)
							target = qkey;
					}
					if (!target.empty())
						callees[fn_key].push_back(target);
				}
				self(self, e->first.get());
				self(self, e->second.get());
				self(self, e->third.get());
				for (const auto& a: e->arguments)
					self(self, a.get());
				for (const auto& it: e->initializers)
					self(self, it.value.get());
			};
			auto walk_stmt = [&](const auto& self, const Stmt* s) -> void
			{
				if (!s)
					return;
				if (s->kind == Stmt::Kind::Block)
				{
					shadowed.emplace_back();
					for (const auto& c: s->statements)
						self(self, c.get());
					shadowed.pop_back();
					return;
				}
				if (s->kind == Stmt::Kind::Variable)
				{
					walk_expr(walk_expr, s->expression.get());
					walk_expr(walk_expr, s->array_extent.get());
					self(self, s->else_branch.get());
					shadowed.back().insert(s->name);
					return;
				}
				if (s->kind == Stmt::Kind::RangeFor)
				{
					walk_expr(walk_expr, s->expression.get());
					shadowed.emplace_back();
					shadowed.back().insert(s->name);
					self(self, s->then_branch.get());
					shadowed.pop_back();
					return;
				}
				if (s->kind == Stmt::Kind::CFor)
				{
					shadowed.emplace_back();
					self(self, s->initializer.get());
					walk_expr(walk_expr, s->condition.get());
					self(self, s->iteration.get());
					self(self, s->then_branch.get());
					shadowed.pop_back();
					return;
				}
				if (s->kind == Stmt::Kind::Match)
				{
					walk_expr(walk_expr, s->expression.get());
					for (std::size_t idx = 0; idx < s->arms.size(); ++idx)
					{
						shadowed.emplace_back();
						if (idx < s->patterns.size() && s->patterns[idx]
						    && s->patterns[idx]->kind == Expr::Kind::Call
						    && s->patterns[idx]->arguments.size() == 1
						    && s->patterns[idx]->arguments[0]
						    && s->patterns[idx]->arguments[0]->kind == Expr::Kind::Name
						    && s->patterns[idx]->arguments[0]->text != "_")
							shadowed.back().insert(s->patterns[idx]->arguments[0]->text);
						self(self, s->arms[idx].get());
						shadowed.pop_back();
					}
					return;
				}
				if (s->kind == Stmt::Kind::Assert)
					return;
				walk_expr(walk_expr, s->condition.get());
				walk_expr(walk_expr, s->expression.get());
				self(self, s->then_branch.get());
				self(self, s->else_branch.get());
				for (const auto& arm: s->arms)
					self(self, arm.get());
			};
			walk_stmt(walk_stmt, fn_sym.declaration->body.get());
		}
		bool changed = true;
		for (std::size_t iter = 0; changed && iter <= m_model.functions.size() + 2; ++iter)
		{
			changed = false;
			for (const auto& [caller_key, targets]: callees)
			{
				auto cit = m_model.functions.find(caller_key);
				if (cit == m_model.functions.end())
					continue;
				for (const std::string& callee_key: targets)
				{
					const auto fit = m_model.functions.find(callee_key);
					if (fit == m_model.functions.end())
						continue;
					for (const void* gsym: fit->second.reads_globals)
						if (cit->second.reads_globals.insert(gsym).second)
							changed = true;
				}
			}
		}
	}

	bool TypeChecker::ComputeContractPurity(FunctionSymbol& function)
	{
		using Purity = FunctionSymbol::ContractPurity;
		if (function.contract_purity == Purity::Pure)
			return true;
		if (function.contract_purity == Purity::Impure)
			return false;
		if (function.contract_purity == Purity::Checking)
			return function.is_spec;

		function.contract_purity = Purity::Checking;
		if (function.is_lemma)
		{
			function.contract_purity = Purity::Impure;
			return false;
		}
		if (function.is_imported && !function.is_spec)
		{
			function.contract_purity = Purity::Impure;
			return false;
		}
		bool pure = !function.is_extern && function.declaration && function.declaration->body;
		for (const ParameterSymbol& parameter: function.parameters)
			if (parameter.out
			    || ((parameter.type.kind == Type::Kind::Slice
			         || parameter.type.kind == Type::Kind::Pointer)
			        && !parameter.type.is_const))
				pure = false;
		if (pure)
		{
			const std::string saved_alias = m_current_import_alias;
			if (function.is_imported)
			{
				for (const auto& iface: m_model.imported_modules)
					if (iface->module_name == function.origin_module)
					{
						m_current_import_alias = iface->alias;
						break;
					}
			}
			pure                   = ContractStatementsArePure(function.declaration->body.get());
			m_current_import_alias = saved_alias;
		}
		function.contract_purity = pure ? Purity::Pure : Purity::Impure;
		return pure;
	}

	bool TypeChecker::ContractExpressionsArePure(const Expr* expression)
	{
		if (!expression)
			return true;
		if (expression->kind == Expr::Kind::Call && expression->first)
		{
			if (expression->first->kind == Expr::Kind::Name)
			{
				const std::string& raw = expression->first->text;
				const std::string  scoped =
					!m_current_import_alias.empty() ? m_current_import_alias + "." + raw : raw;
				const bool is_type_conversion =
					IsIntegerTypeName(raw) || IsFloatTypeName(raw)
					|| (IsCTypeAliasName(raw) && raw != "c_void")
					|| Type::ParseBuiltinVectorTypeName(raw).has_value() || raw == "float8"
					|| raw == "bool" || m_model.enums.count(scoped) != 0
					|| m_model.type_aliases.count(scoped) != 0;
				if (!is_type_conversion)
				{
					// Resolve user-defined / imported functions in the active module scope BEFORE
					// builtin intrinsic purity so a user function shadowing a pure builtin (e.g.
					// `ctz32`) cannot inherit the builtin's purity, while consumer declarations
					// never shadow builtins inside an imported module's spec/contract body.
					auto function = m_model.functions.find(scoped);
					if (function != m_model.functions.end())
					{
						if (!ComputeContractPurity(function->second))
							return false;
					}
					else if (IsHostedIOFunction(raw) || !IsBuiltinPureIntrinsicName(raw))
					{
						return false;
					}
				}
			}
			else if (expression->first->kind == Expr::Kind::Member && expression->first->first
			         && expression->first->first->kind == Expr::Kind::Name
			         && m_model.import_aliases.count(expression->first->first->text) != 0)
			{
				const std::string key =
					expression->first->first->text + "." + expression->first->text;
				if (m_model.enums.count(key) == 0)
				{
					auto function = m_model.functions.find(key);
					if (function == m_model.functions.end()
					    || !ComputeContractPurity(function->second))
						return false;
				}
			}
		}
		if (!ContractExpressionsArePure(expression->first.get())
		    || !ContractExpressionsArePure(expression->second.get())
		    || !ContractExpressionsArePure(expression->third.get()))
			return false;
		for (const auto& argument: expression->arguments)
			if (!ContractExpressionsArePure(argument.get()))
				return false;
		for (const auto& item: expression->initializers)
			if (!ContractExpressionsArePure(item.value.get()))
				return false;
		return true;
	}

	bool TypeChecker::TypeHasRefinementPredicate(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		std::string                     cur = type.refinement;
		while (!cur.empty() && visited.insert(cur).second)
		{
			const auto it = m_model.type_aliases.find(cur);
			if (it == m_model.type_aliases.end())
				break;
			if (it->second.has_predicate)
				return true;
			cur = it->second.parent_refinement;
		}
		return false;
	}

	bool TypeChecker::TypeIsMustUse(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		std::string                     cur = type.refinement;
		while (!cur.empty() && visited.insert(cur).second)
		{
			const auto it = m_model.type_aliases.find(cur);
			if (it == m_model.type_aliases.end())
				break;
			if (it->second.is_must_use)
				return true;
			cur = it->second.parent_refinement;
		}
		if (type.kind == Type::Kind::Struct)
		{
			const auto it = m_model.structs.find(type.name);
			return it != m_model.structs.end() && it->second.is_must_use;
		}
		if (type.kind == Type::Kind::Union)
		{
			const auto it = m_model.unions.find(type.name);
			return it != m_model.unions.end() && it->second.is_must_use;
		}
		if (type.kind == Type::Kind::Enum)
		{
			const auto it = m_model.enums.find(type.name);
			return it != m_model.enums.end() && it->second.is_must_use;
		}
		return false;
	}

	bool TypeChecker::TypeContainsInvariants(const Type& type) const
	{
		if (TypeHasRefinementPredicate(type))
			return true;
		if (type.kind == Type::Kind::Struct)
		{
			const auto found = m_model.structs.find(type.name);
			return found != m_model.structs.end() && found->second.contains_invariants;
		}
		if (type.kind == Type::Kind::Union)
		{
			const auto found = m_model.unions.find(type.name);
			return found != m_model.unions.end() && found->second.contains_invariants;
		}
		if ((type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray)
		    && type.element)
			return TypeContainsInvariants(*type.element);
		return false;
	}

	bool TypeChecker::TypeContainsNonZeroEnum(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		auto walk = [&](const auto& self, const Type& cur) -> bool
		{
			if (cur.kind == Type::Kind::Enum)
			{
				const auto found = m_model.enums.find(cur.name);
				if (found == m_model.enums.end())
					return false;
				for (const auto& [cname, cval]: found->second.cases)
				{
					(void)cname;
					if (cval == 0)
						return false;
				}
				return true;
			}
			if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray)
			    && cur.element)
				return self(self, *cur.element);
			if (cur.kind == Type::Kind::Struct)
			{
				if (!visited.insert("S:" + cur.name).second)
					return false;
				const auto found = m_model.structs.find(cur.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type))
						return true;
				return false;
			}
			return false;
		};
		return walk(walk, type);
	}

	bool TypeChecker::TypeContainsFloat(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		auto walk = [&](const auto& self, const Type& cur) -> bool
		{
			if (cur.IsFloat() || cur.IsFloatVector())
				return true;
			if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray
			     || cur.kind == Type::Kind::Slice || cur.kind == Type::Kind::Pointer)
			    && cur.element)
				return self(self, *cur.element);
			if (cur.kind == Type::Kind::Struct)
			{
				if (!visited.insert("S:" + cur.name).second)
					return false;
				const auto found = m_model.structs.find(cur.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type))
						return true;
				return false;
			}
			if (cur.kind == Type::Kind::Union)
			{
				if (!visited.insert("U:" + cur.name).second)
					return false;
				const auto found = m_model.unions.find(cur.name);
				if (found == m_model.unions.end())
					return false;
				for (const UnionVariantSymbol& variant: found->second.variants)
					if (self(self, variant.type))
						return true;
				return false;
			}
			return false;
		};
		return walk(walk, type);
	}

	bool TypeChecker::TypeContainsSlice(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		auto walk = [&](const auto& self, const Type& cur) -> bool
		{
			if (cur.kind == Type::Kind::Slice)
				return true;
			if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray)
			    && cur.element)
				return self(self, *cur.element);
			if (cur.kind == Type::Kind::Struct)
			{
				if (!visited.insert("S:" + cur.name).second)
					return false;
				const auto found = m_model.structs.find(cur.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type))
						return true;
				return false;
			}
			if (cur.kind == Type::Kind::Union)
			{
				if (!visited.insert("U:" + cur.name).second)
					return false;
				const auto found = m_model.unions.find(cur.name);
				if (found == m_model.unions.end())
					return false;
				for (const UnionVariantSymbol& variant: found->second.variants)
					if (self(self, variant.type))
						return true;
				return false;
			}
			return false;
		};
		return walk(walk, type);
	}

	bool TypeChecker::TypeContainsSliceThroughPointers(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		auto walk = [&](const auto& self, const Type& cur, bool inside_pointer) -> bool
		{
			if (cur.kind == Type::Kind::Slice)
				return true;
			if (cur.kind == Type::Kind::Pointer && cur.element)
				return self(self, *cur.element, true);
			if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray)
			    && cur.element)
				return inside_pointer || self(self, *cur.element, inside_pointer);
			if (cur.kind == Type::Kind::Struct)
			{
				const std::string key = (inside_pointer ? "PS:" : "S:") + cur.name;
				if (!visited.insert(key).second)
					return false;
				const auto found = m_model.structs.find(cur.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type, inside_pointer))
						return true;
				return false;
			}
			if (cur.kind == Type::Kind::Union)
			{
				const std::string key = (inside_pointer ? "PU:" : "U:") + cur.name;
				if (!visited.insert(key).second)
					return false;
				const auto found = m_model.unions.find(cur.name);
				if (found == m_model.unions.end())
					return false;
				for (const UnionVariantSymbol& variant: found->second.variants)
					if (self(self, variant.type, inside_pointer))
						return true;
				return false;
			}
			return false;
		};
		return walk(walk, type, false);
	}

	bool TypeChecker::TypeContainsSliceOrPointer(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		auto walk = [&](const auto& self, const Type& cur) -> bool
		{
			if (cur.kind == Type::Kind::Slice || cur.kind == Type::Kind::Pointer)
				return true;
			if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray)
			    && cur.element)
				return self(self, *cur.element);
			if (cur.kind == Type::Kind::Struct)
			{
				if (!visited.insert("S:" + cur.name).second)
					return false;
				const auto found = m_model.structs.find(cur.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type))
						return true;
				return false;
			}
			if (cur.kind == Type::Kind::Union)
			{
				if (!visited.insert("U:" + cur.name).second)
					return false;
				const auto found = m_model.unions.find(cur.name);
				if (found == m_model.unions.end())
					return false;
				for (const UnionVariantSymbol& variant: found->second.variants)
					if (self(self, variant.type))
						return true;
				return false;
			}
			return false;
		};
		return walk(walk, type);
	}

	bool TypeChecker::TypeContainsMutableViewOrPointer(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		auto walk = [&](const auto& self, const Type& cur) -> bool
		{
			if ((cur.kind == Type::Kind::Slice || cur.kind == Type::Kind::Pointer)
			    && !cur.is_const)
				return true;
			if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray
			     || cur.kind == Type::Kind::Slice || cur.kind == Type::Kind::Pointer)
			    && cur.element)
				return self(self, *cur.element);
			if (cur.kind == Type::Kind::Struct)
			{
				if (!visited.insert("S:" + cur.name).second)
					return false;
				const auto found = m_model.structs.find(cur.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type))
						return true;
				return false;
			}
			if (cur.kind == Type::Kind::Union)
			{
				if (!visited.insert("U:" + cur.name).second)
					return false;
				const auto found = m_model.unions.find(cur.name);
				if (found == m_model.unions.end())
					return false;
				for (const UnionVariantSymbol& variant: found->second.variants)
					if (self(self, variant.type))
						return true;
				return false;
			}
			return false;
		};
		return walk(walk, type);
	}

	bool TypeChecker::TypeContainsRefinementPredicate(const Type& type) const
	{
		std::unordered_set<std::string> visited;
		auto walk = [&](const auto& self, const Type& cur) -> bool
		{
			if (TypeHasRefinementPredicate(cur))
				return true;
			if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray
			     || cur.kind == Type::Kind::Slice || cur.kind == Type::Kind::Pointer)
			    && cur.element)
				return self(self, *cur.element);
			if (cur.kind == Type::Kind::Struct)
			{
				if (!visited.insert("S:" + cur.name).second)
					return false;
				const auto found = m_model.structs.find(cur.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type))
						return true;
				return false;
			}
			if (cur.kind == Type::Kind::Union)
			{
				if (!visited.insert("U:" + cur.name).second)
					return false;
				const auto found = m_model.unions.find(cur.name);
				if (found == m_model.unions.end())
					return false;
				for (const UnionVariantSymbol& variant: found->second.variants)
					if (self(self, variant.type))
						return true;
				return false;
			}
			return false;
		};
		return walk(walk, type);
	}

	bool TypeChecker::TypesMatchRefinementCompat(
		const Type& value_type,
		const Type& target_type,
		bool        allow_weaken_readonly
	) const
	{
		if (value_type.refinement != target_type.refinement)
		{
			const bool target_ref = TypeHasRefinementPredicate(target_type);
			const bool value_ref  = TypeHasRefinementPredicate(value_type);
			if (target_ref || (!allow_weaken_readonly && value_ref))
				return false;
		}
		const bool target_has_elem =
			(target_type.kind == Type::Kind::Slice || target_type.kind == Type::Kind::Pointer
			 || target_type.kind == Type::Kind::Array || target_type.kind == Type::Kind::DynamicArray)
			&& target_type.element;
		const bool value_has_elem =
			(value_type.kind == Type::Kind::Slice || value_type.kind == Type::Kind::Pointer
			 || value_type.kind == Type::Kind::Array || value_type.kind == Type::Kind::DynamicArray)
			&& value_type.element;
		if (target_has_elem && value_has_elem)
		{
			const bool next_weaken =
				allow_weaken_readonly
				&& ((target_type.kind == Type::Kind::Slice
				     || target_type.kind == Type::Kind::Pointer)
				        ? target_type.is_const
				        : true);
			return TypesMatchRefinementCompat(
				*value_type.element,
				*target_type.element,
				next_weaken
			);
		}
		return true;
	}

	bool TypeChecker::TypeContainsConsume(const Type& type) const
	{
		if (type.kind == Type::Kind::Struct)
		{
			const auto found = m_model.structs.find(type.name);
			return found != m_model.structs.end() && found->second.is_consume;
		}
		if (type.kind == Type::Kind::Union)
		{
			const auto found = m_model.unions.find(type.name);
			return found != m_model.unions.end() && found->second.contains_consume;
		}
		if ((type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray)
		    && type.element)
			return TypeContainsConsume(*type.element);
		return false;
	}

	bool TypeChecker::TypeContainsSecret(const Type& type) const
	{
		if (type.is_secret)
			return true;
		if ((type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray
		     || type.kind == Type::Kind::Slice || type.kind == Type::Kind::Pointer)
		    && type.element)
			return TypeContainsSecret(*type.element);
		if (type.kind == Type::Kind::Struct)
		{
			const auto found = m_model.structs.find(type.name);
			return found != m_model.structs.end() && found->second.contains_secret;
		}
		if (type.kind == Type::Kind::Union)
		{
			const auto found = m_model.unions.find(type.name);
			return found != m_model.unions.end() && found->second.contains_secret;
		}
		return false;
	}

	void TypeChecker::RegisterLinearBinding(
		const void*   symbol,
		std::string   name,
		Type          type,
		SourceSpan    span,
		std::uint32_t decl_scope,
		LinearState   initial_state
	)
	{
		if (!symbol || !TypeContainsConsume(type))
			return;
		m_linear_states[symbol] = LinearBinding{
			std::move(name),
			std::move(type),
			span,
			decl_scope,
			0,
			initial_state,
		};
	}

	void TypeChecker::ConsumeLinearExpr(const Expr& expression)
	{
		if (m_contract_depth > 0 || m_assert_depth > 0 || m_in_lemma
		    || (m_current_function && m_current_function->is_spec))
		{
			AddError(
				expression.span,
				"cannot consume linear value in proof-only context",
				"assertions, contracts, and lemmas are erased before code generation"
			);
			return;
		}
		const Expr* target = &expression;
		if (target->kind == Expr::Kind::Index
		    || (target->kind == Expr::Kind::Unary && target->text == "*"))
		{
			AddError(
				target->span,
				"cannot consume linear value from indexed or dereferenced storage",
				"move linear handles directly from a local variable or `consume` parameter"
			);
			return;
		}
		if (target->kind != Expr::Kind::Name)
			return;
		const ExpressionInfo* info = m_model.Get(target);
		if (!info || !info->symbol)
			return;
		const auto it = m_linear_states.find(info->symbol);
		if (it == m_linear_states.end())
			return;
		LinearBinding& binding = it->second;
		if (binding.state == LinearState::Consumed)
			return;
		if (binding.state == LinearState::Borrowed)
		{
			AddError(
				target->span,
				"cannot consume borrowed linear parameter `" + binding.name + "`",
				"mark the parameter `consume` to transfer ownership into this function"
			);
			return;
		}
		if (binding.state == LinearState::Deferred)
		{
			AddError(
				target->span,
				"linear variable `" + binding.name
					+ "` is already scheduled for consumption by `defer`",
				"remove either the manual consumption or the `defer` statement"
			);
			return;
		}
		if (m_defer_depth > 0)
		{
			binding.state       = LinearState::Deferred;
			binding.defer_scope = m_defer_scope_depth;
		}
		else
		{
			binding.state = LinearState::Consumed;
		}
	}

	void TypeChecker::CheckLinearExitScope(
		std::uint32_t     scope_depth,
		const SourceSpan& span,
		const char*       context
	)
	{
		for (auto& [sym, binding]: m_linear_states)
		{
			(void)sym;
			if (binding.state == LinearState::Deferred && binding.defer_scope >= scope_depth)
				binding.state = LinearState::Consumed;
		}
		for (auto& [sym, binding]: m_linear_states)
		{
			(void)sym;
			if (binding.decl_scope == scope_depth && binding.state == LinearState::Live)
			{
				AddError(
					binding.span.begin.offset != 0 ? binding.span : span,
					"linear variable `" + binding.name + "` of type `" + binding.type.ToString()
						+ "` was not consumed before " + context,
					"pass `" + binding.name
						+ "` to a `consume` parameter, schedule cleanup with `defer`, or return it"
				);
				binding.state = LinearState::Consumed;
			}
		}
	}

	void TypeChecker::CheckLinearReturn(const SourceSpan& span)
	{
		for (const auto& [sym, binding]: m_linear_states)
		{
			(void)sym;
			if (binding.state == LinearState::Live)
				AddError(
					span,
					"linear variable `" + binding.name + "` of type `" + binding.type.ToString()
						+ "` must be consumed before returning",
					"pass `" + binding.name + "` to a `consume` parameter or add `defer` cleanup"
				);
		}
	}

	void TypeChecker::CheckLinearLoopExit(
		std::uint32_t     loop_scope_depth,
		const SourceSpan& span,
		const char*       keyword
	)
	{
		for (const auto& [sym, binding]: m_linear_states)
		{
			(void)sym;
			if (binding.decl_scope > loop_scope_depth && binding.state == LinearState::Live)
				AddError(
					span,
					"linear variable `" + binding.name + "` of type `" + binding.type.ToString()
						+ "` must be consumed before `" + keyword + "`",
					"pass `" + binding.name + "` to a `consume` parameter or add `defer` cleanup"
				);
		}
	}

	std::uint32_t TypeChecker::CurrentScopeDepth() const
	{
		return static_cast<std::uint32_t>(m_scopes.size());
	}

	void TypeChecker::CollectExprLifetimeSources(
		const Expr&               expression,
		std::vector<const void*>& sources,
		std::uint32_t&            floor_depth
	) const
	{
		const ExpressionInfo* info = m_model.Get(&expression);
		if (!info || info->type.IsError())
			return;
		switch (expression.kind)
		{
			case Expr::Kind::ByteString:
			case Expr::Kind::String: return;
			case Expr::Kind::Name:
				{
					const auto global = m_model.globals.find(expression.text);
					if (global != m_model.globals.end() && global->second.symbol == info->symbol)
						return;
					if (!info->symbol)
						return;
					const auto scope_it = m_var_decl_scope.find(info->symbol);
					const std::uint32_t scope =
						scope_it != m_var_decl_scope.end() ? scope_it->second : CurrentScopeDepth();
					if (info->type.kind == Type::Kind::Array
					    || info->type.kind == Type::Kind::DynamicArray)
					{
						floor_depth = std::max(floor_depth, std::max<std::uint32_t>(2, scope));
						sources.push_back(info->symbol);
						return;
					}
					if (TypeContainsSliceThroughPointers(info->type))
						sources.push_back(info->symbol);
					return;
				}
			case Expr::Kind::Index:
				{
					if (!expression.first)
						return;
					const ExpressionInfo* seq_info = m_model.Get(expression.first.get());
					if (!seq_info)
						return;
					if (seq_info->type.kind == Type::Kind::Slice
					    || seq_info->type.kind == Type::Kind::Pointer)
					{
						CollectExprLifetimeSources(*expression.first, sources, floor_depth);
						return;
					}
					if (seq_info->type.kind == Type::Kind::Array
					    || seq_info->type.kind == Type::Kind::DynamicArray)
					{
						// Sub-slicing an array or indexing into an array whose elements contain slices.
						if (expression.second && expression.second->kind == Expr::Kind::Range)
							CollectExprLifetimeSources(*expression.first, sources, floor_depth);
						else
							CollectExprLifetimeSources(*expression.first, sources, floor_depth);
					}
					return;
				}
			case Expr::Kind::Member:
				{
					if (m_model.resolved_globals.count(&expression) != 0)
						return;
					if (!expression.first)
						return;
					if (info->type.kind == Type::Kind::Array
					    || info->type.kind == Type::Kind::DynamicArray)
					{
						// Inline array field inside a struct/array: check if backed by a slice or global.
						const Expr* cur = expression.first.get();
						bool        via_slice = false;
						while (cur)
						{
							const ExpressionInfo* ci = m_model.Get(cur);
							if (ci && ci->type.kind == Type::Kind::Slice)
							{
								CollectExprLifetimeSources(*cur, sources, floor_depth);
								via_slice = true;
								break;
							}
							if (cur->kind == Expr::Kind::Member || cur->kind == Expr::Kind::Index)
								cur = cur->first.get();
							else
								break;
						}
						if (!via_slice)
						{
							const Expr* base = RegionBase(&expression);
							const void* root = RegionRoot(&expression, m_model);
							if (base && root)
							{
								const auto g = m_model.globals.find(base->text);
								if (g != m_model.globals.end() && g->second.symbol == root)
									return;
								const auto sc = m_var_decl_scope.find(root);
								const std::uint32_t depth = sc != m_var_decl_scope.end()
								                              ? sc->second
								                              : CurrentScopeDepth();
								floor_depth = std::max(floor_depth, std::max<std::uint32_t>(2, depth));
								sources.push_back(root);
							}
							else
								floor_depth = std::max(floor_depth, std::max<std::uint32_t>(2, CurrentScopeDepth()));
						}
						return;
					}
					CollectExprLifetimeSources(*expression.first, sources, floor_depth);
					return;
				}
			case Expr::Kind::Forall:
				return;
			case Expr::Kind::CompoundLiteral:
				if (info->type.kind == Type::Kind::Array)
				{
					floor_depth = std::max(floor_depth, std::max<std::uint32_t>(2, CurrentScopeDepth()));
					for (const Expr::InitializerItem& item: expression.initializers)
						if (item.value)
							CollectExprLifetimeSources(*item.value, sources, floor_depth);
					return;
				}
				for (const Expr::InitializerItem& item: expression.initializers)
					if (item.value)
					{
						const ExpressionInfo* item_info = m_model.Get(item.value.get());
						if (item_info
						    && (TypeContainsSliceThroughPointers(item_info->type)
						        || item_info->type.kind == Type::Kind::Array
						        || item_info->type.kind == Type::Kind::DynamicArray))
							CollectExprLifetimeSources(*item.value, sources, floor_depth);
					}
				return;
			case Expr::Kind::Unary:
				if (expression.text == "&" && expression.first)
				{
					// Taking `&local` of a local array or struct/union containing an inline array
					// produces a pointer whose dereference can decay to a view of that stack
					// storage (`S* p = &s; o = (*p).a;` or `M* p = &m; o = (*p).a;`). Raise
					// floor_depth whenever the pointee contains an inline array, while letting
					// `&slice_var` inherit the slice's own view sources via recursion below.
					const ExpressionInfo* inner_info = m_model.Get(expression.first.get());
					std::unordered_set<std::string> visited_arr;
					auto contains_inline_array = [&](const auto& self, const Type& cur) -> bool
					{
						if (cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray)
							return true;
						if (cur.kind == Type::Kind::Struct)
						{
							if (!visited_arr.insert("S:" + cur.name).second)
								return false;
							const auto found = m_model.structs.find(cur.name);
							if (found == m_model.structs.end())
								return false;
							for (const StructFieldSymbol& f: found->second.fields)
								if (self(self, f.type))
									return true;
							return false;
						}
						if (cur.kind == Type::Kind::Union)
						{
							if (!visited_arr.insert("U:" + cur.name).second)
								return false;
							const auto found = m_model.unions.find(cur.name);
							if (found == m_model.unions.end())
								return false;
							for (const UnionVariantSymbol& v: found->second.variants)
								if (self(self, v.type))
									return true;
							return false;
						}
						return false;
					};
					if (inner_info && contains_inline_array(contains_inline_array, inner_info->type))
					{
						if (const void* root = RegionRoot(expression.first.get(), m_model))
						{
							bool is_global = false;
							if (const Expr* base = RegionBase(expression.first.get()))
								if (const auto g = m_model.globals.find(base->text);
								    g != m_model.globals.end() && g->second.symbol == root)
									is_global = true;
							if (!is_global)
							{
								const auto sc = m_var_decl_scope.find(root);
								const std::uint32_t depth =
									sc != m_var_decl_scope.end() ? sc->second : CurrentScopeDepth();
								floor_depth =
									std::max(floor_depth, std::max<std::uint32_t>(2, depth));
								sources.push_back(root);
							}
						}
					}
					CollectExprLifetimeSources(*expression.first, sources, floor_depth);
				}
				else if (expression.text == "*" && expression.first)
					CollectExprLifetimeSources(*expression.first, sources, floor_depth);
				return;
			case Expr::Kind::Conditional:
				if (expression.second)
					CollectExprLifetimeSources(*expression.second, sources, floor_depth);
				if (expression.third)
					CollectExprLifetimeSources(*expression.third, sources, floor_depth);
				return;
			case Expr::Kind::Call:
				for (const auto& argument: expression.arguments)
				{
					if (!argument)
						continue;
					const ExpressionInfo* arg_info = m_model.Get(argument.get());
					if (arg_info
					    && (TypeContainsSliceThroughPointers(arg_info->type)
					        || arg_info->type.kind == Type::Kind::Array
					        || arg_info->type.kind == Type::Kind::DynamicArray))
						CollectExprLifetimeSources(*argument, sources, floor_depth);
				}
				return;
			default: return;
		}
	}

	void TypeChecker::RecordViewFlow(
		const void*       dst,
		const Expr&       source_expr,
		const SourceSpan& span,
		bool              is_return,
		bool              through_view
	)
	{
		std::vector<const void*> sources;
		std::uint32_t            floor_depth = 0;
		CollectExprLifetimeSources(source_expr, sources, floor_depth);
		if (sources.empty())
			m_lifetime_edges.push_back(
				LifetimeEdge{dst, nullptr, floor_depth, span, is_return, through_view}
			);
		else
			for (const void* src: sources)
				m_lifetime_edges.push_back(
					LifetimeEdge{dst, src, floor_depth, span, is_return, through_view}
				);
	}

	void TypeChecker::RecordOriginFlow(
		const void* dst_root,
		const Expr* source_expr,
		const Expr* target_expr,
		bool        through_view,
		bool        is_store_into_storage
	)
	{
		if (!dst_root || !source_expr)
			return;
		const std::uint32_t defer_depth = m_defer_depth > 0 ? m_defer_scope_depth : 0u;
		const bool          store_storage =
			is_store_into_storage || through_view
			|| m_address_taken_symbols.count(dst_root) != 0;

		std::unordered_set<const void*> roots;
		CollectFrameRoots(source_expr, m_model, m_view_param_origins, roots);
		// Collect direct symbol roots (before current origin expansion) so
		// multi-hop loop/goto/StoreThrough edges chain cleanly in O(E) space.
		std::unordered_set<const void*> direct;
		static const std::unordered_map<const void*, std::unordered_set<const void*>> kEmpty;
		CollectFrameRoots(source_expr, m_model, kEmpty, direct);
		if (direct.empty())
			direct = roots;

		std::unordered_set<const void*> dst_targets;
		dst_targets.insert(dst_root);
		if (through_view && target_expr)
		{
			std::unordered_set<const void*> lhs_roots;
			CollectFrameRoots(target_expr, m_model, m_view_param_origins, lhs_roots);
			for (const void* lr: lhs_roots)
				if (lr && m_view_container_symbols.count(lr) != 0)
					dst_targets.insert(lr);
		}

		for (const void* tgt: dst_targets)
		{
			if (!roots.empty())
				m_view_param_origins[tgt].insert(roots.begin(), roots.end());
			for (const void* src: direct)
				if (src && src != tgt)
					m_origin_edges.push_back(
						OriginEdge{tgt, src, m_stmt_order, store_storage, false, defer_depth}
					);
		}

		if (through_view && target_expr)
		{
			std::unordered_set<const void*> lhs_direct;
			CollectFrameRoots(target_expr, m_model, kEmpty, lhs_direct);
			if (lhs_direct.empty())
				lhs_direct.insert(dst_root);
			for (const void* ld: lhs_direct)
				for (const void* src: direct)
					if (ld && src)
						m_origin_edges.push_back(
							OriginEdge{ld, src, m_stmt_order, true, true, defer_depth}
						);
		}
	}

	void TypeChecker::RecordSliceOriginFlow(const void* dst_root, const Expr* source_expr)
	{
		if (!dst_root)
			return;
		const std::uint32_t             defer_depth = m_defer_depth > 0 ? m_defer_scope_depth : 0u;
		const bool                      from_defer  = m_defer_depth > 0;
		std::unordered_set<const void*> origins;
		if (!source_expr)
			origins.insert(&kUnknownSliceOrigin);
		else
			CollectExactSliceOrigins(source_expr, m_model, origins);
		if (origins.empty())
			origins.insert(&kUnknownSliceOrigin);
		auto& slot = m_slice_origins[dst_root];
		for (const void* src: origins)
		{
			if (!src || src == dst_root)
				continue;
			slot.insert(src);
			m_slice_origin_edges.push_back(
				OriginEdge{dst_root, src, m_stmt_order, from_defer, false, defer_depth}
			);
		}
	}

	void TypeChecker::PoisonSliceOrigin(const void* dst_root)
	{
		if (!dst_root)
			return;
		const std::uint32_t defer_depth = m_defer_depth > 0 ? m_defer_scope_depth : 0u;
		m_slice_origins[dst_root].insert(&kUnknownSliceOrigin);
		m_slice_origin_edges.push_back(
			OriginEdge{dst_root, &kUnknownSliceOrigin, m_stmt_order, true, false, defer_depth}
		);
	}

	void TypeChecker::RecordFrameAccess(
		const Expr*       target_expr,
		const SourceSpan& span,
		bool              is_write,
		bool              requires_out_or_view,
		bool              through_view
	)
	{
		if (!target_expr || !m_current_function || m_contract_depth != 0)
			return;
		if (is_write && !m_enforce_modifies)
			return;
		if (!is_write && !m_enforce_reads)
			return;
		std::unordered_set<const void*> direct;
		static const std::unordered_map<const void*, std::unordered_set<const void*>> kEmpty;
		CollectFrameRoots(target_expr, m_model, kEmpty, direct);
		if (direct.empty())
			return;
		FrameAccess access;
		access.direct_roots.assign(direct.begin(), direct.end());
		access.decl_order           = m_stmt_order;
		access.order                = m_stmt_order;
		access.defer_scope_depth    = m_defer_depth > 0 ? m_defer_scope_depth : 0u;
		access.is_defer             = m_defer_depth > 0;
		access.span                 = span;
		access.is_write             = is_write;
		access.requires_out_or_view = requires_out_or_view;
		access.through_view         = through_view;
		m_frame_accesses.push_back(std::move(access));
	}

	void TypeChecker::ValidateLifetimes()
	{
		bool changed = true;
		for (std::size_t iter = 0; changed && iter <= m_lifetime_edges.size() + 2; ++iter)
		{
			changed = false;
			for (const LifetimeEdge& edge: m_lifetime_edges)
			{
				if (edge.is_return || !edge.dst)
					continue;
				std::uint32_t candidate = edge.floor_depth;
				if (edge.src)
				{
					const auto it = m_var_lifetime.find(edge.src);
					if (it != m_var_lifetime.end())
						candidate = std::max(candidate, it->second);
				}
				std::uint32_t& dst_life = m_var_lifetime[edge.dst];
				if (candidate > dst_life)
				{
					dst_life = candidate;
					changed  = true;
				}
				// Propagate minimum (outermost) backing storage scope for aliased views so
				// indirect writes `alias[i] = local[...]` cannot escape into caller buffers.
				if (!edge.through_view)
				{
					std::uint32_t min_src = edge.floor_depth;
					if (edge.src)
					{
						const auto pit = m_var_min_pointee_scope.find(edge.src);
						if (pit != m_var_min_pointee_scope.end())
							min_src = pit->second;
						else
						{
							const auto sc_it = m_var_decl_scope.find(edge.src);
							min_src          = (sc_it != m_var_decl_scope.end()) ? sc_it->second : 1u;
						}
						if (edge.floor_depth > min_src)
							min_src = edge.floor_depth;
					}
					const auto dst_pit = m_var_min_pointee_scope.find(edge.dst);
					if (dst_pit == m_var_min_pointee_scope.end() || min_src < dst_pit->second)
					{
						m_var_min_pointee_scope[edge.dst] = min_src;
						changed                           = true;
					}
					std::uint32_t min_ord = 0u;
					if (edge.src)
					{
						const auto oit = m_var_min_pointee_order.find(edge.src);
						if (oit != m_var_min_pointee_order.end())
							min_ord = oit->second;
						else
						{
							const auto doit = m_var_decl_order.find(edge.src);
							min_ord         = (doit != m_var_decl_order.end()) ? doit->second : 0u;
						}
					}
					const auto dst_oit = m_var_min_pointee_order.find(edge.dst);
					if (dst_oit == m_var_min_pointee_order.end() || min_ord < dst_oit->second)
					{
						m_var_min_pointee_order[edge.dst] = min_ord;
						changed                           = true;
					}
				}
			}
		}

		std::unordered_set<std::uint64_t> reported;
		auto span_key = [](const SourceSpan& s) -> std::uint64_t
		{
			return (static_cast<std::uint64_t>(s.begin.offset) << 32) | s.end.offset;
		};
		for (const LifetimeEdge& edge: m_lifetime_edges)
		{
			std::uint32_t effective = edge.floor_depth;
			if (edge.src)
			{
				const auto it = m_var_lifetime.find(edge.src);
				if (it != m_var_lifetime.end())
					effective = std::max(effective, it->second);
			}
			if (edge.is_return)
			{
				if (effective > 1 && reported.insert(span_key(edge.span)).second)
					AddError(
						edge.span,
						"cannot return a slice or view backed by local or automatic storage",
						"returned slices may only reference global constants or caller slice "
						"parameters"
					);
				continue;
			}
			if (!edge.dst)
				continue;
			if (edge.through_view)
			{
				const auto    ps    = m_var_min_pointee_scope.find(edge.dst);
				std::uint32_t limit = (ps != m_var_min_pointee_scope.end()) ? ps->second : 1u;
				if (effective > limit && reported.insert(span_key(edge.span)).second)
				{
					AddError(
						edge.span,
						"cannot store a view of local storage through an aliased slice or pointer",
						"the backing storage of the slice may outlive the referenced local buffer"
					);
				}
				continue;
			}
			const auto sc = m_var_decl_scope.find(edge.dst);
			if (sc == m_var_decl_scope.end())
				continue;
			if (effective > sc->second && reported.insert(span_key(edge.span)).second)
			{
				if (sc->second <= 1)
					AddError(
						edge.span,
						"cannot store a view of local storage into an `out` parameter",
						"the local storage ends before the caller can observe the `out` view"
					);
				else
					AddError(
						edge.span,
						"slice or view would outlive its backing local storage",
						"a view referencing an inner-scope buffer cannot be stored in an "
						"outer-scope variable"
					);
			}
		}

		// Backward `goto` destroys any local/dynamic array (or struct containing
		// an inline array) declared between the label and the `goto`; forbid
		// flowing such storage into a variable declared before the label.
		for (const auto& [label_order, goto_order]: m_backward_goto_ranges)
		{
			std::unordered_set<const void*> post_label_storage;
			for (const void* arr_sym: m_local_arrays)
			{
				const auto ord_it = m_var_decl_order.find(arr_sym);
				if (ord_it != m_var_decl_order.end() && ord_it->second > label_order
				    && ord_it->second < goto_order)
					post_label_storage.insert(arr_sym);
			}
			for (const LifetimeEdge& edge: m_lifetime_edges)
			{
				if (edge.is_return || !edge.src || edge.floor_depth < 2)
					continue;
				const auto ord_it = m_var_decl_order.find(edge.src);
				if (ord_it != m_var_decl_order.end() && ord_it->second > label_order
				    && ord_it->second < goto_order)
					post_label_storage.insert(edge.src);
			}
			for (const void* arr_sym: post_label_storage)
			{
				std::unordered_set<const void*> reachable;
				std::vector<const void*>        work;
				reachable.insert(arr_sym);
				work.push_back(arr_sym);
				while (!work.empty())
				{
					const void* cur = work.back();
					work.pop_back();
					for (const LifetimeEdge& edge: m_lifetime_edges)
					{
						if (edge.is_return || !edge.dst || edge.src != cur)
							continue;
						if (edge.through_view)
						{
							const auto oit = m_var_min_pointee_order.find(edge.dst);
							const std::uint32_t dst_backing_ord =
								oit != m_var_min_pointee_order.end() ? oit->second : 0u;
							if (dst_backing_ord <= label_order)
							{
								if (reported.insert(span_key(edge.span)).second)
									AddError(
										edge.span,
										"slice or view would outlive its backing local storage",
										"a view referencing storage declared after a jump label "
										"cannot be stored through an alias backed by earlier "
										"storage across a backward `goto`"
									);
							}
						}
						else
						{
							const auto dst_ord = m_var_decl_order.find(edge.dst);
							if (dst_ord != m_var_decl_order.end()
							    && dst_ord->second <= label_order)
							{
								if (reported.insert(span_key(edge.span)).second)
									AddError(
										edge.span,
										"slice or view would outlive its backing local storage",
										"a view referencing storage declared after a jump label "
										"cannot escape across a backward `goto` into an earlier "
										"variable"
									);
							}
						}
						if (reachable.insert(edge.dst).second)
							work.push_back(edge.dst);
					}
				}
			}
		}
	}

	void TypeChecker::ValidateFrames()
	{
		if (!m_current_function || (!m_enforce_modifies && !m_enforce_reads)
		    || m_frame_accesses.empty() || m_origin_edges.empty())
			return;
		bool has_defer_access = false;
		for (const FrameAccess& fa: m_frame_accesses)
			if (fa.is_defer)
			{
				has_defer_access = true;
				break;
			}
		bool has_storage_edge = false;
		for (const OriginEdge& edge: m_origin_edges)
			if (edge.is_store_through || edge.is_store_into_storage)
			{
				has_storage_edge = true;
				break;
			}
		if (m_backedge_ranges.empty() && !has_defer_access && !has_storage_edge)
			return;

		// Merge overlapping backedge intervals into SCC-exact reachability intervals:
		// two overlapping backedges `[a, b]` and `[c, d]` with `c <= b` allow moving
		// between any two orders in `[a, max(b, d)]`.
		std::vector<std::pair<std::uint32_t, std::uint32_t>> merged = m_backedge_ranges;
		std::sort(merged.begin(), merged.end());
		std::vector<std::pair<std::uint32_t, std::uint32_t>> sccs;
		for (const auto& [lo, hi]: merged)
		{
			if (!sccs.empty() && lo <= sccs.back().second)
				sccs.back().second = std::max(sccs.back().second, hi);
			else
				sccs.emplace_back(lo, hi);
		}

		auto reaches = [&](std::uint32_t from_order, std::uint32_t to_order) -> bool
		{
			if (from_order <= to_order)
				return true;
			for (const auto& [lo, hi]: sccs)
				if (lo <= from_order && from_order <= hi && lo <= to_order && to_order <= hi)
					return true;
			return false;
		};

		using AdjMap = std::unordered_map<const void*, std::vector<OriginEdge>>;
		auto expand_roots_with_adj = [&](const std::vector<const void*>& start_roots,
		                                 const AdjMap&                   adj,
		                                 bool                            allow_backedges,
		                                 std::uint32_t                   eff_order)
		{
			auto edge_active = [&](std::uint32_t edge_order, std::uint32_t limit) -> bool
			{
				return allow_backedges ? reaches(edge_order, limit) : (edge_order <= limit);
			};
			std::unordered_set<const void*>                    found;
			std::vector<std::pair<const void*, std::uint32_t>> work;
			std::unordered_map<const void*, std::uint32_t>     best_order;
			for (const void* root: start_roots)
			{
				if (!root)
					continue;
				found.insert(root);
				best_order[root] = eff_order;
				work.emplace_back(root, eff_order);
			}
			while (!work.empty())
			{
				const auto [cur, cur_order] = work.back();
				work.pop_back();
				const auto ait = adj.find(cur);
				if (ait == adj.end())
					continue;
				for (const OriginEdge& edge: ait->second)
				{
					// Storage mutations (`arr[0] = p`, `*px = p`, `slot = p` with `&slot`)
					// are visible through any alias alive at `eff_order`, even if the alias
					// was bound before the mutation.
					const std::uint32_t limit =
						edge.is_store_into_storage ? eff_order : cur_order;
					if (!edge_active(edge.order, limit))
						continue;
					found.insert(edge.src);
					const std::uint32_t next_order =
						edge.is_store_into_storage ? std::max(edge.order, cur_order) : edge.order;
					auto [it, inserted] = best_order.emplace(edge.src, next_order);
					if (inserted || next_order > it->second)
					{
						it->second = next_order;
						work.emplace_back(edge.src, next_order);
					}
				}
			}
			return found;
		};

		// Build the `StoreThrough`-closed adjacency graph ONCE per mode (forward vs
		// backedge-closed) rather than per `FrameAccess`, keeping runtime linear in
		// the number of statements/accesses.
		auto build_effective_adj = [&](bool allow_backedges) -> AdjMap
		{
			struct EdgeKey
			{
				const void* dst;
				const void* src;
				bool        store_storage;
				bool        operator==(const EdgeKey& o) const noexcept
				{
					return dst == o.dst && src == o.src && store_storage == o.store_storage;
				}
			};
			struct EdgeKeyHash
			{
				std::size_t operator()(const EdgeKey& k) const noexcept
				{
					const std::size_t h1 = reinterpret_cast<std::uintptr_t>(k.dst);
					const std::size_t h2 = reinterpret_cast<std::uintptr_t>(k.src);
					return h1 ^ (h2 * 11400714819323198485ull) ^ (k.store_storage ? 1u : 0u);
				}
			};
			AdjMap adj;
			// Keep at most the earliest (most permissive for `<=`) and latest (for backedge
			// SCCs) order per `(dst, src, store_storage)` key, or dedup exact orders.
			std::unordered_map<EdgeKey, std::unordered_set<std::uint32_t>, EdgeKeyHash> seen;
			auto add_edge = [&](const OriginEdge& e) -> bool
			{
				if (!e.dst || !e.src || e.dst == e.src || e.is_store_through)
					return false;
				auto& orders = seen[EdgeKey{e.dst, e.src, e.is_store_into_storage}];
				if (!orders.insert(e.order).second)
					return false;
				adj[e.dst].push_back(e);
				return true;
			};
			std::vector<OriginEdge> store_throughs;
			for (const OriginEdge& e: m_origin_edges)
			{
				if (e.is_store_through)
					store_throughs.push_back(e);
				else
					add_edge(e);
			}
			if (!store_throughs.empty())
			{
				bool changed = true;
				for (std::size_t iter = 0; changed && iter <= store_throughs.size() + 4; ++iter)
				{
					changed = false;
					for (const OriginEdge& st: store_throughs)
					{
						const auto ptr_targets =
							expand_roots_with_adj({st.dst}, adj, allow_backedges, st.order);
						for (const void* container: ptr_targets)
						{
							if (!container || container == st.src
							    || m_view_container_symbols.count(container) == 0)
								continue;
							if (add_edge(OriginEdge{container, st.src, st.order, true, false, 0u}))
								changed = true;
						}
					}
				}
			}
			return adj;
		};

		const AdjMap fwd_adj  = build_effective_adj(false);
		const AdjMap full_adj = m_backedge_ranges.empty() ? fwd_adj : build_effective_adj(true);

		std::unordered_set<std::uint64_t> reported;
		auto diag_key = [](const SourceSpan& s, const void* sym, bool is_write) -> std::uint64_t
		{
			const std::uint64_t h1 =
				(static_cast<std::uint64_t>(s.begin.offset) << 32) ^ s.end.offset;
			const std::uint64_t h2 =
				static_cast<std::uint64_t>(reinterpret_cast<std::uintptr_t>(sym));
			return h1 ^ (h2 * 11400714819323198485ull) ^ (is_write ? 1ull : 0ull);
		};

		for (const FrameAccess& access: m_frame_accesses)
		{
			// Symbols already checked during the forward declaration-point pass vs
			// symbols reachable at the effective execution order (including scope-exit
			// `defer`, indirect `StoreThrough` writes, and merged backedge SCCs).
			const auto forward_only =
				expand_roots_with_adj(access.direct_roots, fwd_adj, false, access.decl_order);
			const auto full_roots =
				expand_roots_with_adj(access.direct_roots, full_adj, true, access.order);
			for (const ParameterSymbol& p: m_current_function->parameters)
			{
				if (full_roots.count(p.symbol) == 0 || forward_only.count(p.symbol) != 0)
					continue;
				if (access.is_write)
				{
					if ((!access.requires_out_or_view || p.out || access.through_view)
					    && m_allowed_modifies.count(p.symbol) == 0
					    && reported.insert(diag_key(access.span, p.symbol, true)).second)
						AddError(
							access.span,
							"cannot modify parameter `" + p.name + "` not listed in `modifies`"
						);
				}
				else
				{
					if (m_allowed_reads.count(p.symbol) == 0
					    && reported.insert(diag_key(access.span, p.symbol, false)).second)
						AddError(
							access.span,
							"cannot read parameter `" + p.name + "` not listed in `reads`"
						);
				}
			}
		}
	}

	void TypeChecker::ValidateBackedgeDisjointness()
	{
		if (!m_current_function || m_disjoint_calls.empty()
		    || (m_origin_edges.empty() && m_slice_origin_edges.empty()))
			return;
		bool has_defer_call = false;
		for (const DisjointCallRecord& dc: m_disjoint_calls)
			if (dc.is_defer)
			{
				has_defer_call = true;
				break;
			}
		bool has_storage_edge = false;
		for (const OriginEdge& edge: m_origin_edges)
			if (edge.is_store_through || edge.is_store_into_storage)
			{
				has_storage_edge = true;
				break;
			}
		for (const OriginEdge& edge: m_slice_origin_edges)
			if (edge.is_store_into_storage)
			{
				has_storage_edge = true;
				break;
			}
		if (m_backedge_ranges.empty() && !has_defer_call && !has_storage_edge)
			return;

		std::vector<std::pair<std::uint32_t, std::uint32_t>> merged = m_backedge_ranges;
		std::sort(merged.begin(), merged.end());
		std::vector<std::pair<std::uint32_t, std::uint32_t>> sccs;
		for (const auto& [lo, hi]: merged)
		{
			if (!sccs.empty() && lo <= sccs.back().second)
				sccs.back().second = std::max(sccs.back().second, hi);
			else
				sccs.emplace_back(lo, hi);
		}
		auto reaches = [&](std::uint32_t from_order, std::uint32_t to_order) -> bool
		{
			if (from_order <= to_order)
				return true;
			for (const auto& [lo, hi]: sccs)
				if (lo <= from_order && from_order <= hi && lo <= to_order && to_order <= hi)
					return true;
			return false;
		};

		for (const DisjointCallRecord& rec: m_disjoint_calls)
		{
			if (!rec.call || !rec.function || m_reported_disjoint_calls.count(rec.call) != 0)
				continue;
			// Build backedge-closed and StoreThrough-closed origin map for edges
			// reachable at `rec.order`.
			std::unordered_map<const void*, std::unordered_set<const void*>> closed;
			for (const OriginEdge& edge: m_origin_edges)
				if (!edge.is_store_through && reaches(edge.order, rec.order))
					closed[edge.dst].insert(edge.src);
			bool changed = true;
			for (std::size_t iter = 0; changed && iter <= m_origin_edges.size() + 4; ++iter)
			{
				changed = false;
				for (const OriginEdge& edge: m_origin_edges)
				{
					if (!reaches(edge.order, rec.order))
						continue;
					if (edge.is_store_through)
					{
						std::unordered_set<const void*> targets;
						if (m_view_container_symbols.count(edge.dst) != 0)
							targets.insert(edge.dst);
						if (const auto dit = closed.find(edge.dst); dit != closed.end())
							for (const void* c: dit->second)
								if (m_view_container_symbols.count(c) != 0)
									targets.insert(c);
						for (const void* container: targets)
						{
							if (container != edge.src && closed[container].insert(edge.src).second)
								changed = true;
							if (const auto sit = closed.find(edge.src); sit != closed.end())
								for (const void* root: sit->second)
									if (container != root && closed[container].insert(root).second)
										changed = true;
						}
						continue;
					}
					const auto sit = closed.find(edge.src);
					if (sit == closed.end())
						continue;
					auto& dst_set = closed[edge.dst];
					for (const void* root: sit->second)
						if (dst_set.insert(root).second)
							changed = true;
				}
			}
			std::unordered_map<const void*, std::unordered_set<const void*>> closed_slice;
			for (const OriginEdge& edge: m_slice_origin_edges)
				if (reaches(edge.order, rec.order))
					closed_slice[edge.dst].insert(edge.src);
			CheckCallDisjointness(*rec.call, *rec.function, &closed, &closed_slice);
		}
	}

	void TypeChecker::ValidateLinearGotos()
	{
		for (const GotoLinearSnapshot& snap: m_goto_linear_snapshots)
		{
			const auto lit = m_label_linear_states.find(snap.target);
			if (lit == m_label_linear_states.end())
				continue;
			const auto& label_states = lit->second;
			const std::size_t target_offset = snap.target->span.begin.offset;
			auto check_sym = [&](const void* sym, const LinearBinding* g_b, const LinearBinding* l_b)
			{
				(void)sym;
				const LinearBinding& ref = g_b ? *g_b : *l_b;
				if (ref.decl_scope > 2 && ref.span.begin.offset > target_offset)
					return;
				const LinearState gs = g_b ? g_b->state : LinearState::Consumed;
				const LinearState ls = l_b ? l_b->state : LinearState::Consumed;
				if (gs != ls)
				{
					AddError(
						snap.span,
						"linear variable `" + ref.name + "` has inconsistent state across `goto "
							+ snap.label_name + "`",
						"all paths reaching label `" + snap.label_name
							+ "` must agree on whether each linear handle is live, deferred, or "
							  "consumed"
					);
				}
			};
			std::unordered_set<const void*> seen;
			for (const auto& [sym, gb]: snap.states)
			{
				seen.insert(sym);
				const auto it = label_states.find(sym);
				check_sym(sym, &gb, it != label_states.end() ? &it->second : nullptr);
			}
			for (const auto& [sym, lb]: label_states)
			{
				if (seen.count(sym) == 0)
					check_sym(sym, nullptr, &lb);
			}
		}
	}

	void TypeChecker::ValidateOldSubtree(const Expr* expression)
	{
		if (!expression)
			return;
		if (expression->kind == Expr::Kind::Index)
		{
			AddError(
				expression->span,
				"`old(...)` cannot index slices, arrays, or pointers",
				"bind the pre-state element to a local variable before mutating the buffer"
			);
			return;
		}
		if (expression->kind == Expr::Kind::Unary && expression->text == "*")
		{
			AddError(
				expression->span,
				"`old(...)` cannot dereference pointers",
				"bind the pre-state pointee value to a local variable before mutating memory"
			);
			return;
		}
		if (expression->kind == Expr::Kind::Call)
		{
			for (const auto& argument: expression->arguments)
			{
				if (!argument)
					continue;
				const ExpressionInfo* ai = m_model.Get(argument.get());
				if (ai
				    && (TypeContainsSliceOrPointer(ai->type)
				        || ai->type.kind == Type::Kind::Array
				        || ai->type.kind == Type::Kind::DynamicArray))
				{
					AddError(
						expression->span,
						"`old(...)` cannot call a function on a slice, array, or pointer",
						"bind the pre-state value to a local variable before mutating memory"
					);
					return;
				}
			}
		}
		if (expression->kind == Expr::Kind::Name)
		{
			const ExpressionInfo* info = m_model.Get(expression);
			if (info && info->symbol && m_current_function)
			{
				if (info->symbol == m_current_function->result_symbol)
				{
					AddError(
						expression->span,
						"`old(...)` cannot reference `result`",
						"`result` is the function return value, not an entry value"
					);
					return;
				}
				const auto scope_it = m_var_decl_scope.find(info->symbol);
				if (scope_it != m_var_decl_scope.end() && scope_it->second > 1)
				{
					AddError(
						expression->span,
						"`old(...)` cannot reference local variable `" + expression->text + "`",
						"`old(...)` may only reference function parameters and global constants"
					);
					return;
				}
			}
			return;
		}
		ValidateOldSubtree(expression->first.get());
		ValidateOldSubtree(expression->second.get());
		ValidateOldSubtree(expression->third.get());
		for (const auto& argument: expression->arguments)
			ValidateOldSubtree(argument.get());
		for (const auto& item: expression->initializers)
			ValidateOldSubtree(item.value.get());
	}

	void TypeChecker::CheckTypeAliases(const Module& module, const std::string& import_alias)
	{
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::TypeAlias || !declaration->type_alias)
				continue;
			const TypeAliasDecl& alias = *declaration->type_alias;
			if (!alias.predicate)
				continue;
			const std::string key =
				import_alias.empty() ? alias.name : import_alias + "." + alias.name;
			const auto found = m_model.type_aliases.find(key);
			if (found == m_model.type_aliases.end() || found->second.base_type.IsError())
				continue;
			PushScope();
			const Type self_type = found->second.base_type.WithoutRefinement();
			m_scopes.back().emplace("self", Variable{self_type, &alias, false});
			if (self_type.IsSequence())
				m_scopes.back().emplace(
					"len",
					Variable{Type::Integer(64, false, "usize"), &alias.base_type, false}
				);
			++m_contract_depth;
			const Type     bool_type = Type::Bool();
			ExpressionInfo condition = CheckExpression(*alias.predicate, &bool_type);
			if (condition.type.WithoutSecret() != Type::Bool() && !condition.type.IsError())
				AddError(
					alias.predicate->span,
					"type refinement `where` predicate must have type bool",
					"got " + condition.type.ToString()
				);
			if (!ContractExpressionsArePure(alias.predicate.get()))
				AddError(
					alias.predicate->span,
					"type refinement `where` predicate must be pure"
				);
			--m_contract_depth;
			PopScope();
		}
	}

	void TypeChecker::CheckStructInvariants(const Module& module, const std::string& import_alias)
	{
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Struct || !declaration->structure)
				continue;
			const StructDecl& structure = *declaration->structure;
			const std::string key =
				import_alias.empty() ? structure.name : import_alias + "." + structure.name;
			const auto found = m_model.structs.find(key);
			if (found == m_model.structs.end() || structure.invariants.empty())
				continue;
			PushScope();
			for (std::size_t index = 0; index < structure.fields.size(); ++index)
			{
				const StructField& field = structure.fields[index];
				if (index < found->second.fields.size())
					m_scopes.back().emplace(
						field.name,
						Variable{found->second.fields[index].type, &field, false}
					);
			}
			++m_contract_depth;
			const Type bool_type = Type::Bool();
			for (const auto& invariant: structure.invariants)
			{
				ExpressionInfo condition = CheckExpression(*invariant, &bool_type);
				if (condition.type.WithoutSecret() != Type::Bool() && !condition.type.IsError())
					AddError(
						invariant->span,
						"struct `invariant` expression must have type bool",
						"got " + condition.type.ToString()
					);
				if (!ContractExpressionsArePure(invariant.get()))
					AddError(
						invariant->span,
						"struct `invariant` expression must be pure and call-free"
					);
			}
			--m_contract_depth;
			PopScope();
		}
	}

	bool TypeChecker::ContractStatementsArePure(const Stmt* statement)
	{
		if (!statement)
			return true;
		if (statement->kind == Stmt::Kind::While || statement->kind == Stmt::Kind::RangeFor
		    || statement->kind == Stmt::Kind::CFor || statement->kind == Stmt::Kind::Goto
		    || statement->kind == Stmt::Kind::Label || statement->kind == Stmt::Kind::Defer)
			return false;
		if (statement->array_extent)
		{
			const auto it = m_model.statement_types.find(statement);
			if (it == m_model.statement_types.end() || it->second.kind == Type::Kind::DynamicArray)
				return false;
		}
		if (statement->kind == Stmt::Kind::Assignment && statement->condition
		    && statement->condition->kind != Expr::Kind::Name)
			return false;
		if (!ContractExpressionsArePure(statement->expression.get())
		    || !ContractExpressionsArePure(statement->condition.get()))
			return false;
		for (const auto& invariant: statement->invariants)
			if (!ContractExpressionsArePure(invariant.get()))
				return false;
		for (const auto& pattern: statement->patterns)
			if (!ContractExpressionsArePure(pattern.get()))
				return false;
		for (const auto& child: statement->statements)
			if (!ContractStatementsArePure(child.get()))
				return false;
		for (const auto& arm: statement->arms)
			if (!ContractStatementsArePure(arm.get()))
				return false;
		return ContractStatementsArePure(statement->initializer.get())
		    && ContractStatementsArePure(statement->iteration.get())
		    && ContractStatementsArePure(statement->then_branch.get())
		    && ContractStatementsArePure(statement->else_branch.get());
	}

	void TypeChecker::CheckFunction(const FunctionDecl& function, const std::string& symbol_key)
	{
		const std::string key   = symbol_key.empty() ? function.name : symbol_key;
		const auto        found = m_model.functions.find(key);
		if (found == m_model.functions.end())
		{
			return;
		}
		m_current_function = &found->second;
		m_wrapping_depth   = 0;
		m_labels.clear();
		m_gotos.clear();
		m_var_decl_scope.clear();
		m_var_lifetime.clear();
		m_var_min_pointee_scope.clear();
		m_var_min_pointee_order.clear();
		m_lifetime_edges.clear();
		m_linear_states.clear();
		m_loop_scope_depths.clear();
		m_loop_entry_states.clear();
		m_loop_break_states.clear();
		m_defer_depth             = 0;
		m_defer_scope_depth       = 0;
		m_defer_loop_depth        = 0;
		m_ensures_depth           = 0;
		m_assert_depth            = 0;
		m_old_depth               = 0;
		m_allowed_modifies.clear();
		m_allowed_reads.clear();
		m_view_param_origins.clear();
		m_slice_origins.clear();
		m_view_container_symbols.clear();
		m_address_taken_symbols.clear();
		m_var_decl_order.clear();
		m_local_arrays.clear();
		m_origin_edges.clear();
		m_slice_origin_edges.clear();
		m_frame_accesses.clear();
		m_disjoint_calls.clear();
		m_reported_disjoint_calls.clear();
		m_label_order.clear();
		m_goto_orders.clear();
		m_backedge_ranges.clear();
		m_backward_goto_ranges.clear();
		m_label_linear_states.clear();
		m_goto_linear_snapshots.clear();
		m_stmt_order = 0;
		m_active_target_features.clear();
		for (const std::string& feat: m_check_options.target_features)
			m_active_target_features.insert(feat);
		for (const std::string& feat: m_current_function->target_features)
			m_active_target_features.insert(feat);
		ExpandTargetFeatureSet(m_active_target_features);
		m_base_target_features = m_active_target_features;
		if (!m_current_function->target_features.empty()
		    && (m_current_function->export_linkage != ExportLinkage::None
		        || m_current_function->is_extern))
		{
			auto has_vec = [&](auto& self, const Type& t) -> bool
			{
				if (t.IsVector() || t.IsVectorMask())
					return true;
				if ((t.kind == Type::Kind::Array || t.kind == Type::Kind::DynamicArray)
				    && t.element)
					return self(self, *t.element);
				if (t.kind == Type::Kind::Struct)
				{
					const auto it = m_model.structs.find(t.name);
					if (it != m_model.structs.end())
						for (const StructFieldSymbol& f: it->second.fields)
							if (self(self, f.type))
								return true;
				}
				return false;
			};
			if (has_vec(has_vec, m_current_function->return_type))
				AddError(
					function.span,
					"`export c` / `extern` function with `target_feature(...)` cannot return SIMD "
					"vectors by value across the C ABI",
					"return through an `out` parameter or slice instead"
				);
			for (std::size_t pi = 0; pi < m_current_function->parameters.size(); ++pi)
			{
				const ParameterSymbol& p = m_current_function->parameters[pi];
				if (!p.out && has_vec(has_vec, p.type))
					AddError(
						pi < function.parameters.size() ? function.parameters[pi].span
						                                : function.span,
						"`export c` / `extern` function with `target_feature(...)` cannot pass "
						"SIMD vectors by value across the C ABI",
						"pass via slice or `out` parameter instead"
					);
			}
		}
		m_enforce_modifies       = m_current_function->has_modifies;
		m_enforce_reads          = m_current_function->has_reads;
		m_in_plain_assign_target = false;
		m_in_lemma               = m_current_function->is_lemma;
		m_in_expression_stmt     = false;
		m_linear_terminated      = false;
		m_checking_assignment_lhs = false;
		for (std::size_t pi = 0; pi < m_current_function->parameters.size(); ++pi)
		{
			const void* psym = m_current_function->parameters[pi].symbol;
			if (m_current_function->ModifiesParam(pi))
				m_allowed_modifies.insert(psym);
			if (m_current_function->ReadsParam(pi))
				m_allowed_reads.insert(psym);
		}
		for (const void* gsym: m_current_function->reads_globals)
			m_allowed_reads.insert(gsym);
		ValidateJumps(function);
		PushScope();
		for (std::size_t pi = 0; pi < m_current_function->parameters.size(); ++pi)
		{
			const ParameterSymbol& parameter = m_current_function->parameters[pi];
			const SourceSpan       param_span =
				pi < function.parameters.size() ? function.parameters[pi].span : function.span;
			m_var_decl_scope[parameter.symbol]        = 1;
			m_var_decl_order[parameter.symbol]        = 0;
			m_var_lifetime[parameter.symbol]          = 1;
			m_var_min_pointee_scope[parameter.symbol] = 1;
			if (parameter.out || TypeContainsSliceOrPointer(parameter.type))
				m_view_container_symbols.insert(parameter.symbol);
			const bool is_linear = TypeContainsConsume(parameter.type);
			const bool binding_const =
				parameter.is_const && parameter.type.kind != Type::Kind::Pointer;
			const bool is_mutable =
				parameter.out
				|| (!binding_const && parameter.type.kind != Type::Kind::Slice
				    && (!is_linear || parameter.is_consume));
			if (is_linear)
			{
				const LinearState init_state =
					!parameter.is_consume                   ? LinearState::Borrowed
					: parameter.type.kind == Type::Kind::Struct ? LinearState::SinkParam
					                                            : LinearState::Live;
				RegisterLinearBinding(
					parameter.symbol,
					parameter.name,
					parameter.type,
					param_span,
					1,
					init_state
				);
			}
			if (!m_scopes.back()
			         .emplace(
						 parameter.name,
						 Variable{parameter.type, parameter.symbol, is_mutable, 1}
					 )
			         .second)
			{
				AddError(function.span, "duplicate parameter `" + parameter.name + "`");
			}
		}
		for (const auto& contract: function.contracts)
		{
			++m_contract_depth;
			const Type     bool_type = Type::Bool();
			ExpressionInfo condition = CheckExpression(*contract, &bool_type);
			--m_contract_depth;
			if (condition.type.WithoutSecret() != Type::Bool() && !condition.type.IsError())
			{
				AddError(
					contract->span,
					"`requires` expression must have type bool",
					"got " + condition.type.ToString()
				);
			}
		}
		if (!function.ensures.empty())
		{
			PushScope();
			if (m_current_function->return_type.kind != Type::Kind::Void
			    && !m_current_function->return_type.IsError())
				m_scopes.back().emplace(
					"result",
					Variable{
						m_current_function->return_type,
						m_current_function->result_symbol,
						false,
						1
					}
				);
			++m_contract_depth;
			++m_ensures_depth;
			const Type bool_type = Type::Bool();
			for (const auto& ensure: function.ensures)
			{
				if (!ensure)
					continue;
				ExpressionInfo condition = CheckExpression(*ensure, &bool_type);
				if (condition.type.WithoutSecret() != Type::Bool() && !condition.type.IsError())
					AddError(
						ensure->span,
						"`ensures` expression must have type bool",
						"got " + condition.type.ToString()
					);
			}
			--m_ensures_depth;
			--m_contract_depth;
			PopScope();
		}
		if (function.decreases)
		{
			++m_contract_depth;
			ExpressionInfo measure = CheckExpression(*function.decreases);
			--m_contract_depth;
			if (measure.type.kind == Type::Kind::UntypedInteger)
			{
				const Type usize_type = Type::Integer(64, false, "usize");
				MakeAssignable(*function.decreases, measure, usize_type, "`decreases` measure");
			}
			if (!measure.type.IsError() && !measure.type.IsConcreteInteger())
				AddError(
					function.decreases->span,
					"`decreases` measure must have an integer type",
					"got " + measure.type.ToString()
				);
		}
		if (function.body)
		{
			if (function.is_spec)
			{
				if (!ContractStatementsArePure(function.body.get()))
					AddError(
						function.span,
						"`spec` function body must be pure and free of loops, jumps, and mutations"
					);
				++m_contract_depth;
			}
			CheckStatement(*function.body);
			if (function.is_spec)
				--m_contract_depth;
			if (!m_linear_terminated)
				CheckLinearExitScope(1, function.span, "function exit");
			for (const auto& [label_stmt, goto_order]: m_goto_orders)
			{
				const auto lit = m_label_order.find(label_stmt);
				if (lit != m_label_order.end() && lit->second < goto_order)
				{
					m_backedge_ranges.emplace_back(lit->second, goto_order);
					m_backward_goto_ranges.emplace_back(lit->second, goto_order);
				}
			}
			ValidateLinearGotos();
			ValidateLifetimes();
			ValidateFrames();
			ValidateBackedgeDisjointness();
			if (m_current_function->return_type.kind != Type::Kind::Void
			    && !Terminates(function.body.get()))
			{
				AddError(
					function.span,
					"not every path in `" + function.name + "` returns a value"
				);
			}
		}
		PopScope();
		m_current_function = nullptr;
		m_wrapping_depth   = 0;
		m_unsafe_depth     = 0;
		m_contract_depth   = 0;
		m_in_lemma         = false;
	}

	void TypeChecker::CollectJumps(const Stmt& statement, bool label_allowed)
	{
		if (statement.kind == Stmt::Kind::Label)
		{
			if (!label_allowed)
				AddError(
					statement.span,
					"label `" + statement.name + "` is nested inside structured control flow",
					"labels must be direct children of the function body so `goto` cannot enter a "
					"nested scope"
				);
			for (const Stmt* previous: m_labels)
				if (previous->name == statement.name)
				{
					AddError(statement.name_span, "duplicate label `" + statement.name + "`");
					break;
				}
			m_labels.push_back(&statement);
		}
		else if (statement.kind == Stmt::Kind::Goto)
			m_gotos.push_back(&statement);

		for (const auto& child: statement.statements)
			CollectJumps(*child, false);
		for (const auto& arm: statement.arms)
			CollectJumps(*arm, false);
		if (statement.initializer)
			CollectJumps(*statement.initializer, false);
		if (statement.iteration)
			CollectJumps(*statement.iteration, false);
		if (statement.then_branch)
			CollectJumps(*statement.then_branch, false);
		if (statement.else_branch)
			CollectJumps(*statement.else_branch, false);
	}

	void TypeChecker::ValidateJumps(const FunctionDecl& function)
	{
		if (!function.body)
			return;
		if (function.body->kind == Stmt::Kind::Block)
			for (const auto& child: function.body->statements)
				CollectJumps(*child, true);
		else
			CollectJumps(*function.body, false);

		for (const Stmt* jump: m_gotos)
		{
			const Stmt* target = nullptr;
			for (const Stmt* label: m_labels)
				if (label->name == jump->name)
				{
					target = label;
					break;
				}
			if (!target)
			{
				AddError(jump->name_span, "unknown label `" + jump->name + "`");
				continue;
			}
			m_model.jump_targets[jump] = target;
			if (jump->span.begin.offset >= target->span.begin.offset
			    || function.body->kind != Stmt::Kind::Block)
				continue;
			for (const auto& child: function.body->statements)
			{
				if ((child->kind != Stmt::Kind::Variable && child->kind != Stmt::Kind::Defer)
				    || child->span.begin.offset <= jump->span.begin.offset
				    || child->span.begin.offset >= target->span.begin.offset)
					continue;
				AddError(
					jump->span,
					child->kind == Stmt::Kind::Defer
						? "goto to `" + jump->name + "` crosses a `defer` statement"
						: "goto to `" + jump->name + "` crosses initialization of `" + child->name
							  + "`",
					"move the label before the declaration or restructure the control flow"
				);
				break;
			}
		}
	}

	void TypeChecker::CheckStatement(const Stmt& statement)
	{
		CheckDepthGuard depth_guard(m_check_depth);
		if (m_check_depth > kMaxCheckNestingDepth)
		{
			if (!m_depth_error_reported)
			{
				m_depth_error_reported = true;
				AddError(
					statement.span,
					"statement nesting depth exceeds compiler limit of "
						+ std::to_string(kMaxCheckNestingDepth)
				);
			}
			return;
		}
		++m_stmt_order;
		switch (statement.kind)
		{
			case Stmt::Kind::Block:
				{
					const auto saved_features = m_active_target_features;
					PushScope();
					for (const auto& child: statement.statements)
						CheckStatement(*child);
					if (!m_linear_terminated)
						CheckLinearExitScope(CurrentScopeDepth(), statement.span, "scope exit");
					PopScope();
					m_active_target_features = saved_features;
					break;
				}
			case Stmt::Kind::Variable:
				{
					Type type                           = ResolveLocalType(statement);
					m_model.statement_types[&statement] = type;
					if (statement.is_const && !statement.expression)
						AddError(
							statement.span,
							"local `const` declaration requires an initializer"
						);
					if (type.kind == Type::Kind::Void)
						AddError(statement.span, "local variable type cannot be void");
					if (type.kind == Type::Kind::Struct && m_model.structs.count(type.name) != 0
					    && m_model.structs.at(type.name).is_opaque)
						AddError(
							statement.span,
							"opaque foreign struct `" + type.name
								+ "` cannot be instantiated by value",
							"hold a pointer `" + type.name + "*` instead"
						);
					if (type.kind == Type::Kind::Array && !type.IsError()
					    && !ComputeTypeLayout(type, m_model))
						AddError(
							statement.span,
							"fixed array size overflows address space",
							"reduce the array length so element_size * length fits in `isize`"
						);
					if ((type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray)
					    && type.element && TypeContainsConsume(*type.element))
						AddError(
							statement.span,
							"arrays cannot hold linear `consume` types",
							"manage linear handles in individual variables or tagged unions"
						);
					if (type.kind == Type::Kind::DynamicArray && statement.is_const)
						AddError(
							statement.span,
							"runtime-sized automatic arrays cannot be `const`"
						);
					if (type.kind == Type::Kind::DynamicArray && statement.expression)
						AddError(
							statement.expression->span,
							"runtime-sized array initializers are not implemented",
							"the automatic array is zero-initialized"
						);
					if (type.kind == Type::Kind::DynamicArray
					    && (TypeContainsInvariants(type) || TypeContainsSlice(type)
					        || TypeContainsNonZeroEnum(type)))
						AddError(
							statement.span,
							"runtime-sized array elements cannot require struct invariants, "
							"non-zero closed enums, or slices",
							"zero-initialized runtime arrays cannot establish struct invariants, "
							"valid non-zero enum cases, or non-null views"
						);
					else if (!statement.expression && type.kind == Type::Kind::Slice)
						AddError(
							statement.span,
							"local slice variable `" + statement.name
								+ "` requires an explicit initializer"
						);
					else if (!statement.expression && type.kind == Type::Kind::Union)
						AddError(
							statement.span,
							"tagged union variable `" + statement.name
								+ "` requires an explicit initializer"
						);
					else if (!statement.expression && TypeContainsSlice(type))
						AddError(
							statement.span,
							"variable of type `" + type.ToString()
								+ "` contains a slice and requires an explicit initializer"
						);
					else if (!statement.expression && TypeContainsConsume(type))
						AddError(
							statement.span,
							"linear variable `" + statement.name
								+ "` requires an explicit initializer"
						);
					else if (!statement.expression && TypeContainsInvariants(type))
						AddError(
							statement.span,
							"variable of type `" + type.ToString()
								+ "` contains struct invariants and requires an explicit "
								  "initializer"
						);
					else if (!statement.expression && TypeContainsNonZeroEnum(type))
						AddError(
							statement.span,
							"variable of type `" + type.ToString()
								+ "` contains a closed enum without a `0` case and requires an "
								  "explicit initializer"
						);
					if (statement.else_branch && type.kind != Type::Kind::DynamicArray)
						AddError(
							statement.else_branch->span,
							"`else` allocation handler is only valid on runtime-sized arrays"
						);
					if (type.kind == Type::Kind::DynamicArray && !statement.else_branch
					    && m_check_options.forbid_abort_alloc)
						AddError(
							statement.span,
							"infallible runtime-sized array allocation is forbidden by "
							"`--no-abort-alloc`",
							"add an explicit `else { return ...; }` handler to handle allocation "
							"failure without `abort()`"
						);
					if (statement.expression)
					{
						ExpressionInfo value = CheckExpression(
							*statement.expression,
							type.kind == Type::Kind::DynamicArray ? nullptr : &type
						);
						if (type.kind != Type::Kind::DynamicArray)
						{
							MakeAssignable(
								*statement.expression,
								value,
								type,
								"variable initializer"
							);
							if (TypeContainsConsume(type))
								ConsumeLinearExpr(*statement.expression);
						}
					}
					if (type.kind == Type::Kind::DynamicArray && statement.else_branch)
					{
						const auto saved_linear_states     = m_linear_states;
						const bool saved_linear_terminated = m_linear_terminated;
						CheckStatement(*statement.else_branch);
						if (!StatementAlwaysDiverges(statement.else_branch.get()))
							AddError(
								statement.else_branch->span,
								"allocation `else` handler must exit the current scope",
								"end the handler with `return`, `break`, `continue`, or `goto` so "
								"execution cannot proceed with an unallocated array"
							);
						m_linear_states     = saved_linear_states;
						m_linear_terminated = saved_linear_terminated;
					}
					if (m_scopes.empty())
						PushScope();
					const std::uint32_t scope_depth = CurrentScopeDepth();
					m_var_decl_scope[&statement]    = scope_depth;
					m_var_decl_order[&statement]    = m_stmt_order;
					if (type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray)
						m_local_arrays.insert(&statement);
					m_var_lifetime[&statement]      = 0;
					if (TypeContainsSliceOrPointer(type))
						m_view_container_symbols.insert(&statement);
					if (statement.expression && TypeContainsSliceThroughPointers(type))
						RecordViewFlow(&statement, *statement.expression, statement.span, false);
					if (statement.expression && TypeContainsSliceOrPointer(type))
						RecordOriginFlow(&statement, statement.expression.get());
					if (type.kind == Type::Kind::Slice)
						RecordSliceOriginFlow(&statement, statement.expression.get());
					if (TypeContainsConsume(type))
						RegisterLinearBinding(
							&statement,
							statement.name,
							type,
							statement.span,
							scope_depth,
							LinearState::Live
						);
					if (m_scopes.back().count(statement.name) != 0)
					{
						AddError(
							statement.span,
							"duplicate local declaration `" + statement.name + "`"
						);
					}
					else
					{
						std::optional<bool> var_comptime;
						if (statement.is_const && statement.expression && type == Type::Bool())
						{
							if (const ExpressionInfo* init_info =
							        m_model.Get(statement.expression.get()))
								var_comptime = init_info->comptime_bool;
						}
						m_scopes.back().emplace(
							statement.name,
							Variable{
								type,
								&statement,
								!statement.is_const,
								scope_depth,
								var_comptime,
							}
						);
					}
					break;
				}
			case Stmt::Kind::Expression:
				if (statement.expression)
				{
					const bool prev_expr_stmt = m_in_expression_stmt;
					m_in_expression_stmt      = statement.expression->kind == Expr::Kind::Call;
					ExpressionInfo value      = CheckExpression(*statement.expression);
					m_in_expression_stmt      = prev_expr_stmt;
					if (value.type.kind == Type::Kind::UntypedFloat)
						MakeAssignable(
							*statement.expression,
							value,
							Type::Float(64),
							"an expression statement"
						);
					if (TypeContainsConsume(value.type))
						AddError(
							statement.expression->span,
							"linear value of type `" + value.type.ToString()
								+ "` cannot be discarded",
							"bind it to a variable and pass it to a `consume` parameter or `defer`"
						);
					else
					{
						bool must_use_violation = TypeIsMustUse(value.type);
						std::string must_use_what =
							"value of `must_use` type `" + value.type.ToString() + "`";
						if (statement.expression->kind == Expr::Kind::Call)
						{
							const auto call_it =
								m_model.resolved_calls.find(statement.expression.get());
							if (call_it != m_model.resolved_calls.end())
							{
								const auto fn_it = m_model.functions.find(call_it->second);
								if (fn_it != m_model.functions.end() && fn_it->second.is_must_use)
								{
									must_use_violation = true;
									must_use_what = "return value of `must_use` function `"
									              + fn_it->second.name + "`";
								}
							}
						}
						if (must_use_violation && !value.type.IsError())
							AddError(
								statement.expression->span,
								must_use_what + " cannot be discarded",
								"bind the result to a variable, return it, or explicitly discard "
								"with `_ = ...;`"
							);
					}
					if (!ExpressionMayHaveSideEffects(statement.expression.get())
					    && !value.type.IsError())
					{
						if (value.type.kind == Type::Kind::UntypedInteger)
							RequireConcreteInteger(
								*statement.expression,
								value,
								"an expression statement"
							);
						else
							AddError(
								statement.expression->span,
								"expression statement has no effect",
								"only function calls, assignments, and `++`/`--` are allowed as "
								"statements"
							);
					}
				}
				break;
			case Stmt::Kind::Assignment:
				{
					if (!statement.condition)
						break;
					// Explicit discard statement `_ = expr;` satisfies `must_use` while still
					// forbidding linear `consume` discards.
					if (statement.operation == "=" && statement.condition->kind == Expr::Kind::Name
					    && statement.condition->text == "_")
					{
						if (statement.expression)
						{
							ExpressionInfo value = CheckExpression(*statement.expression);
							if (TypeContainsConsume(value.type))
								AddError(
									statement.expression->span,
									"linear value of type `" + value.type.ToString()
										+ "` cannot be discarded with `_`",
									"bind it to a variable and pass it to a `consume` parameter or "
									"`defer`"
								);
							else if (value.type.kind == Type::Kind::UntypedInteger)
								RequireConcreteInteger(
									*statement.expression,
									value,
									"a discard statement"
								);
							else if (value.type.kind == Type::Kind::UntypedFloat)
								MakeAssignable(
									*statement.expression,
									value,
									Type::Float(64),
									"a discard statement"
								);
						}
						break;
					}
					const bool replacing_name =
						statement.operation == "=" && statement.condition->kind == Expr::Kind::Name;
					const bool prev_lhs       = m_checking_assignment_lhs;
					const bool prev_plain_tgt = m_in_plain_assign_target;
					if (replacing_name)
						m_checking_assignment_lhs = true;
					if (statement.operation == "=")
						m_in_plain_assign_target = true;
					ExpressionInfo target     = CheckExpression(*statement.condition);
					m_checking_assignment_lhs = prev_lhs;
					m_in_plain_assign_target  = prev_plain_tgt;
					if (m_enforce_modifies && m_current_function)
					{
						std::unordered_set<const void*> roots;
						CollectFrameRoots(
							statement.condition.get(),
							m_model,
							m_view_param_origins,
							roots
						);
						const bool through_view = IsIndexOrDerefWrite(statement.condition.get());
						RecordFrameAccess(
							statement.condition.get(),
							statement.condition->span,
							true,
							true,
							through_view
						);
						for (const ParameterSymbol& p: m_current_function->parameters)
						{
							if (roots.count(p.symbol) == 0)
								continue;
							if ((p.out || through_view)
							    && m_allowed_modifies.count(p.symbol) == 0)
								AddError(
									statement.condition->span,
									"cannot modify parameter `" + p.name
										+ "` not listed in `modifies`"
								);
						}
					}
					if (!target.is_lvalue)
					{
						AddError(statement.condition->span, "assignment target is not an lvalue");
					}
					else if (!target.is_mutable)
					{
						AddError(statement.condition->span, "assignment target is not mutable");
					}
					if (replacing_name && target.symbol && TypeContainsConsume(target.type))
					{
						const auto lin_it = m_linear_states.find(target.symbol);
						if (lin_it != m_linear_states.end())
						{
							if (lin_it->second.state == LinearState::Live)
								AddError(
									statement.condition->span,
									"cannot overwrite unconsumed linear variable `"
										+ lin_it->second.name + "`",
									"consume `" + lin_it->second.name + "` before reassigning it"
								);
							else if (lin_it->second.state == LinearState::Deferred)
								AddError(
									statement.condition->span,
									"cannot overwrite linear variable `" + lin_it->second.name
										+ "` scheduled for consumption by `defer`"
								);
						}
					}
					if (target.type.kind == Type::Kind::DynamicArray)
						AddError(
							statement.condition->span,
							"runtime-sized automatic arrays cannot be assigned as whole values",
							"assign elements or pass the array as a temporary slice view"
						);
					if (statement.operation == "++" || statement.operation == "--")
					{
						if (!target.type.IsError() && !target.type.IsConcreteInteger())
							AddError(
								statement.span,
								"increment and decrement require a concrete integer lvalue"
							);
						else if (!target.type.IsError()
						         && !FitsPositiveBits(1, PositiveValueBits(target.type)))
							AddError(
								statement.span,
								"increment and decrement step `1` does not fit "
									+ target.type.ToString()
							);
						break;
					}
					if (!statement.expression)
						break;
					const bool shift_assignment =
						statement.operation == "<<=" || statement.operation == ">>=";
					ExpressionInfo value = CheckExpression(
						*statement.expression,
						shift_assignment ? nullptr : &target.type
					);
					if (shift_assignment)
					{
						if (value.type.is_secret)
							AddError(
								statement.expression->span,
								"shift count cannot be `secret`",
								"shift by a public count or use constant-time `ct_select` over "
								"fixed shifts"
							);
						if (target.type.IsIntegerVector() && target.type.element)
						{
							if (value.type.kind == Type::Kind::UntypedInteger)
								MakeAssignable(
									*statement.expression,
									value,
									*target.type.element,
									"vector shift count"
								);
							const bool scalar_shift_ok =
								value.type.IsConcreteInteger() && !value.type.is_signed;
							const bool vec_shift_ok =
								value.type.IsIntegerVector() && value.type.element
								&& !value.type.element->is_signed
								&& value.type.array_length == target.type.array_length
								&& value.type.element->bit_width == target.type.element->bit_width;
							if (!value.type.IsError() && !scalar_shift_ok && !vec_shift_ok)
								AddError(
									statement.expression->span,
									"vector shift count must be an unsigned integer or matching "
									"unsigned vector"
								);
						}
						else
						{
							if (value.type.kind == Type::Kind::UntypedInteger)
								MakeAssignable(
									*statement.expression,
									value,
									target.type.WithoutSecret(),
									"augmented-assignment shift count"
								);
							if (!value.type.IsError()
							    && (!value.type.IsInteger()
							        || (value.type.IsConcreteInteger() && value.type.is_signed)))
								AddError(
									statement.expression->span,
									"augmented-assignment shift count must be an unsigned integer"
								);
						}
					}
					else
					{
						MakeAssignable(*statement.expression, value, target.type, "assignment");
						if (TypeContainsSliceOrPointer(target.type))
						{
							const bool through_view =
								IsTargetThroughSliceOrPointer(statement.condition.get(), m_model)
								|| IsIndexOrDerefWrite(statement.condition.get());
							const bool is_storage_mutation =
								through_view
								|| statement.condition->kind == Expr::Kind::Index
								|| statement.condition->kind == Expr::Kind::Member;
							const void* direct_root = RegionRoot(statement.condition.get(), m_model);
							std::unordered_set<const void*> dst_roots;
							if (direct_root)
								dst_roots.insert(direct_root);
							if (through_view || !direct_root)
							{
								static const std::unordered_map<
									const void*,
									std::unordered_set<const void*>>
									kEmpty;
								std::unordered_set<const void*> direct_lhs;
								CollectFrameRoots(
									statement.condition.get(),
									m_model,
									kEmpty,
									direct_lhs
								);
								for (const void* r: direct_lhs)
									if (r)
										dst_roots.insert(r);
								std::unordered_set<const void*> expanded_lhs;
								CollectFrameRoots(
									statement.condition.get(),
									m_model,
									m_view_param_origins,
									expanded_lhs
								);
								for (const void* r: expanded_lhs)
									if (r && m_view_container_symbols.count(r) != 0)
										dst_roots.insert(r);
							}
							for (const void* dst_root: dst_roots)
							{
								if (TypeContainsSliceThroughPointers(target.type))
									RecordViewFlow(
										dst_root,
										*statement.expression,
										statement.span,
										false,
										through_view
									);
								RecordOriginFlow(
									dst_root,
									statement.expression.get(),
									statement.condition.get(),
									through_view,
									is_storage_mutation
								);
							}
							if (target.type.kind == Type::Kind::Slice && !through_view
							    && direct_root && statement.condition
							    && statement.condition->kind == Expr::Kind::Name)
								RecordSliceOriginFlow(direct_root, statement.expression.get());
						}
						if (TypeContainsConsume(target.type))
						{
							if (replacing_name && target.symbol)
							{
								ConsumeLinearExpr(*statement.expression);
								const auto lin_it = m_linear_states.find(target.symbol);
								if (lin_it != m_linear_states.end()
								    && lin_it->second.state != LinearState::Borrowed)
									lin_it->second.state = LinearState::Live;
							}
							else
							{
								AddError(
									statement.condition->span,
									"cannot assign linear `consume` value through indexed or "
									"dereferenced storage",
									"store linear handles in local variables rather than "
									"overwriting slice or pointer elements"
								);
							}
						}
					}
					if ((statement.operation == "/=" || statement.operation == "%=")
					    && (target.type.is_secret || value.type.is_secret))
					{
						AddError(
							statement.span,
							"division and remainder are forbidden on `secret` values (hardware "
							"divider is variable-time)",
							"use shifts for powers of two or constant-time Barrett/Montgomery "
							"reduction via `mul_wide_u64` / `umulh_u64`"
						);
					}
					if (statement.operation != "="
					    && (target.type.IsConcreteFloat() || target.type.IsFloatVector()))
					{
						const bool supported =
							statement.operation == "+=" || statement.operation == "-="
							|| statement.operation == "*=" || statement.operation == "/=";
						if (!supported)
							AddError(
								statement.span,
								"floating-point augmented assignment supports only `+=`, `-=`, "
								"`*=`, and `/=`"
							);
					}
					else if (statement.operation != "=" && target.type.WithoutSecret() == Type::Bool())
					{
						const bool supported = statement.operation == "&="
						                    || statement.operation == "|="
						                    || statement.operation == "^=";
						if (!supported)
							AddError(
								statement.span,
								"boolean augmented assignment supports only `&=`, `|=`, and `^=`"
							);
					}
					else if (statement.operation != "=" && target.type.IsVectorMask())
					{
						const bool supported = statement.operation == "&="
						                    || statement.operation == "|="
						                    || statement.operation == "^=";
						if (!supported)
							AddError(
								statement.span,
								"vector mask augmented assignment supports only `&=`, `|=`, and "
								"`^=`"
							);
					}
					else if (statement.operation != "=" && target.type.IsIntegerVector())
					{
						const bool supported =
							statement.operation != "/=" && statement.operation != "%=";
						if (!supported)
							AddError(
								statement.span,
								"integer vector augmented assignment does not support `/=` or `%=`"
							);
					}
					else if (statement.operation != "=" && !target.type.IsConcreteInteger())
					{
						AddError(
							statement.span,
							"augmented assignment requires an integer, floating-point, or vector "
							"lvalue"
						);
					}
					break;
				}
			case Stmt::Kind::Return:
				if (m_defer_depth > 0)
					AddError(statement.span, "`return` is not allowed inside `defer`");
				if (m_current_function == nullptr)
					break;
				if (statement.expression)
				{
					if (m_current_function->return_type.kind == Type::Kind::Void)
					{
						CheckExpression(*statement.expression);
						AddError(
							statement.span,
							"void function cannot return a value",
							"evaluate the expression as a statement and use bare `return;`"
						);
						m_linear_terminated = true;
						break;
					}
					ExpressionInfo value =
						CheckExpression(*statement.expression, &m_current_function->return_type);
					MakeAssignable(
						*statement.expression,
						value,
						m_current_function->return_type,
						"return value"
					);
					if (TypeContainsSliceThroughPointers(m_current_function->return_type))
						RecordViewFlow(nullptr, *statement.expression, statement.span, true);
					if (TypeContainsConsume(m_current_function->return_type))
						ConsumeLinearExpr(*statement.expression);
				}
				else if (m_current_function->return_type.kind != Type::Kind::Void)
				{
					AddError(statement.span, "non-void function must return a value");
				}
				if (m_defer_depth == 0)
					CheckLinearReturn(statement.span);
				m_linear_terminated = true;
				break;
			case Stmt::Kind::If:
				{
					const Type     bool_type = Type::Bool();
					ExpressionInfo condition = CheckExpression(*statement.condition, &bool_type);
					if (condition.type.is_secret)
						AddError(
							statement.condition->span,
							"cannot branch on `secret` condition in `if`",
							"use constant-time `ct_select(cond, a, b)` or `vselect(mask, a, b)` "
							"instead"
						);
					else if (condition.type != Type::Bool() && !condition.type.IsError())
						AddError(statement.condition->span, "if condition must have type bool");
					const auto before_states   = m_linear_states;
					const bool before_term     = m_linear_terminated;
					const auto before_features = m_active_target_features;
					std::vector<std::string> then_features;
					std::vector<std::string> else_features;
					ExtractGuaranteedCpuFeatures(m_model, statement.condition.get(), true, then_features);
					ExtractGuaranteedCpuFeatures(m_model, statement.condition.get(), false, else_features);
					if (!then_features.empty())
					{
						for (const std::string& f: then_features)
							m_active_target_features.insert(f);
						ExpandTargetFeatureSet(m_active_target_features);
					}
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					const auto then_states = m_linear_states;
					const bool then_term   = m_linear_terminated;

					m_linear_states          = before_states;
					m_linear_terminated      = before_term;
					m_active_target_features = before_features;
					if (!else_features.empty())
					{
						for (const std::string& f: else_features)
							m_active_target_features.insert(f);
						ExpandTargetFeatureSet(m_active_target_features);
					}
					if (statement.else_branch)
						CheckStatement(*statement.else_branch);
					const auto else_states = m_linear_states;
					const bool else_term   = m_linear_terminated;

					m_active_target_features = before_features;
					const bool then_always_exits =
						StatementAlwaysExitsWithoutGoto(statement.then_branch.get());
					const bool else_always_exits =
						StatementAlwaysExitsWithoutGoto(statement.else_branch.get());
					if (then_always_exits && !else_always_exits && !else_features.empty())
					{
						for (const std::string& f: else_features)
							m_active_target_features.insert(f);
						ExpandTargetFeatureSet(m_active_target_features);
					}
					else if (else_always_exits && !then_always_exits && !then_features.empty())
					{
						for (const std::string& f: then_features)
							m_active_target_features.insert(f);
						ExpandTargetFeatureSet(m_active_target_features);
					}

					if (then_term && else_term)
					{
						m_linear_terminated = true;
					}
					else if (then_term)
					{
						m_linear_states     = else_states;
						m_linear_terminated = false;
					}
					else if (else_term)
					{
						m_linear_states     = then_states;
						m_linear_terminated = false;
					}
					else
					{
						m_linear_states     = before_states;
						m_linear_terminated = false;
						for (auto& [sym, binding]: m_linear_states)
						{
							const auto t_it = then_states.find(sym);
							const auto e_it = else_states.find(sym);
							if (t_it == then_states.end() || e_it == else_states.end())
								continue;
							if (t_it->second.state != e_it->second.state)
							{
								AddError(
									statement.span,
									"linear variable `" + binding.name
										+ "` is consumed on one branch of `if` but not the other",
									"consume `" + binding.name
										+ "` consistently on every non-returning branch, or use "
										  "`defer`"
								);
								binding.state = LinearState::Consumed;
							}
							else
							{
								binding.state       = t_it->second.state;
								binding.defer_scope = t_it->second.defer_scope;
							}
						}
					}
					break;
				}
			case Stmt::Kind::While:
				{
					const std::uint32_t loop_start = m_stmt_order;
					const Type          bool_type  = Type::Bool();
					ExpressionInfo      condition  = CheckExpression(*statement.condition, &bool_type);
					if (condition.type.is_secret)
						AddError(
							statement.condition->span,
							"cannot loop on `secret` condition in `while`",
							"use a public loop bound with constant-time `ct_select(...)` inside "
							"the body"
						);
					else if (condition.type != Type::Bool() && !condition.type.IsError())
						AddError(statement.condition->span, "while condition must have type bool");
					for (const auto& inv_expr: statement.invariants)
					{
						++m_contract_depth;
						ExpressionInfo invariant = CheckExpression(*inv_expr, &bool_type);
						--m_contract_depth;
						if (invariant.type.WithoutSecret() != Type::Bool()
						    && !invariant.type.IsError())
							AddError(inv_expr->span, "loop invariant must have type bool");
					}
					if ((m_in_lemma || (m_current_function && m_current_function->is_spec))
					    && !statement.decreases)
						AddError(
							statement.span,
							"loops inside a `lemma` or `spec` must declare a `decreases` "
							"termination measure"
						);
					if (statement.decreases)
					{
						++m_contract_depth;
						ExpressionInfo measure = CheckExpression(*statement.decreases);
						--m_contract_depth;
						if (measure.type.kind == Type::Kind::UntypedInteger)
						{
							const Type usize_type = Type::Integer(64, false, "usize");
							MakeAssignable(
								*statement.decreases,
								measure,
								usize_type,
								"`decreases` measure"
							);
						}
						if (!measure.type.IsError() && !measure.type.IsConcreteInteger())
							AddError(
								statement.decreases->span,
								"`decreases` measure must have an integer type",
								"got " + measure.type.ToString()
							);
					}
					const auto entry_states   = m_linear_states;
					const bool entry_term     = m_linear_terminated;
					const auto entry_features = m_active_target_features;
					{
						std::vector<std::string> loop_features;
						ExtractGuaranteedCpuFeatures(
							m_model,
							statement.condition.get(),
							true,
							loop_features
						);
						if (!loop_features.empty())
						{
							for (const std::string& f: loop_features)
								m_active_target_features.insert(f);
							ExpandTargetFeatureSet(m_active_target_features);
						}
					}
					m_loop_scope_depths.push_back(CurrentScopeDepth());
					m_loop_entry_states.push_back(entry_states);
					m_loop_break_states.emplace_back();
					++m_loop_depth;
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					--m_loop_depth;
					m_backedge_ranges.emplace_back(loop_start, m_stmt_order);
					m_active_target_features = entry_features;
					if (!m_linear_terminated)
						for (const auto& [sym, entry]: entry_states)
						{
							const auto cur = m_linear_states.find(sym);
							if (cur != m_linear_states.end() && cur->second.state != entry.state)
								AddError(
									statement.span,
									"outer linear variable `" + entry.name
										+ "` cannot change consumption state across loop "
										  "iterations"
								);
						}
					for (const auto& brk: m_loop_break_states.back())
						for (const auto& [sym, entry]: entry_states)
						{
							const auto cur = brk.find(sym);
							if (cur != brk.end() && cur->second.state != entry.state)
								AddError(
									statement.span,
									"linear variable `" + entry.name
										+ "` is consumed on a `break` path from `while` but not "
										  "on normal exit"
								);
						}
					m_loop_scope_depths.pop_back();
					m_loop_entry_states.pop_back();
					m_loop_break_states.pop_back();
					m_linear_states     = entry_states;
					m_linear_terminated = entry_term;
					break;
				}
			case Stmt::Kind::RangeFor:
				{
					ExpressionInfo sequence  = CheckExpression(*statement.expression);
					Type           loop_type = ResolveType(statement.type);
					if (!sequence.type.IsSequence() || !sequence.type.element)
					{
						AddError(
							statement.expression->span,
							"range-for expression must be an array or slice"
						);
					}
					else if (loop_type != *sequence.type.element)
					{
						AddError(
							statement.type.span,
							"range-for variable has the wrong type",
							"expected " + sequence.type.element->ToString() + ", got "
								+ loop_type.ToString()
						);
					}
					else if (!TypesMatchRefinementCompat(*sequence.type.element, loop_type, true))
					{
						AddError(
							statement.type.span,
							"range-for variable has incompatible refinement type",
							"sequence element is `" + sequence.type.element->ToString()
								+ "`, while loop variable requires `" + loop_type.ToString() + "`"
						);
					}
					if (m_enforce_reads && m_contract_depth == 0 && m_current_function
					    && (sequence.type.kind == Type::Kind::Slice
					        || sequence.type.kind == Type::Kind::Pointer))
					{
						RecordFrameAccess(
							statement.expression.get(),
							statement.expression->span,
							false
						);
						std::unordered_set<const void*> roots;
						CollectFrameRoots(
							statement.expression.get(),
							m_model,
							m_view_param_origins,
							roots
						);
						for (const ParameterSymbol& p: m_current_function->parameters)
							if (roots.count(p.symbol) != 0 && m_allowed_reads.count(p.symbol) == 0)
								AddError(
									statement.expression->span,
									"cannot read parameter `" + p.name
										+ "` not listed in `reads`"
								);
					}
					const auto entry_states = m_linear_states;
					const bool entry_term   = m_linear_terminated;
					PushScope();
					const std::uint32_t loop_scope = CurrentScopeDepth();
					m_var_decl_scope[&statement]   = loop_scope;
					m_var_decl_order[&statement]   = m_stmt_order;
					m_var_lifetime[&statement]     = 0;
					if (TypeContainsSliceOrPointer(loop_type))
						m_view_container_symbols.insert(&statement);
					if (TypeContainsSliceThroughPointers(loop_type))
						RecordViewFlow(&statement, *statement.expression, statement.span, false);
					if (TypeContainsSliceOrPointer(loop_type))
						RecordOriginFlow(&statement, statement.expression.get());
					if (loop_type.kind == Type::Kind::Slice)
						PoisonSliceOrigin(&statement);
					if (m_scopes.back().count(statement.name) != 0)
						AddError(
							statement.span,
							"duplicate loop variable `" + statement.name + "`"
						);
					else
						m_scopes.back().emplace(
							statement.name,
							Variable{loop_type, &statement, false, loop_scope}
						);
					m_loop_scope_depths.push_back(loop_scope);
					m_loop_entry_states.push_back(entry_states);
					m_loop_break_states.emplace_back();
					const std::uint32_t loop_start = m_stmt_order;
					++m_loop_depth;
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					--m_loop_depth;
					m_backedge_ranges.emplace_back(loop_start, m_stmt_order);
					if (!m_linear_terminated)
						for (const auto& [sym, entry]: entry_states)
						{
							const auto cur = m_linear_states.find(sym);
							if (cur != m_linear_states.end() && cur->second.state != entry.state)
								AddError(
									statement.span,
									"outer linear variable `" + entry.name
										+ "` cannot change consumption state across loop "
										  "iterations"
								);
						}
					for (const auto& brk: m_loop_break_states.back())
						for (const auto& [sym, entry]: entry_states)
						{
							const auto cur = brk.find(sym);
							if (cur != brk.end() && cur->second.state != entry.state)
								AddError(
									statement.span,
									"linear variable `" + entry.name
										+ "` is consumed on a `break` path from `for` but not on "
										  "normal exit"
								);
						}
					m_loop_scope_depths.pop_back();
					m_loop_entry_states.pop_back();
					m_loop_break_states.pop_back();
					PopScope();
					m_linear_states     = entry_states;
					m_linear_terminated = entry_term;
					break;
				}
			case Stmt::Kind::CFor:
				{
					PushScope();
					if (statement.initializer)
						CheckStatement(*statement.initializer);
					const std::uint32_t cfor_start = m_stmt_order;
					const Type          bool_type  = Type::Bool();
					if (statement.condition)
					{
						ExpressionInfo condition =
							CheckExpression(*statement.condition, &bool_type);
						if (condition.type.is_secret)
							AddError(
								statement.condition->span,
								"cannot loop on `secret` condition in `for`",
								"use a public loop bound with constant-time `ct_select(...)` "
								"inside the body"
							);
						else if (condition.type != bool_type && !condition.type.IsError())
							AddError(
								statement.condition->span,
								"C-style for-loop condition must have type bool"
							);
					}
					for (const auto& inv_expr: statement.invariants)
					{
						++m_contract_depth;
						ExpressionInfo invariant = CheckExpression(*inv_expr, &bool_type);
						--m_contract_depth;
						if (invariant.type.WithoutSecret() != bool_type
						    && !invariant.type.IsError())
							AddError(inv_expr->span, "loop invariant must have type bool");
					}
					if ((m_in_lemma || (m_current_function && m_current_function->is_spec))
					    && !statement.decreases)
						AddError(
							statement.span,
							"loops inside a `lemma` or `spec` must declare a `decreases` "
							"termination measure"
						);
					if (statement.decreases)
					{
						++m_contract_depth;
						ExpressionInfo measure = CheckExpression(*statement.decreases);
						--m_contract_depth;
						if (measure.type.kind == Type::Kind::UntypedInteger)
						{
							const Type usize_type = Type::Integer(64, false, "usize");
							MakeAssignable(
								*statement.decreases,
								measure,
								usize_type,
								"`decreases` measure"
							);
						}
						if (!measure.type.IsError() && !measure.type.IsConcreteInteger())
							AddError(
								statement.decreases->span,
								"`decreases` measure must have an integer type",
								"got " + measure.type.ToString()
							);
					}
					const auto entry_states   = m_linear_states;
					const bool entry_term     = m_linear_terminated;
					const auto entry_features = m_active_target_features;
					if (statement.condition)
					{
						std::vector<std::string> loop_features;
						ExtractGuaranteedCpuFeatures(
							m_model,
							statement.condition.get(),
							true,
							loop_features
						);
						if (!loop_features.empty())
						{
							for (const std::string& f: loop_features)
								m_active_target_features.insert(f);
							ExpandTargetFeatureSet(m_active_target_features);
						}
					}
					m_loop_scope_depths.push_back(CurrentScopeDepth());
					m_loop_entry_states.push_back(entry_states);
					m_loop_break_states.emplace_back();
					++m_loop_depth;
					if (statement.iteration)
						CheckStatement(*statement.iteration);
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					--m_loop_depth;
					m_backedge_ranges.emplace_back(cfor_start, m_stmt_order);
					m_active_target_features = entry_features;
					if (!m_linear_terminated)
						for (const auto& [sym, entry]: entry_states)
						{
							const auto cur = m_linear_states.find(sym);
							if (cur != m_linear_states.end() && cur->second.state != entry.state)
								AddError(
									statement.span,
									"outer linear variable `" + entry.name
										+ "` cannot change consumption state across loop "
										  "iterations"
								);
						}
					for (const auto& brk: m_loop_break_states.back())
						for (const auto& [sym, entry]: entry_states)
						{
							const auto cur = brk.find(sym);
							if (cur != brk.end() && cur->second.state != entry.state)
								AddError(
									statement.span,
									"linear variable `" + entry.name
										+ "` is consumed on a `break` path from `for` but not on "
										  "normal exit"
								);
						}
					m_loop_scope_depths.pop_back();
					m_loop_entry_states.pop_back();
					m_loop_break_states.pop_back();
					m_linear_states     = entry_states;
					m_linear_terminated = entry_term;
					if (!m_linear_terminated)
						CheckLinearExitScope(CurrentScopeDepth(), statement.span, "for-loop exit");
					PopScope();
					break;
				}
			case Stmt::Kind::Match:
				{
					ExpressionInfo value = CheckExpression(*statement.expression);
					if (value.type.is_secret)
						AddError(
							statement.expression->span,
							"cannot branch on `secret` value in `match`",
							"use constant-time `ct_select(...)` or `vpshufb(...)` instead"
						);
					RequireConcreteInteger(*statement.expression, value, "a match subject");
					if (value.type.kind == Type::Kind::Union)
					{
						const auto union_it = m_model.unions.find(value.type.name);
						if (union_it == m_model.unions.end())
							break;
						const UnionSymbol&                            tagged = union_it->second;
						if (tagged.contains_consume)
							ConsumeLinearExpr(*statement.expression);
						const auto before_match_states   = m_linear_states;
						const bool before_match_term     = m_linear_terminated;
						const auto before_match_features = m_active_target_features;
						std::vector<std::unordered_map<const void*, LinearBinding>> arm_end_states;
						bool all_arms_terminate = !statement.arms.empty();
						std::vector<bool>                             covered(tagged.variants.size(), false);
						std::vector<std::optional<UnionMatchArmInfo>> arm_infos(statement.arms.size());
						bool                                          wildcard = false;
						for (std::size_t index = 0; index < statement.arms.size(); ++index)
						{
							m_linear_states          = before_match_states;
							m_linear_terminated      = before_match_term;
							m_active_target_features = before_match_features;
							if (index >= statement.patterns.size() || !statement.patterns[index])
							{
								if (wildcard)
									AddError(
										statement.span,
										"match contains more than one wildcard arm"
									);
								wildcard = true;
								CheckStatement(*statement.arms[index]);
								if (!m_linear_terminated)
								{
									all_arms_terminate = false;
									arm_end_states.push_back(m_linear_states);
								}
								continue;
							}
							const Expr& pattern = *statement.patterns[index];
							std::string variant_name;
							const Expr* binding_expr = nullptr;
							bool        has_call     = false;
							bool        valid_shape  = false;
							auto resolve_target = [&](const Expr& head) -> bool
							{
								if (head.kind == Expr::Kind::EnumShorthand)
								{
									variant_name = head.text;
									return true;
								}
								if (head.kind == Expr::Kind::Member && head.first
								    && head.first->kind == Expr::Kind::Name)
								{
									if (head.first->text != tagged.name)
									{
										AddError(
											head.span,
											"match pattern union `" + head.first->text
												+ "` does not match subject type `" + tagged.name
												+ "`"
										);
										return false;
									}
									variant_name = head.text;
									return true;
								}
								if (head.kind == Expr::Kind::Member && head.first
								    && head.first->kind == Expr::Kind::Member && head.first->first
								    && head.first->first->kind == Expr::Kind::Name
								    && m_model.import_aliases.count(head.first->first->text) != 0)
								{
									const std::string qname =
										head.first->first->text + "." + head.first->text;
									if (qname != tagged.name)
									{
										AddError(
											head.span,
											"match pattern union `" + qname
												+ "` does not match subject type `" + tagged.name
												+ "`"
										);
										return false;
									}
									variant_name = head.text;
									return true;
								}
								return false;
							};
							if (pattern.kind == Expr::Kind::Call && pattern.first)
							{
								has_call    = true;
								valid_shape = resolve_target(*pattern.first);
								if (valid_shape)
								{
									if (pattern.arguments.size() != 1
									    || !pattern.arguments[0]
									    || pattern.arguments[0]->kind != Expr::Kind::Name)
									{
										AddError(
											pattern.span,
											"union payload pattern must bind a single identifier "
											"such as `.variant(value)` or `.variant(_)`"
										);
										valid_shape = false;
									}
									else
										binding_expr = pattern.arguments[0].get();
								}
							}
							else
								valid_shape = resolve_target(pattern);

							if (!valid_shape)
							{
								if (!HasErrors(m_model.diagnostics))
									AddError(
										pattern.span,
										"invalid match pattern for tagged union `" + tagged.name
											+ "`",
										"use `.variant`, `.variant(name)`, or `_`"
									);
								CheckStatement(*statement.arms[index]);
								continue;
							}
							const auto var_it = tagged.variant_indices.find(variant_name);
							if (var_it == tagged.variant_indices.end())
							{
								AddError(
									pattern.span,
									"union `" + tagged.name + "` has no variant `" + variant_name
										+ "`"
								);
								CheckStatement(*statement.arms[index]);
								continue;
							}
							const UnionVariantSymbol& variant = tagged.variants[var_it->second];
							if (covered[variant.tag])
								AddError(
									pattern.span,
									"duplicate match arm for union variant `" + variant.name + "`"
								);
							covered[variant.tag] = true;
							const bool is_void   = variant.type.kind == Type::Kind::Void;
							if (is_void && has_call)
								AddError(
									pattern.span,
									"void variant `" + variant.name + "` carries no payload"
								);
							else if (!is_void && !has_call)
								AddError(
									pattern.span,
									"variant `" + variant.name + "` carries payload type `"
										+ variant.type.ToString() + "`",
									"bind it with `." + variant.name + "(value)` or discard with `."
										+ variant.name + "(_)`"
								);

							UnionMatchArmInfo arm_info;
							arm_info.tag          = variant.tag;
							arm_info.has_payload  = !is_void;
							arm_info.payload_type = variant.type;
							if (!is_void && binding_expr && binding_expr->text == "_"
							    && TypeContainsConsume(variant.type))
								AddError(
									binding_expr->span,
									"cannot discard linear payload of variant `" + variant.name
										+ "` with `_`",
									"bind the payload to a variable and consume it in this arm"
								);
							PushScope();
							if (!is_void && binding_expr && binding_expr->text != "_")
							{
								const std::uint32_t arm_scope   = CurrentScopeDepth();
								m_var_decl_scope[binding_expr]  = arm_scope;
								m_var_decl_order[binding_expr]  = m_stmt_order;
								m_var_lifetime[binding_expr]    = 0;
								if (TypeContainsSliceOrPointer(variant.type))
									m_view_container_symbols.insert(binding_expr);
								if (TypeContainsSliceThroughPointers(variant.type))
									RecordViewFlow(
										binding_expr,
										*statement.expression,
										binding_expr->span,
										false
									);
								if (TypeContainsSliceOrPointer(variant.type))
									RecordOriginFlow(binding_expr, statement.expression.get());
								if (variant.type.kind == Type::Kind::Slice)
									PoisonSliceOrigin(binding_expr);
								if (TypeContainsConsume(variant.type))
									RegisterLinearBinding(
										binding_expr,
										binding_expr->text,
										variant.type,
										binding_expr->span,
										arm_scope,
										LinearState::Live
									);
								arm_info.binding_name   = binding_expr->text;
								arm_info.binding_symbol = binding_expr;
								m_scopes.back().emplace(
									binding_expr->text,
									Variable{
										variant.type,
										binding_expr,
										TypeContainsConsume(variant.type),
										arm_scope
									}
								);
							}
							arm_infos[index] = std::move(arm_info);
							CheckStatement(*statement.arms[index]);
							if (!m_linear_terminated)
							{
								CheckLinearExitScope(
									CurrentScopeDepth(),
									statement.arms[index]->span,
									"match arm exit"
								);
								all_arms_terminate = false;
								arm_end_states.push_back(m_linear_states);
							}
							PopScope();
						}
						m_active_target_features             = before_match_features;
						m_model.union_match_arms[&statement] = std::move(arm_infos);

						if (wildcard && tagged.contains_consume)
							for (std::size_t idx = 0; idx < tagged.variants.size(); ++idx)
								if (!covered[idx] && TypeContainsConsume(tagged.variants[idx].type))
									AddError(
										statement.span,
										"wildcard `_` arm cannot discard linear variant `."
											+ tagged.variants[idx].name + "` of union `"
											+ tagged.name + "`",
										"match `." + tagged.variants[idx].name
											+ "(value)` explicitly and consume its payload"
									);

						if (all_arms_terminate)
						{
							m_linear_states     = before_match_states;
							m_linear_terminated = true;
						}
						else if (!arm_end_states.empty())
						{
							m_linear_states     = before_match_states;
							m_linear_terminated = false;
							for (auto& [sym, binding]: m_linear_states)
							{
								const auto first_it = arm_end_states.front().find(sym);
								if (first_it == arm_end_states.front().end())
									continue;
								bool mismatch = false;
								for (std::size_t ai = 1; ai < arm_end_states.size(); ++ai)
								{
									const auto other_it = arm_end_states[ai].find(sym);
									if (other_it != arm_end_states[ai].end()
									    && other_it->second.state != first_it->second.state)
									{
										mismatch = true;
										break;
									}
								}
								if (mismatch)
								{
									AddError(
										statement.span,
										"linear variable `" + binding.name
											+ "` is consumed on some `match` arms but not others"
									);
									binding.state = LinearState::Consumed;
								}
								else
								{
									binding.state       = first_it->second.state;
									binding.defer_scope = first_it->second.defer_scope;
								}
							}
						}

						bool exhaustive = wildcard;
						if (!exhaustive)
						{
							exhaustive = true;
							std::string missing;
							for (std::size_t idx = 0; idx < tagged.variants.size(); ++idx)
								if (!covered[idx])
								{
									exhaustive = false;
									if (!missing.empty())
										missing += ", ";
									missing += "." + tagged.variants[idx].name;
								}
							if (!exhaustive)
								AddError(
									statement.span,
									"match on union `" + tagged.name + "` is not exhaustive",
									"missing variant(s): " + missing
								);
						}
						statement.exhaustive = exhaustive;
						break;
					}
					if ((!value.type.IsConcreteInteger() && value.type.kind != Type::Kind::Enum
					     && value.type != Type::Bool())
					    && !value.type.IsError())
						AddError(
							statement.expression->span,
							"match value must be an integer, bool, enum, or union"
						);

					std::vector<std::pair<Int128, Int128>> coverage;
					bool                                   wildcard = false;
					const auto before_match_states   = m_linear_states;
					const bool before_match_term     = m_linear_terminated;
					const auto before_match_features = m_active_target_features;
					std::vector<std::unordered_map<const void*, LinearBinding>> arm_end_states;
					bool all_arms_terminate = !statement.arms.empty();
					for (std::size_t index = 0; index < statement.arms.size(); ++index)
					{
						if (index >= statement.patterns.size() || !statement.patterns[index])
						{
							if (wildcard)
								AddError(
									statement.span,
									"match contains more than one wildcard arm"
								);
							wildcard = true;
						}
						else if (auto bounds = CheckConstantPattern(
									 *statement.patterns[index],
									 &value.type,
									 "match pattern"
								 ))
						{
							const Int128 lower = BoundToWide(bounds->lower, bounds->lower_negative);
							const Int128 upper = BoundToWide(bounds->upper, bounds->upper_negative);
							for (const auto& previous: coverage)
								if (lower <= previous.second && previous.first <= upper)
									AddError(
										statement.patterns[index]->span,
										"overlapping or duplicate match pattern"
									);
							coverage.emplace_back(lower, upper);
						}
						m_linear_states          = before_match_states;
						m_linear_terminated      = before_match_term;
						m_active_target_features = before_match_features;
						CheckStatement(*statement.arms[index]);
						if (!m_linear_terminated)
						{
							all_arms_terminate = false;
							arm_end_states.push_back(m_linear_states);
						}
					}
					m_active_target_features = before_match_features;
					if (all_arms_terminate)
					{
						m_linear_states     = before_match_states;
						m_linear_terminated = true;
					}
					else if (!arm_end_states.empty())
					{
						m_linear_states     = before_match_states;
						m_linear_terminated = false;
						for (auto& [sym, binding]: m_linear_states)
						{
							const auto first_it = arm_end_states.front().find(sym);
							if (first_it == arm_end_states.front().end())
								continue;
							bool mismatch = false;
							for (std::size_t ai = 1; ai < arm_end_states.size(); ++ai)
							{
								const auto other_it = arm_end_states[ai].find(sym);
								if (other_it != arm_end_states[ai].end()
								    && other_it->second.state != first_it->second.state)
								{
									mismatch = true;
									break;
								}
							}
							if (mismatch)
							{
								AddError(
									statement.span,
									"linear variable `" + binding.name
										+ "` is consumed on some `match` arms but not others"
								);
								binding.state = LinearState::Consumed;
							}
							else
							{
								binding.state       = first_it->second.state;
								binding.defer_scope = first_it->second.defer_scope;
							}
						}
					}

					auto covers = [&](Int128 candidate)
					{
						return std::any_of(
							coverage.begin(),
							coverage.end(),
							[candidate](const auto& range)
							{ return range.first <= candidate && candidate <= range.second; }
						);
					};
					bool exhaustive = wildcard;
					if (!exhaustive && value.type == Type::Bool())
						exhaustive = covers(0) && covers(1);
					if (!exhaustive && value.type.kind == Type::Kind::Enum)
					{
						const auto enumeration = m_model.enums.find(value.type.name);
						exhaustive             = enumeration != m_model.enums.end();
						if (enumeration != m_model.enums.end())
						{
							const bool signed_enum =
								enumeration->second.type.element
								&& enumeration->second.type.element->is_signed;
							for (const auto& [name, enum_value]: enumeration->second.cases)
							{
								(void)name;
								const Int128 val =
									signed_enum
										? static_cast<Int128>(static_cast<std::int64_t>(enum_value))
										: static_cast<Int128>(enum_value);
								exhaustive = exhaustive && covers(val);
							}
						}
					}
					if (!exhaustive && value.type.IsConcreteInteger() && value.type.bit_width >= 1
					    && value.type.bit_width <= 64 && !coverage.empty())
					{
						std::sort(coverage.begin(), coverage.end());
						const Int128 minimum =
							value.type.is_signed
								? -static_cast<Int128>(
									  std::uint64_t{1} << (value.type.bit_width - 1)
								  )
								: Int128{0};
						const Int128 maximum = static_cast<Int128>(IntegerMaximum(value.type));
						Int128       next    = minimum;
						bool         reached_maximum = false;
						exhaustive                   = true;
						for (const auto& range: coverage)
						{
							if (range.first > next)
							{
								exhaustive = false;
								break;
							}
							if (range.second >= maximum)
							{
								reached_maximum = true;
								break;
							}
							if (range.second + 1 > next)
								next = range.second + 1;
						}
						exhaustive = exhaustive && reached_maximum;
					}
					statement.exhaustive = exhaustive;
					if (!exhaustive)
						AddError(
							statement.span,
							"match is not exhaustive",
							"add a final `_ => { ... }` arm or cover every value"
						);
					break;
				}
			case Stmt::Kind::Break:
			case Stmt::Kind::Continue:
				if (m_defer_depth > 0 && m_loop_depth <= m_defer_loop_depth)
					AddError(
						statement.span,
						statement.kind == Stmt::Kind::Break
							? "`break` cannot leave a `defer` body"
							: "`continue` cannot leave a `defer` body"
					);
				else if (m_loop_depth == 0)
					AddError(
						statement.span,
						statement.kind == Stmt::Kind::Break ? "`break` used outside a loop"
															: "`continue` used outside a loop"
					);
				else if (!m_loop_scope_depths.empty())
				{
					const char* kw = statement.kind == Stmt::Kind::Break ? "break" : "continue";
					CheckLinearLoopExit(m_loop_scope_depths.back(), statement.span, kw);
					if (statement.kind == Stmt::Kind::Continue && !m_loop_entry_states.empty())
					{
						for (const auto& [sym, entry]: m_loop_entry_states.back())
						{
							const auto cur = m_linear_states.find(sym);
							if (cur != m_linear_states.end() && cur->second.state != entry.state)
								AddError(
									statement.span,
									"outer linear variable `" + entry.name
										+ "` cannot change consumption state before `continue`"
								);
						}
					}
					else if (statement.kind == Stmt::Kind::Break && !m_loop_break_states.empty())
					{
						m_loop_break_states.back().push_back(m_linear_states);
					}
					m_linear_terminated = true;
				}
				break;
			case Stmt::Kind::Goto:
					if (m_in_lemma || (m_current_function && m_current_function->is_spec))
						AddError(
							statement.span,
							"`goto` is not allowed inside a `lemma` or `spec`"
						);
					if (m_defer_depth > 0)
						AddError(statement.span, "`goto` is not allowed inside `defer`");
				else if (const auto target_it = m_model.jump_targets.find(&statement);
				         target_it != m_model.jump_targets.end())
				{
					m_goto_orders.emplace_back(target_it->second, m_stmt_order);
					m_goto_linear_snapshots.push_back(GotoLinearSnapshot{
						target_it->second,
						statement.span,
						statement.name,
						m_linear_states,
					});
					const std::size_t target_offset = target_it->second->span.begin.offset;
					for (const auto& [sym, binding]: m_linear_states)
					{
						(void)sym;
						if (binding.state == LinearState::Live
						    && (binding.decl_scope > 2
						        || binding.span.begin.offset > target_offset))
							AddError(
								statement.span,
								"linear variable `" + binding.name
									+ "` must be consumed before `goto " + statement.name + "`"
							);
					}
				}
				m_linear_terminated = true;
				break;
			case Stmt::Kind::Label:
				if (m_defer_depth > 0)
					AddError(statement.span, "labels are not allowed inside `defer`");
				m_label_order[&statement] = m_stmt_order;
				if (m_linear_terminated)
				{
					for (const GotoLinearSnapshot& snap: m_goto_linear_snapshots)
						if (snap.target == &statement)
						{
							m_linear_states = snap.states;
							break;
						}
				}
				m_label_linear_states[&statement] = m_linear_states;
				m_linear_terminated               = false;
				m_active_target_features          = m_base_target_features;
				break;
			case Stmt::Kind::Wrapping:
				++m_wrapping_depth;
				if (statement.then_branch)
					CheckStatement(*statement.then_branch);
				--m_wrapping_depth;
				break;
			case Stmt::Kind::Unsafe:
				if (m_contract_depth != 0 || m_in_lemma
				    || (m_current_function && m_current_function->is_spec))
					AddError(
						statement.span,
						"`unsafe` blocks are not allowed inside specifications, contracts, or "
						"lemmas"
					);
				++m_unsafe_depth;
				if (statement.then_branch)
					CheckStatement(*statement.then_branch);
				--m_unsafe_depth;
				break;
			case Stmt::Kind::Defer:
				if (m_defer_depth > 0)
				{
					AddError(statement.span, "nested `defer` statements are not allowed");
					break;
				}
				if (statement.then_branch && statement.then_branch->kind == Stmt::Kind::Variable)
				{
					AddError(
						statement.then_branch->span,
						"variable declaration cannot be the direct body of `defer`",
						"wrap it in a block `defer { ... }`"
					);
					break;
				}
				{
					const std::uint32_t prev_scope = m_defer_scope_depth;
					const std::uint32_t prev_loop  = m_defer_loop_depth;
					const bool          prev_term  = m_linear_terminated;
					++m_defer_depth;
					m_defer_scope_depth = CurrentScopeDepth();
					m_defer_loop_depth  = m_loop_depth;
					m_linear_terminated = false;
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					--m_defer_depth;
					m_defer_scope_depth = prev_scope;
					m_defer_loop_depth  = prev_loop;
					m_linear_terminated = prev_term;
				}
				break;
			case Stmt::Kind::Assert:
				if (statement.condition)
				{
					++m_contract_depth;
					++m_assert_depth;
					const Type     bool_type = Type::Bool();
					ExpressionInfo condition = CheckExpression(*statement.condition, &bool_type);
					--m_assert_depth;
					--m_contract_depth;
					if (condition.type.WithoutSecret() != Type::Bool() && !condition.type.IsError())
						AddError(
							statement.condition->span,
							"`assert` expression must have type bool",
							"got " + condition.type.ToString()
						);
				}
				break;
		}
	}

	ExpressionInfo TypeChecker::CheckExpression(const Expr& expression, const Type* expected)
	{
		CheckDepthGuard depth_guard(m_check_depth);
		if (m_check_depth > kMaxCheckNestingDepth)
		{
			if (!m_depth_error_reported)
			{
				m_depth_error_reported = true;
				AddError(
					expression.span,
					"expression nesting depth exceeds compiler limit of "
						+ std::to_string(kMaxCheckNestingDepth)
				);
			}
			ExpressionInfo err;
			err.type = Type::Error();
			return err;
		}
		ExpressionInfo result;
		switch (expression.kind)
		{
			case Expr::Kind::Integer:
				{
					if (!expression.integer_literal_valid)
					{
						const ParsedIntegerLiteral parsed = ParseIntegerLiteral(expression.text);
						AddError(
							expression.span,
							"invalid integer literal `" + expression.text + "`",
							parsed.error
						);
						result.type = Type::Error();
						break;
					}
					result.interval               = Interval::Exact(expression.integer_value);
					const std::string_view suffix = expression.IntegerSuffix();
					if (suffix.empty())
					{
						result.type = Type::UntypedInteger();
						if (expected
						    && (expected->IsConcreteInteger()
						        || expected->kind == Type::Kind::Enum))
						{
							result.type = *expected;
							if (!FitsPositiveBits(
									expression.integer_value,
									PositiveValueBits(result.type)
								))
							{
								AddError(
									expression.span,
									"integer literal `" + expression.text + "` does not fit "
										+ result.type.ToString()
								);
								result.interval = Interval{};
							}
							else if (result.type.kind == Type::Kind::Enum)
							{
								const auto en_it      = m_model.enums.find(result.type.name);
								bool       found_case = false;
								if (en_it != m_model.enums.end())
								{
									const bool signed_enum =
										en_it->second.type.element
										&& en_it->second.type.element->is_signed;
									const Int128 lit_val =
										static_cast<Int128>(expression.integer_value);
									for (const auto& [cname, cval]: en_it->second.cases)
									{
										(void)cname;
										const Int128 case_val =
											signed_enum
												? (cval >= (std::uint64_t{1} << 63)
												       ? (static_cast<Int128>(
															  cval - (std::uint64_t{1} << 63)
														  )
												          - static_cast<Int128>(
															  std::uint64_t{1} << 63
														  ))
												       : static_cast<Int128>(cval))
												: static_cast<Int128>(cval);
										if (case_val == lit_val)
										{
											found_case = true;
											break;
										}
									}
								}
								if (!found_case)
								{
									AddError(
										expression.span,
										"integer literal `" + expression.text
											+ "` is not a declared case of enum `"
											+ result.type.name + "`"
									);
									result.type     = Type::Error();
									result.interval = Interval{};
								}
							}
						}
					}
					else
					{
						TypeSyntax suffix_type = TypeSyntax::Named(suffix, expression.span);
						result.type            = ResolveType(suffix_type);
						if (result.type.IsConcreteInteger()
						    && !FitsPositiveBits(
								expression.integer_value,
								PositiveValueBits(result.type)
							))
						{
							AddError(
								expression.span,
								"integer literal does not fit " + result.type.ToString()
							);
							result.interval = Interval{};
						}
					}
					break;
				}
			case Expr::Kind::Float:
				{
					const ParsedFloatLiteral parsed = ParseFloatLiteral(expression.text);
					if (!parsed.valid)
					{
						AddError(
							expression.span,
							"invalid floating-point literal `" + expression.text + "`",
							parsed.error
						);
						result.type = Type::Error();
						break;
					}
					if (parsed.bit_width != 0)
						result.type = Type::Float(parsed.bit_width);
					else if (expected && expected->IsConcreteFloat())
						result.type = *expected;
					else
						result.type = Type::UntypedFloat();
					break;
				}
			case Expr::Kind::Bool:
				result.type          = Type::Bool();
				result.interval      = Interval::Exact(expression.bool_value ? 1 : 0);
				result.comptime_bool = expression.bool_value;
				break;
			case Expr::Kind::Null:
				result.type = (expected && expected->kind == Type::Kind::Pointer) ? *expected
				                                                                  : Type::Null();
				break;
			case Expr::Kind::ByteCharacter:
				{
					const DecodedByteLiteral decoded = DecodeByteLiteral(expression.text);
					if (!decoded.valid || decoded.bytes.size() != 1)
					{
						AddError(
							expression.span,
							"byte character literal must encode exactly one byte",
							decoded.valid ? "got " + std::to_string(decoded.bytes.size()) + " bytes"
										  : decoded.error
						);
						result.type = Type::Error();
						break;
					}
					result.type     = Type::Integer(8, false, "u8");
					result.interval = Interval::Exact(decoded.bytes.front());
					break;
				}
			case Expr::Kind::ByteString:
			case Expr::Kind::String:
				{
					const DecodedByteLiteral decoded = DecodeByteLiteral(expression.text);
					if (!decoded.valid)
					{
						AddError(expression.span, "invalid string literal", decoded.error);
						result.type = Type::Error();
						break;
					}
					result.type = Type::Array(Type::Integer(8, false, "u8"), decoded.bytes.size());
					result.type.is_const = true;
					break;
				}
			case Expr::Kind::Name:
				{
					const Variable* variable = LookupVariable(expression.text);
					if (variable)
					{
						result.type          = variable->type;
						result.symbol        = variable->symbol;
						result.is_lvalue     = true;
						result.is_mutable    = variable->is_mutable;
						result.comptime_bool = variable->comptime_bool;
						if (variable->comptime_bool)
							result.interval =
								Interval::Exact(*variable->comptime_bool ? 1 : 0);
						if (!m_checking_assignment_lhs && variable->symbol)
						{
							const auto lin_it = m_linear_states.find(variable->symbol);
							if (lin_it != m_linear_states.end()
							    && lin_it->second.state == LinearState::Consumed)
								AddError(
									expression.span,
									"use of consumed linear variable `" + expression.text + "`"
								);
						}
						if (m_enforce_reads && m_contract_depth == 0 && !m_in_plain_assign_target
						    && m_current_function && variable->symbol)
						{
							for (const ParameterSymbol& p: m_current_function->parameters)
								if (p.symbol == variable->symbol && p.out
								    && m_allowed_reads.count(variable->symbol) == 0)
								{
									AddError(
										expression.span,
										"cannot read `out` parameter `" + p.name
											+ "` not listed in `reads`"
									);
									break;
								}
						}
						break;
					}
					auto global = m_model.globals.end();
					if (!m_current_import_alias.empty())
						global = m_model.globals.find(
							m_current_import_alias + "." + expression.text
						);
					else
						global = m_model.globals.find(expression.text);
					if (global != m_model.globals.end())
					{
						if (m_enforce_reads && m_contract_depth == 0
						    && m_allowed_reads.count(global->second.symbol) == 0)
							AddError(
								expression.span,
								"cannot read global `" + expression.text + "` not listed in `reads`"
							);
						m_model.resolved_globals[&expression] = global->first;
						result.type       = global->second.type;
						result.symbol     = global->second.symbol;
						result.is_lvalue  = true;
						result.is_mutable = false;
						if (global->second.declaration && global->second.declaration->value)
						{
							const ExpressionInfo* initializer =
								m_model.Get(global->second.declaration->value.get());
							if (initializer)
							{
								result.interval        = initializer->interval;
								result.signed_constant = initializer->signed_constant;
								result.comptime_bool   = initializer->comptime_bool;
							}
						}
						break;
					}
					if (m_model.import_aliases.count(expression.text) != 0)
					{
						AddError(
							expression.span,
							"module alias `" + expression.text + "` cannot be used as a value",
							"select an imported member with `" + expression.text + ".symbol`"
						);
						result.type = Type::Error();
						break;
					}
					if (m_ensures_depth > 0 && expression.text == "result" && m_current_function
					    && m_current_function->return_type.kind == Type::Kind::Void)
					{
						AddError(
							expression.span,
							"`result` is not available in `ensures` of a `void` function"
						);
						result.type = Type::Error();
						break;
					}
					AddError(expression.span, "unknown name `" + expression.text + "`");
					result.type = Type::Error();
					break;
				}
			case Expr::Kind::EnumShorthand:
				if (expected && expected->kind == Type::Kind::Enum)
				{
					const auto enumeration = m_model.enums.find(expected->name);
					if (enumeration != m_model.enums.end()
					    && enumeration->second.cases.count(expression.text) != 0)
					{
						result.type = *expected;
						const std::uint64_t raw = enumeration->second.cases.at(expression.text);
						const bool signed_enum =
							enumeration->second.type.element
							&& enumeration->second.type.element->is_signed;
						if (signed_enum && static_cast<std::int64_t>(raw) < 0)
							result.signed_constant =
								SignedConstant::Exact(static_cast<std::int64_t>(raw));
						else
							result.interval = Interval::Exact(raw);
						break;
					}
				}
				if (expected && expected->kind == Type::Kind::Union)
				{
					const auto tagged = m_model.unions.find(expected->name);
					if (tagged != m_model.unions.end())
					{
						const auto var_it = tagged->second.variant_indices.find(expression.text);
						if (var_it != tagged->second.variant_indices.end())
						{
							const UnionVariantSymbol& variant =
								tagged->second.variants[var_it->second];
							if (variant.type.kind != Type::Kind::Void)
							{
								AddError(
									expression.span,
									"union variant `" + expression.text
										+ "` requires a payload of type `"
										+ variant.type.ToString() + "`",
									"construct it with `." + expression.text + "(value)` or `{ ."
										+ expression.text + " = value }`"
								);
								result.type = Type::Error();
								break;
							}
							result.type     = *expected;
							result.interval = Interval::Exact(variant.tag);
							break;
						}
					}
				}
				AddError(
					expression.span,
					"cannot resolve enum or union shorthand `." + expression.text
						+ "` without a matching context"
				);
				result.type = Type::Error();
				break;
			case Expr::Kind::Unary:
				{
					if (expression.text == "-" && expression.first
					    && expression.first->kind == Expr::Kind::Integer)
					{
						const Expr&    literal = *expression.first;
						ExpressionInfo child_info;
						child_info.is_wrapping = m_wrapping_depth != 0;
						if (!literal.integer_literal_valid)
						{
							const ParsedIntegerLiteral parsed = ParseIntegerLiteral(literal.text);
							AddError(
								literal.span,
								"invalid integer literal `" + literal.text + "`",
								parsed.error
							);
							child_info.type              = Type::Error();
							m_model.expressions[&literal] = child_info;
							result.type                  = Type::Error();
							break;
						}
						child_info.interval           = Interval::Exact(literal.integer_value);
						const std::string_view suffix = literal.IntegerSuffix();
						if (!suffix.empty())
						{
							TypeSyntax suffix_type = TypeSyntax::Named(suffix, literal.span);
							child_info.type        = ResolveType(suffix_type);
							if (child_info.type.IsError())
								result.type = Type::Error();
							else if (!child_info.type.is_signed && literal.integer_value != 0)
							{
								AddError(
									expression.span,
									"negative integer literal `-" + literal.text
										+ "` cannot be represented as "
										+ child_info.type.ToString(),
									"use a signed integer type; unsigned integer values begin at "
									"zero"
								);
								result.type = Type::Error();
							}
							else if (!FitsNegativeMagnitude(literal.integer_value, child_info.type))
							{
								AddError(
									expression.span,
									"integer literal `-" + literal.text + "` does not fit "
										+ child_info.type.ToString()
								);
								result.type = Type::Error();
							}
							else
							{
								result.type = child_info.type;
								if (literal.integer_value == 0)
									result.interval = Interval::Exact(0);
								else if (child_info.type.bit_width <= 64)
									result.signed_constant = SignedConstant::Exact(
										static_cast<std::int64_t>(
											std::uint64_t{0} - literal.integer_value
										)
									);
							}
						}
						else if (expected && expected->IsConcreteInteger())
						{
							if (!expected->is_signed && literal.integer_value != 0)
							{
								AddError(
									expression.span,
									"negative ideal integer expression cannot be represented as "
										+ expected->ToString(),
									"use a signed contextual type; unsigned integer values begin "
									"at zero"
								);
								child_info.type = Type::Error();
								result.type     = Type::Error();
							}
							else if (!FitsNegativeMagnitude(literal.integer_value, *expected))
							{
								AddError(
									expression.span,
									"integer literal `-" + literal.text + "` does not fit "
										+ expected->ToString()
								);
								child_info.type = Type::Error();
								result.type     = Type::Error();
							}
							else
							{
								child_info.type = *expected;
								result.type     = *expected;
								if (literal.integer_value == 0)
									result.interval = Interval::Exact(0);
								else if (expected->bit_width <= 64)
									result.signed_constant = SignedConstant::Exact(
										static_cast<std::int64_t>(
											std::uint64_t{0} - literal.integer_value
										)
									);
							}
						}
						else
						{
							child_info.type = Type::UntypedInteger();
							result.type     = Type::UntypedInteger();
							if (literal.integer_value == 0)
								result.interval = Interval::Exact(0);
							else if (literal.integer_value <= (std::uint64_t{1} << 63))
								result.signed_constant = SignedConstant::Exact(
									static_cast<std::int64_t>(
										std::uint64_t{0} - literal.integer_value
									)
								);
						}
						m_model.expressions[&literal] = child_info;
						break;
					}
					const Type* operand_expected =
						(expression.text == "+" || expression.text == "-") && expected
								&& expected->IsConcreteFloat()
							? expected
							: nullptr;
					const bool was_plain_target = m_in_plain_assign_target;
					if (expression.text == "*")
						m_in_plain_assign_target = false;
					ExpressionInfo operand =
						expression.first ? CheckExpression(*expression.first, operand_expected)
										 : ExpressionInfo{};
					m_in_plain_assign_target = was_plain_target;
					if (expression.first && expected && expected->IsConcreteInteger()
					    && operand.type.kind == Type::Kind::UntypedInteger
					    && (expression.text == "+" || expression.text == "-"
					        || expression.text == "~"))
					{
						const bool exact_zero = operand.interval.known
						                     && operand.interval.lower == 0
						                     && operand.interval.upper == 0;
						if (expression.text == "-" && !expected->is_signed && !exact_zero)
						{
							AddError(
								expression.span,
								"negative ideal integer expression cannot be represented as "
									+ expected->ToString(),
								"use a signed contextual type; unsigned integer values begin at "
								"zero"
							);
							operand.type = Type::Error();
						}
						else
							MakeAssignable(
								*expression.first,
								operand,
								*expected,
								"unary expression"
							);
					}
					if (expression.text == "!")
					{
						if (operand.type.IsVectorMask())
						{
							result.type = operand.type;
						}
						else
						{
							if (operand.type.WithoutSecret() != Type::Bool()
							    && !operand.type.IsError())
								AddError(expression.span, "operator `!` requires bool or mask");
							result.type = Type::Bool().WithSecret(operand.type.is_secret);
							if (operand.comptime_bool)
							{
								result.comptime_bool = !(*operand.comptime_bool);
								result.interval =
									Interval::Exact(*result.comptime_bool ? 1 : 0);
							}
						}
					}
					else if (expression.text == "&")
					{
						const bool is_vec_lane =
							expression.first && expression.first->kind == Expr::Kind::Index
							&& expression.first->first
							&& m_model.Get(expression.first->first.get())
							&& (m_model.Get(expression.first->first.get())->type.IsVector()
							    || m_model.Get(expression.first->first.get())->type.IsVectorMask());
						if (!operand.is_lvalue)
							AddError(expression.span, "address-of requires an lvalue");
						else if (is_vec_lane)
							AddError(
								expression.span,
								"cannot take address of a SIMD vector or mask lane",
								"extract the lane into a scalar local variable first"
							);
						if (expression.first)
							if (const void* addr_root = RegionRoot(expression.first.get(), m_model))
							{
								m_address_taken_symbols.insert(addr_root);
								PoisonSliceOrigin(addr_root);
							}
						result.type = Type::Pointer(operand.type, !operand.is_mutable);
					}
					else if (expression.text == "*")
					{
						if (m_enforce_reads && m_contract_depth == 0 && !was_plain_target
						    && m_current_function)
						{
							RecordFrameAccess(expression.first.get(), expression.span, false);
							std::unordered_set<const void*> roots;
							CollectFrameRoots(
								expression.first.get(),
								m_model,
								m_view_param_origins,
								roots
							);
							for (const ParameterSymbol& p: m_current_function->parameters)
								if (roots.count(p.symbol) != 0
								    && m_allowed_reads.count(p.symbol) == 0)
									AddError(
										expression.span,
										"cannot read parameter `" + p.name
											+ "` not listed in `reads`"
									);
						}
						if (operand.type.kind != Type::Kind::Pointer || !operand.type.element)
						{
							AddError(expression.span, "dereference requires a pointer");
							result.type = Type::Error();
						}
						else if (operand.type.element->kind == Type::Kind::Void
						         || (operand.type.element->kind == Type::Kind::Struct
						             && m_model.structs.count(operand.type.element->name) != 0
						             && m_model.structs.at(operand.type.element->name).is_opaque))
						{
							AddError(
								expression.span,
								"cannot dereference pointer to opaque or void type `"
									+ operand.type.element->ToString() + "`"
							);
							result.type = Type::Error();
						}
						else
						{
							result.type = operand.type.is_secret
							                  ? PropagateSecret(*operand.type.element)
							                  : *operand.type.element;
							result.is_lvalue  = true;
							result.is_mutable = !operand.type.is_const;
						}
					}
					else if (expression.text == "~")
					{
						if (!operand.type.IsInteger() && !operand.type.IsIntegerVector()
						    && !operand.type.IsVectorMask())
							AddError(
								expression.span,
								"integer unary operator `~` requires an integer, integer vector, "
								"or mask operand"
							);
						result.type = operand.type.WithoutRefinement();
					}
					else
					{
						if (!operand.type.IsInteger() && !operand.type.IsFloat()
						    && !operand.type.IsVector())
							AddError(
								expression.span,
								"numeric unary operator requires an integer, floating-point, or "
								"vector operand"
							);
						if (operand.type.kind == Type::Kind::UntypedFloat && expected
						    && expected->IsConcreteFloat())
							MakeAssignable(
								*expression.first,
								operand,
								*expected,
								"floating-point operand"
							);
						result.type = operand.type.WithoutRefinement();
						if (expression.text == "+")
						{
							result.interval        = operand.interval;
							result.signed_constant = operand.signed_constant;
						}
						else if (expression.text == "-")
						{
							if (operand.interval.known && operand.interval.upper == 0)
								result.interval = operand.interval;
							else if (operand.signed_constant.known
							         && operand.signed_constant.value < 0)
							{
								const std::uint64_t magnitude =
									std::uint64_t{0}
									- static_cast<std::uint64_t>(operand.signed_constant.value);
								if (!result.type.IsConcreteInteger()
								    || FitsPositiveBits(magnitude, PositiveValueBits(result.type)))
									result.interval = Interval::Exact(magnitude);
							}
							else if (operand.interval.known
							         && operand.interval.lower == operand.interval.upper
							         && operand.interval.lower > 0)
							{
								const bool fits =
									result.type.IsConcreteInteger()
										? (result.type.is_signed && result.type.bit_width <= 64
										   && FitsNegativeMagnitude(
											   operand.interval.lower,
											   result.type
										   ))
										: (operand.interval.lower <= (std::uint64_t{1} << 63));
								if (fits)
									result.signed_constant = SignedConstant::Exact(
										static_cast<std::int64_t>(
											std::uint64_t{0} - operand.interval.lower
										)
									);
							}
						}
					}
					break;
				}
			case Expr::Kind::Binary: result = CheckBinary(expression, expected); break;
			case Expr::Kind::Conditional:
				{
					const Type     bool_type = Type::Bool();
					ExpressionInfo condition = CheckExpression(*expression.first, &bool_type);
					if (condition.type.is_secret)
						AddError(
							expression.first->span,
							"cannot branch on `secret` condition in ternary `?:`",
							"use constant-time `ct_select(cond, a, b)` instead"
						);
					else if (condition.type != Type::Bool() && !condition.type.IsError())
						AddError(expression.first->span, "conditional test must have type bool");
					const Type* branch_expected =
						expected && expected->IsConcreteInteger() ? nullptr : expected;
					const auto               saved_features = m_active_target_features;
					const auto               before_linear  = m_linear_states;
					std::vector<std::string> then_features;
					std::vector<std::string> else_features;
					ExtractGuaranteedCpuFeatures(m_model, expression.first.get(), true, then_features);
					ExtractGuaranteedCpuFeatures(m_model, expression.first.get(), false, else_features);
					if (!then_features.empty())
					{
						for (const std::string& f: then_features)
							m_active_target_features.insert(f);
						ExpandTargetFeatureSet(m_active_target_features);
					}
					ExpressionInfo then_value =
						CheckExpression(*expression.second, branch_expected);
					const auto then_linear   = m_linear_states;
					m_active_target_features = saved_features;
					m_linear_states          = before_linear;
					if (!else_features.empty())
					{
						for (const std::string& f: else_features)
							m_active_target_features.insert(f);
						ExpandTargetFeatureSet(m_active_target_features);
					}
					ExpressionInfo else_value = CheckExpression(*expression.third, branch_expected);
					const auto else_linear    = m_linear_states;
					m_active_target_features  = saved_features;
					m_linear_states           = before_linear;
					for (auto& [sym, binding]: m_linear_states)
					{
						const auto t_it = then_linear.find(sym);
						const auto e_it = else_linear.find(sym);
						if (t_it == then_linear.end() || e_it == else_linear.end())
							continue;
						if (t_it->second.state != e_it->second.state)
						{
							AddError(
								expression.span,
								"linear variable `" + binding.name
									+ "` is consumed on one branch of `?:` but not the other",
								"consume `" + binding.name
									+ "` consistently on both branches, or use an `if`/`else` "
									  "statement"
							);
							binding.state = LinearState::Consumed;
						}
						else
						{
							binding.state       = t_it->second.state;
							binding.defer_scope = t_it->second.defer_scope;
						}
					}
					auto strip_scalar_refinement = [](Type t)
					{
						t.refinement.clear();
						return t;
					};
					if (then_value.type.kind == Type::Kind::UntypedInteger
					    && else_value.type.kind == Type::Kind::UntypedInteger && expected
					    && expected->IsConcreteInteger())
					{
						const Type unrefined = strip_scalar_refinement(*expected);
						MakeAssignable(
							*expression.second,
							then_value,
							unrefined,
							"conditional branch"
						);
						MakeAssignable(
							*expression.third,
							else_value,
							unrefined,
							"conditional branch"
						);
					}
					if (then_value.type.kind == Type::Kind::UntypedInteger
					    && else_value.type.IsConcreteInteger())
						MakeAssignable(
							*expression.second,
							then_value,
							strip_scalar_refinement(else_value.type),
							"conditional branch"
						);
					if (else_value.type.kind == Type::Kind::UntypedInteger
					    && then_value.type.IsConcreteInteger())
						MakeAssignable(
							*expression.third,
							else_value,
							strip_scalar_refinement(then_value.type),
							"conditional branch"
						);
					if (then_value.type.kind == Type::Kind::Null
					    && else_value.type.kind == Type::Kind::Pointer)
						MakeAssignable(
							*expression.second,
							then_value,
							else_value.type,
							"conditional branch"
						);
					if (else_value.type.kind == Type::Kind::Null
					    && then_value.type.kind == Type::Kind::Pointer)
						MakeAssignable(
							*expression.third,
							else_value,
							then_value.type,
							"conditional branch"
						);
					if (then_value.type.WithoutSecret() != else_value.type.WithoutSecret()
					    && !then_value.type.IsError() && !else_value.type.IsError())
						AddError(
							expression.span,
							"conditional branches must have the same exact type"
						);
					bool cond_ref_incompatible = false;
					auto join_cond_type = [&](const auto& self,
					                          const Type& a,
					                          const Type& b,
					                          bool        inside_mutable) -> Type
					{
						Type joined = a;
						if (a.refinement != b.refinement
						    && (TypeHasRefinementPredicate(a) || TypeHasRefinementPredicate(b)))
						{
							if (inside_mutable)
								cond_ref_incompatible = true;
							joined.refinement.clear();
						}
						if ((a.kind == Type::Kind::Slice || a.kind == Type::Kind::Pointer
						     || a.kind == Type::Kind::Array || a.kind == Type::Kind::DynamicArray)
						    && a.element && b.element)
						{
							const bool next_mutable =
								inside_mutable
								|| ((a.kind == Type::Kind::Slice || a.kind == Type::Kind::Pointer)
								        ? (!a.is_const || !b.is_const)
								        : true);
							joined.element = std::make_shared<Type>(
								self(self, *a.element, *b.element, next_mutable)
							);
						}
						return joined;
					};
					Type joined_type = then_value.type;
					if (!then_value.type.IsError() && !else_value.type.IsError()
					    && then_value.type.WithoutSecret() == else_value.type.WithoutSecret())
					{
						joined_type =
							join_cond_type(join_cond_type, then_value.type, else_value.type, false);
						if (cond_ref_incompatible)
							AddError(
								expression.span,
								"conditional branches have incompatible refinement types",
								"mutable views and arrays require identical element refinement "
								"types on both branches"
							);
					}
					result.type = joined_type.WithSecret(
						then_value.type.is_secret || else_value.type.is_secret
					);
					if (condition.comptime_bool.has_value())
					{
						const ExpressionInfo& chosen =
							*condition.comptime_bool ? then_value : else_value;
						result.interval        = chosen.interval;
						result.signed_constant = chosen.signed_constant;
						result.comptime_bool   = chosen.comptime_bool;
					}
					if (TypeContainsConsume(result.type))
						AddError(
							expression.span,
							"linear `consume` values cannot be selected with `?:`",
							"use an `if`/`else` statement instead"
						);
					break;
				}
			case Expr::Kind::Call: result = CheckCall(expression, expected); break;
			case Expr::Kind::Member: result = CheckMember(expression, expected); break;
			case Expr::Kind::Index:
				{
					const bool     was_plain_target = m_in_plain_assign_target;
					m_in_plain_assign_target        = false;
					ExpressionInfo sequence;
					bool           have_sequence = false;
					if (expression.first && expression.first->kind == Expr::Kind::Member
					    && expression.first->text == "bits" && expression.first->first)
					{
						ExpressionInfo base = CheckExpression(*expression.first->first);
						if (base.type.kind == Type::Kind::Struct)
						{
							const auto found = m_model.structs.find(base.type.name);
							if (found != m_model.structs.end())
							{
								const auto field_it =
									found->second.field_indices.find(expression.first->text);
								if (field_it != found->second.field_indices.end())
								{
									const StructFieldSymbol& field =
										found->second.fields[field_it->second];
									if (base.type.is_secret && TypeContainsFloat(field.type))
									{
										AddError(
											expression.first->span,
											"cannot project floating-point member `bits` from "
											"`secret` struct `"
												+ base.type.name + "`",
											"floating-point hardware is not constant-time on "
											"subnormals"
										);
										sequence.type = Type::Error();
									}
									else
									{
										sequence.type =
											(base.type.is_secret
											 && field.type.kind != Type::Kind::Void)
												? PropagateSecret(field.type)
												: field.type;
									}
									sequence.is_lvalue  = base.is_lvalue;
									sequence.is_mutable = base.is_lvalue && base.is_mutable
									                   && !field.is_const;
									m_model.expressions[expression.first.get()] = sequence;
									have_sequence                               = true;
								}
							}
							if (!have_sequence)
							{
								AddError(
									expression.first->span,
									"struct `" + base.type.name + "` has no field `bits`"
								);
								result.type = Type::Error();
								break;
							}
						}
						else
						{
							if (!base.type.IsConcreteInteger() || !expression.second
							    || expression.second->kind != Expr::Kind::Range)
							{
								AddError(
									expression.span,
									"bit extraction requires `integer.bits[begin..end]`"
								);
								result.type = Type::Error();
								break;
							}
							ExpressionInfo range_begin = CheckExpression(*expression.second->first);
							ExpressionInfo range_end   = CheckExpression(*expression.second->second);
							const Type     usize_type  = Type::Integer(64, false, "usize");
							if (range_begin.type.kind == Type::Kind::UntypedInteger)
								MakeAssignable(
									*expression.second->first,
									range_begin,
									usize_type,
									"bit extraction lower bound"
								);
							if (range_end.type.kind == Type::Kind::UntypedInteger)
								MakeAssignable(
									*expression.second->second,
									range_end,
									usize_type,
									"bit extraction upper bound"
								);
							if (range_begin.type.IsError() || range_end.type.IsError())
							{
								result.type = Type::Error();
								break;
							}
							if (!range_begin.interval.known || !range_end.interval.known
							    || range_begin.interval.lower >= range_end.interval.lower
							    || range_end.interval.lower > base.type.bit_width)
							{
								AddError(
									expression.second->span,
									"bit extraction bounds must be constant and within the source width"
								);
								result.type = Type::Error();
								break;
							}
							const std::uint32_t width = static_cast<std::uint32_t>(
								range_end.interval.lower - range_begin.interval.lower
							);
							result.type = Type::Integer(width, false, "u" + std::to_string(width))
							                  .WithSecret(base.type.is_secret);
							if (width <= 64)
								result.interval = Interval{true, 0, UnsignedMaximum(width)};
							break;
						}
					}
					if (!have_sequence)
						sequence = CheckExpression(*expression.first);
					if (expression.second && expression.second->kind == Expr::Kind::Range)
					{
						if (expression.second->text != "..")
							AddError(
								expression.second->span,
								"sub-slice ranges must be half-open `[start..end]`"
							);
						const Type     usize_type = Type::Integer(64, false, "usize");
						ExpressionInfo start_info = CheckExpression(*expression.second->first);
						ExpressionInfo end_info   = CheckExpression(*expression.second->second);
						if (start_info.type.kind == Type::Kind::UntypedInteger)
							MakeAssignable(
								*expression.second->first,
								start_info,
								usize_type,
								"sub-slice start"
							);
						if (end_info.type.kind == Type::Kind::UntypedInteger)
							MakeAssignable(
								*expression.second->second,
								end_info,
								usize_type,
								"sub-slice end"
							);
						if (start_info.type.is_secret || end_info.type.is_secret)
							AddError(
								expression.second->span,
								"cannot sub-slice with `secret` bounds",
								"memory addresses and slice lengths must be public"
							);
						if (!start_info.type.IsError()
						    && (!start_info.type.IsInteger()
						        || (start_info.type.IsConcreteInteger()
						            && start_info.type.is_signed)))
							AddError(
								expression.second->first->span,
								"sub-slice start must be an unsigned integer"
							);
						if (!end_info.type.IsError()
						    && (!end_info.type.IsInteger()
						        || (end_info.type.IsConcreteInteger() && end_info.type.is_signed)))
							AddError(
								expression.second->second->span,
								"sub-slice end must be an unsigned integer"
							);
						if (!sequence.type.IsSequence() || !sequence.type.element)
						{
							AddError(
								expression.first->span,
								"sub-slicing requires an array or slice"
							);
							result.type = Type::Error();
						}
						else
						{
							const bool element_const =
								sequence.type.kind == Type::Kind::Slice
									? sequence.type.is_const
									: (!sequence.is_mutable || sequence.type.is_const);
							const bool element_secret =
								sequence.type.is_secret || sequence.type.element->is_secret;
							result.type = Type::Slice(
								element_secret ? PropagateSecret(*sequence.type.element)
											   : *sequence.type.element,
								element_const
							);
						}
						m_in_plain_assign_target = was_plain_target;
						break;
					}
					ExpressionInfo index     = CheckExpression(*expression.second);
					m_in_plain_assign_target = was_plain_target;
					if (m_enforce_reads && m_contract_depth == 0 && !was_plain_target
					    && m_current_function
					    && (sequence.type.kind == Type::Kind::Slice
					        || sequence.type.kind == Type::Kind::Pointer))
					{
						RecordFrameAccess(expression.first.get(), expression.span, false);
						std::unordered_set<const void*> roots;
						CollectFrameRoots(
							expression.first.get(),
							m_model,
							m_view_param_origins,
							roots
						);
						for (const ParameterSymbol& p: m_current_function->parameters)
							if (roots.count(p.symbol) != 0
							    && m_allowed_reads.count(p.symbol) == 0)
								AddError(
									expression.span,
									"cannot read parameter `" + p.name
										+ "` not listed in `reads`"
								);
					}
					if (index.type.is_secret)
						AddError(
							expression.second->span,
							"cannot index memory or vector lane with `secret` index",
							"secret-dependent addressing leaks via cache/lane timing; use "
							"in-register `vpshufb(...)` or linear scan with `ct_select(...)`"
						);
					if (index.type.kind == Type::Kind::UntypedInteger)
					{
						const Type usize_type = Type::Integer(64, false, "usize");
						MakeAssignable(*expression.second, index, usize_type, "subscript");
					}
					if (!index.type.IsError()
					    && (!index.type.IsInteger()
					        || (index.type.IsConcreteInteger() && index.type.is_signed)))
						AddError(expression.second->span, "index must be an unsigned integer");
					if (sequence.type.IsVector() && sequence.type.element)
					{
						result.type =
							sequence.type.element->WithSecret(sequence.type.is_secret);
						result.is_lvalue  = sequence.is_lvalue;
						result.is_mutable = sequence.is_lvalue && sequence.is_mutable;
					}
					else if (sequence.type.IsVectorMask())
					{
						result.type       = Type::Bool().WithSecret(sequence.type.is_secret);
						result.is_lvalue  = sequence.is_lvalue;
						result.is_mutable = sequence.is_lvalue && sequence.is_mutable;
					}
					else if ((sequence.type.kind != Type::Kind::Array
					          && sequence.type.kind != Type::Kind::DynamicArray
					          && sequence.type.kind != Type::Kind::Slice
					          && sequence.type.kind != Type::Kind::Pointer)
					         || !sequence.type.element)
					{
						AddError(
							expression.first->span,
							"subscript requires an array, slice, vector, or pointer"
						);
						result.type = Type::Error();
					}
					else
					{
						const bool elem_sec =
							sequence.type.is_secret || sequence.type.element->is_secret;
						if (elem_sec && TypeContainsFloat(*sequence.type.element))
						{
							AddError(
								expression.span,
								"cannot project floating-point element from `secret` sequence"
							);
							result.type = Type::Error();
						}
						else
						{
							result.type = elem_sec ? PropagateSecret(*sequence.type.element)
							                       : *sequence.type.element;
						}
						result.is_lvalue = true;
						result.is_mutable =
							sequence.type.kind == Type::Kind::Pointer ? !sequence.type.is_const
							: sequence.type.kind == Type::Kind::Slice ? !sequence.type.is_const
																	  : sequence.is_mutable;
					}
					break;
				}
			case Expr::Kind::Range:
				if (expression.first)
					CheckExpression(*expression.first);
				if (expression.second)
					CheckExpression(*expression.second);
				result.type = Type::Error();
				break;
			case Expr::Kind::Lut: result = CheckLookupTable(expression, expected); break;
			case Expr::Kind::Sizeof:
			case Expr::Kind::Alignof:
				{
					const bool is_sizeof = expression.kind == Expr::Kind::Sizeof;
					if (!expression.type_operand)
					{
						result.type = Type::Error();
						break;
					}
					const Type target = ResolveType(*expression.type_operand);
					if (target.IsError())
					{
						result.type = Type::Error();
						break;
					}
					const auto layout = ComputeTypeLayout(target, m_model);
					if (!layout)
					{
						AddError(
							expression.span,
							std::string(is_sizeof ? "`sizeof`" : "`alignof`")
								+ " is not defined for type `" + target.ToString() + "`"
						);
						result.type = Type::Error();
						break;
					}
					result.type     = Type::Integer(64, false, "usize");
					result.interval = Interval::Exact(is_sizeof ? layout->size : layout->align);
					break;
				}
			case Expr::Kind::Old:
				{
					if (m_ensures_depth == 0 && m_assert_depth == 0)
						AddError(
							expression.span,
							"`old(...)` may only be used inside `ensures` or `assert`"
						);
					if (m_old_depth > 0)
						AddError(
							expression.span,
							"nested `old(...)` expressions are not allowed"
						);
					if (!expression.first)
					{
						result.type = Type::Error();
						break;
					}
					++m_old_depth;
					ExpressionInfo inner = CheckExpression(*expression.first, expected);
					--m_old_depth;
					ValidateOldSubtree(expression.first.get());
					result.type            = inner.type;
					result.interval        = inner.interval;
					result.signed_constant = inner.signed_constant;
					break;
				}
			case Expr::Kind::Forall:
				{
					if (m_contract_depth == 0 && !m_in_lemma)
						AddError(
							expression.span,
							"`forall` may only be used in specifications, contracts, invariants, "
							"assertions, or lemmas"
						);
					Type var_type = expression.type_operand
					                  ? ResolveType(*expression.type_operand)
					                  : Type::Error();
					if (!var_type.IsError() && !var_type.IsConcreteInteger())
						AddError(
							expression.type_operand ? expression.type_operand->span
							                        : expression.span,
							"`forall` bound variable must have a concrete integer type",
							"got " + var_type.ToString()
						);
					if (expression.first)
					{
						ExpressionInfo lo = CheckExpression(
							*expression.first,
							var_type.IsConcreteInteger() ? &var_type : nullptr
						);
						if (var_type.IsConcreteInteger())
							MakeAssignable(*expression.first, lo, var_type, "`forall` lower bound");
					}
					if (expression.second)
					{
						ExpressionInfo hi = CheckExpression(
							*expression.second,
							var_type.IsConcreteInteger() ? &var_type : nullptr
						);
						if (var_type.IsConcreteInteger())
							MakeAssignable(*expression.second, hi, var_type, "`forall` upper bound");
					}
					PushScope();
					const std::uint32_t depth = CurrentScopeDepth();
					m_scopes.back().emplace(
						expression.text,
						Variable{var_type, &expression, false, depth}
					);
					++m_contract_depth;
					if (expression.third)
					{
						const Type     bool_type = Type::Bool();
						ExpressionInfo body      = CheckExpression(*expression.third, &bool_type);
						if (body.type.WithoutSecret() != bool_type && !body.type.IsError())
							AddError(
								expression.third->span,
								"`forall` body must have type bool",
								"got " + body.type.ToString()
							);
					}
					--m_contract_depth;
					PopScope();
					result.type     = Type::Bool();
					result.interval = Interval{true, 0, 1};
					break;
				}
			case Expr::Kind::CompoundLiteral:
				result = CheckCompoundLiteral(expression, expected);
				break;
		}
		result.is_wrapping               = m_wrapping_depth != 0;
		m_model.expressions[&expression] = result;
		return result;
	}

	std::optional<TypeChecker::ConstantRange> TypeChecker::CheckConstantPattern(
		const Expr&        expression,
		const Type*        expected,
		const std::string& context
	)
	{
		auto endpoint = [&](const Expr& value) -> std::optional<Int128>
		{
			ExpressionInfo info = CheckExpression(value, expected);
			if (expected)
				MakeAssignable(value, info, *expected, context);
			else if (info.type.kind == Type::Kind::UntypedInteger)
			{
				const Type usize_type = Type::Integer(64, false, "usize");
				MakeAssignable(value, info, usize_type, context);
			}
			if (info.type.IsError())
				return std::nullopt;
			else if (!expected
			         && (!info.type.IsInteger()
			             || (info.type.IsConcreteInteger() && info.type.is_signed)))
				AddError(value.span, context + " must use an unsigned constant");
			const auto constant = ExactWideConstant(info);
			if (!constant)
			{
				AddError(value.span, context + " must be a compile-time constant");
				return std::nullopt;
			}
			return *constant;
		};

		auto to_range = [](Int128 lower, Int128 upper) -> ConstantRange
		{
			ConstantRange range;
			range.lower_negative = lower < 0;
			range.lower = lower < 0 ? static_cast<std::uint64_t>(-lower)
			                        : static_cast<std::uint64_t>(lower);
			range.upper_negative = upper < 0;
			range.upper = upper < 0 ? static_cast<std::uint64_t>(-upper)
			                        : static_cast<std::uint64_t>(upper);
			return range;
		};

		if (expression.kind != Expr::Kind::Range)
		{
			const auto value = endpoint(expression);
			return value ? std::optional(to_range(*value, *value)) : std::nullopt;
		}
		if (!expression.first || !expression.second)
			return std::nullopt;
		const auto first = endpoint(*expression.first);
		const auto last  = endpoint(*expression.second);
		if (!first || !last)
			return std::nullopt;
		if (*first > *last || (expression.text == ".." && *first == *last))
		{
			AddError(expression.span, context + " has an empty or reversed range");
			return std::nullopt;
		}
		return to_range(*first, expression.text == ".." ? *last - 1 : *last);
	}

	ExpressionInfo TypeChecker::CheckLookupTable(const Expr& expression, const Type* expected)
	{
		ExpressionInfo result;
		if (!expected || expected->kind != Type::Kind::Array || !expected->element)
		{
			AddError(
				expression.span,
				"lookup-table literal requires an expected array type",
				"declare it as `const T[N] name = lut(...) { ... };`"
			);
			result.type = Type::Error();
			return result;
		}
		result.type = *expected;
		if (expression.first)
		{
			ExpressionInfo default_value =
				CheckExpression(*expression.first, expected->element.get());
			MakeAssignable(
				*expression.first,
				default_value,
				*expected->element,
				"lookup-table default"
			);
		}

		std::vector<std::pair<std::uint64_t, std::uint64_t>> keys;
		for (std::size_t index = 0; index + 1 < expression.arguments.size(); index += 2)
		{
			const Expr& key        = *expression.arguments[index];
			const Expr& value      = *expression.arguments[index + 1];
			auto        key_bounds = CheckConstantPattern(key, nullptr, "lookup-table key");
			auto        value_bounds =
				CheckConstantPattern(value, expected->element.get(), "lookup-table value");
			if (!key_bounds || !value_bounds || key_bounds->lower_negative
			    || key_bounds->upper_negative)
				continue;
			if (key_bounds->upper >= expected->array_length)
				AddError(key.span, "lookup-table key is outside the destination array");
			const Int128 key_span =
				static_cast<Int128>(key_bounds->upper) - static_cast<Int128>(key_bounds->lower);
			const Int128 value_span =
				BoundToWide(value_bounds->upper, value_bounds->upper_negative)
				- BoundToWide(value_bounds->lower, value_bounds->lower_negative);
			if (value.kind == Expr::Kind::Range && key_span != value_span)
				AddError(
					value.span,
					"lookup-table key and value ranges have different cardinalities"
				);
			for (const auto& previous: keys)
				if (key_bounds->lower <= previous.second && previous.first <= key_bounds->upper)
					AddError(key.span, "duplicate or overlapping lookup-table key");
			keys.emplace_back(key_bounds->lower, key_bounds->upper);
		}
		return result;
	}

	ExpressionInfo TypeChecker::CheckCall(const Expr& expression, const Type* expected)
	{
		ExpressionInfo result;
		// Tagged union variant constructors: `Union.variant(payload)` and `.variant(payload)`.
		if (expression.first && expression.first->kind == Expr::Kind::EnumShorthand)
		{
			if (!expected || expected->kind != Type::Kind::Union)
			{
				AddError(
					expression.span,
					"shorthand union constructor `." + expression.first->text
						+ "(...)` requires an expected union type"
				);
				result.type = Type::Error();
				return result;
			}
			const auto tagged = m_model.unions.find(expected->name);
			if (tagged == m_model.unions.end())
			{
				result.type = Type::Error();
				return result;
			}
			const auto var_it = tagged->second.variant_indices.find(expression.first->text);
			if (var_it == tagged->second.variant_indices.end())
			{
				AddError(
					expression.first->span,
					"union `" + expected->name + "` has no variant `" + expression.first->text + "`"
				);
				result.type = Type::Error();
				return result;
			}
			const UnionVariantSymbol& variant = tagged->second.variants[var_it->second];
			if (variant.type.kind == Type::Kind::Void)
			{
				AddError(
					expression.span,
					"void variant `" + variant.name + "` takes no payload argument",
					"use `." + variant.name + "`"
				);
				result.type = Type::Error();
				return result;
			}
			if (expression.arguments.size() != 1)
			{
				AddError(
					expression.span,
					"union variant constructor `" + variant.name + "` requires exactly one argument"
				);
				result.type = Type::Error();
				return result;
			}
			ExpressionInfo payload = CheckExpression(*expression.arguments[0], &variant.type);
			MakeAssignable(
				*expression.arguments[0],
				payload,
				variant.type,
				"union variant `" + variant.name + "` payload"
			);
			if (TypeContainsConsume(variant.type))
				ConsumeLinearExpr(*expression.arguments[0]);
			result.type     = *expected;
			result.interval = Interval::Exact(variant.tag);
			return result;
		}
		auto check_union_ctor = [&](const UnionSymbol& tagged, const std::string& var_name)
			-> ExpressionInfo
		{
			ExpressionInfo ctor_res;
			const auto     var_it = tagged.variant_indices.find(var_name);
			if (var_it == tagged.variant_indices.end())
			{
				AddError(
					expression.first->span,
					"union `" + tagged.name + "` has no variant `" + var_name + "`"
				);
				ctor_res.type = Type::Error();
				return ctor_res;
			}
			const UnionVariantSymbol& variant = tagged.variants[var_it->second];
			if (variant.type.kind == Type::Kind::Void)
			{
				AddError(
					expression.span,
					"void variant `" + variant.name + "` takes no payload argument",
					"use `" + tagged.name + "." + variant.name + "`"
				);
				ctor_res.type = Type::Error();
				return ctor_res;
			}
			if (expression.arguments.size() != 1)
			{
				AddError(
					expression.span,
					"union variant constructor `" + tagged.name + "." + variant.name
						+ "` requires exactly one argument"
				);
				ctor_res.type = Type::Error();
				return ctor_res;
			}
			ExpressionInfo payload = CheckExpression(*expression.arguments[0], &variant.type);
			MakeAssignable(
				*expression.arguments[0],
				payload,
				variant.type,
				"union variant `" + variant.name + "` payload"
			);
			if (TypeContainsConsume(variant.type))
				ConsumeLinearExpr(*expression.arguments[0]);
			ctor_res.type     = tagged.type;
			ctor_res.interval = Interval::Exact(variant.tag);
			return ctor_res;
		};
		if (expression.first && expression.first->kind == Expr::Kind::Member
		    && expression.first->first && expression.first->first->kind == Expr::Kind::Member
		    && expression.first->first->first
		    && expression.first->first->first->kind == Expr::Kind::Name
		    && m_model.import_aliases.count(expression.first->first->first->text) != 0
		    && LookupVariable(expression.first->first->first->text) == nullptr)
		{
			const std::string qname =
				expression.first->first->first->text + "." + expression.first->first->text;
			const auto tagged = m_model.unions.find(qname);
			if (tagged != m_model.unions.end())
				return check_union_ctor(tagged->second, expression.first->text);
		}
		if (expression.first && expression.first->kind == Expr::Kind::Member
		    && expression.first->first && expression.first->first->kind == Expr::Kind::Name)
		{
			auto tagged = m_model.unions.end();
			if (!m_current_import_alias.empty())
				tagged = m_model.unions.find(
					m_current_import_alias + "." + expression.first->first->text
				);
			else
				tagged = m_model.unions.find(expression.first->first->text);
			if (tagged != m_model.unions.end())
				return check_union_ctor(tagged->second, expression.first->text);
		}
		std::string name;
		bool        qualified_import_call = false;
		auto        flatten_member_chain  = [](const auto& self, const Expr* e, std::string& out) -> bool
		{
			if (!e)
				return false;
			if (e->kind == Expr::Kind::Name)
			{
				out = e->text;
				return true;
			}
			if (e->kind == Expr::Kind::Member && e->first && self(self, e->first.get(), out))
			{
				out += '.';
				out += e->text;
				return true;
			}
			return false;
		};
		if (!m_current_import_alias.empty() && expression.first
		    && expression.first->kind == Expr::Kind::Member && expression.first->first)
		{
			std::string mod_chain;
			if (flatten_member_chain(flatten_member_chain, expression.first->first.get(), mod_chain))
			{
				if (const auto map_it = m_module_canonical_to_alias.find(mod_chain);
				    map_it != m_module_canonical_to_alias.end())
				{
					name                  = map_it->second + "." + expression.first->text;
					qualified_import_call = true;
				}
			}
		}
		if (!qualified_import_call && expression.first
		    && expression.first->kind == Expr::Kind::Member && expression.first->first
		    && expression.first->first->kind == Expr::Kind::Name
		    && m_model.import_aliases.count(expression.first->first->text) != 0
		    && LookupVariable(expression.first->first->text) == nullptr)
		{
			name                  = expression.first->first->text + "." + expression.first->text;
			qualified_import_call = true;
		}
		else if (!qualified_import_call && expression.first
		         && expression.first->kind == Expr::Kind::Name)
		{
			name = expression.first->text;
			if (!m_current_import_alias.empty())
			{
				const std::string scoped = m_current_import_alias + "." + name;
				if (m_model.functions.count(scoped) != 0 || m_model.enums.count(scoped) != 0
				    || m_model.type_aliases.count(scoped) != 0)
					name = scoped;
			}
		}
		else if (!qualified_import_call)
		{
			AddError(
				expression.span,
				"call target must be a function or an explicit type conversion"
			);
			result.type = Type::Error();
			return result;
		}
		// When checking inside an imported module's spec/contract (`!m_current_import_alias.empty()`),
		// any function/type defined in that imported module was already rewritten to `alias.name`
		// above; an unqualified `name` must NOT be shadowed by consumer-side declarations.
		const bool in_scope_user_function =
			(!m_current_import_alias.empty() && name.find('.') == std::string::npos)
				? false
				: (m_model.functions.count(name) != 0);
		const bool in_scope_user_type =
			(!m_current_import_alias.empty() && name.find('.') == std::string::npos)
				? false
				: (m_model.type_aliases.count(name) != 0 || m_model.enums.count(name) != 0);
		const bool allow_builtin_intrinsic =
			!qualified_import_call && !in_scope_user_function && !in_scope_user_type;

		if (allow_builtin_intrinsic && IsBuiltinUnsafeIntrinsicName(name))
		{
			if (m_contract_depth != 0 || m_in_lemma
			    || (m_current_function && m_current_function->is_spec))
				AddError(
					expression.span,
					"`" + name + "` cannot be used inside specifications, contracts, or lemmas"
				);
			else if (m_unsafe_depth == 0)
				AddError(
					expression.span,
					"`" + name + "` requires an `unsafe { ... }` block",
					"wrap calls to unsafe intrinsic `" + name
						+ "` in an explicit `unsafe { ... }` block"
				);
		}
		if (allow_builtin_intrinsic
		    && (name == "finite" || name == "trunc" || name == "floor" || name == "ceil"
		        || name == "round"))
		{
			if (expression.arguments.size() != 1)
			{
				AddError(
					expression.span,
					"`" + name + "` requires exactly one floating-point argument"
				);
				result.type = Type::Error();
				return result;
			}
			const Type*    arg_expected =
				(name != "finite" && expected && expected->IsConcreteFloat()) ? expected : nullptr;
			ExpressionInfo arg = CheckExpression(*expression.arguments[0], arg_expected);
			if (arg.type.kind == Type::Kind::UntypedFloat)
			{
				const Type chosen =
					(arg_expected && arg_expected->IsConcreteFloat()) ? *arg_expected
					                                                  : Type::Float(64);
				MakeAssignable(*expression.arguments[0], arg, chosen, "`" + name + "` argument");
			}
			if (arg.type.IsError())
			{
				result.type = Type::Error();
				return result;
			}
			if (!arg.type.IsConcreteFloat())
			{
				AddError(
					expression.arguments[0]->span,
					"`" + name + "` requires a floating-point argument",
					"got " + arg.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			result.type = name == "finite" ? Type::Bool() : arg.type.WithoutRefinement();
			return result;
		}
		if (allow_builtin_intrinsic && name == "raw_ptr")
		{
			if (expression.arguments.size() != 1)
			{
				AddError(expression.span, "`raw_ptr` requires exactly one slice or array argument");
				result.type = Type::Error();
				return result;
			}
			ExpressionInfo arg = CheckExpression(*expression.arguments[0]);
			if (arg.type.IsError())
			{
				result.type = Type::Error();
				return result;
			}
			if (!arg.type.IsSequence() || !arg.type.element)
			{
				AddError(
					expression.arguments[0]->span,
					"`raw_ptr` requires a slice or array argument",
					"got " + arg.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			const bool is_const =
				arg.type.kind == Type::Kind::Slice ? arg.type.is_const
				                                   : (!arg.is_mutable || arg.type.is_const);
			result.type = Type::Pointer(arg.type.element->WithoutRefinement(), is_const);
			return result;
		}
		if (allow_builtin_intrinsic
		    && (name == "ctz32" || name == "ctz64" || name == "clz32" || name == "clz64"
		        || name == "popcnt32" || name == "popcnt64" || name == "bswap16"
		        || name == "bswap32" || name == "bswap64" || name == "bitreverse32"
		        || name == "bitreverse64"))
		{
			const bool is16 = (name == "bswap16");
			const bool is64 = (name == "ctz64" || name == "clz64" || name == "popcnt64"
			                   || name == "bswap64" || name == "bitreverse64");
			const Type arg_type =
				is16 ? Type::Integer(16, false, "u16")
				     : Type::Integer(is64 ? 64 : 32, false, is64 ? "u64" : "u32");
			const Type ret_type =
				is16 ? Type::Integer(16, false, "u16")
				     : ((name == "bswap64" || name == "bitreverse64")
				            ? Type::Integer(64, false, "u64")
				            : Type::Integer(32, false, "u32"));
			if (expression.arguments.size() != 1)
			{
				AddError(
					expression.span,
					"`" + name + "` requires exactly one `" + arg_type.ToString() + "` argument"
				);
				result.type = Type::Error();
				return result;
			}
			ExpressionInfo arg = CheckExpression(*expression.arguments[0], &arg_type);
			if (!MakeAssignable(
					*expression.arguments[0],
					arg,
					arg_type.WithSecret(arg.type.is_secret),
					"`" + name + "` argument"
				))
			{
				result.type = Type::Error();
				return result;
			}
			result.type = ret_type.WithSecret(arg.type.is_secret);
			return result;
		}
		if (allow_builtin_intrinsic
		    && (name == "load_le16" || name == "load_le32" || name == "load_le64"
		        || name == "load_be16" || name == "load_be32" || name == "load_be64"))
		{
			const std::uint32_t bits =
				(name == "load_le64" || name == "load_be64") ? 64
				: (name == "load_le32" || name == "load_be32") ? 32
				                                               : 16;
			const Type ret_type = Type::Integer(bits, false, "u" + std::to_string(bits));
			const Type idx_type = Type::Integer(64, false, "usize");
			if (expression.arguments.size() != 2)
			{
				AddError(
					expression.span,
					"`" + name + "` requires `(const u8[] seq, usize offset)`"
				);
				result.type = Type::Error();
				return result;
			}
			ExpressionInfo seq = CheckExpression(*expression.arguments[0]);
			ExpressionInfo off = CheckExpression(*expression.arguments[1], &idx_type);
			if (seq.type.IsError() || off.type.IsError())
			{
				result.type = Type::Error();
				return result;
			}
			if (!seq.type.IsSequence() || !seq.type.element
			    || !seq.type.element->IsConcreteInteger() || seq.type.element->is_signed
			    || seq.type.element->bit_width != 8)
			{
				AddError(
					expression.arguments[0]->span,
					"`" + name + "` requires a `u8` slice or array as its first argument",
					"got " + seq.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			if (!MakeAssignable(*expression.arguments[1], off, idx_type, "`" + name + "` offset"))
			{
				result.type = Type::Error();
				return result;
			}
			if (m_enforce_reads && m_contract_depth == 0 && m_current_function
			    && (seq.type.kind == Type::Kind::Slice || seq.type.kind == Type::Kind::Pointer))
			{
				RecordFrameAccess(expression.arguments[0].get(), expression.span, false);
				std::unordered_set<const void*> roots;
				CollectFrameRoots(
					expression.arguments[0].get(),
					m_model,
					m_view_param_origins,
					roots
				);
				for (const ParameterSymbol& p: m_current_function->parameters)
					if (roots.count(p.symbol) != 0 && m_allowed_reads.count(p.symbol) == 0)
						AddError(
							expression.span,
							"cannot read parameter `" + p.name + "` not listed in `reads`"
						);
			}
			const bool is_sec =
				seq.type.is_secret || (seq.type.element && seq.type.element->is_secret);
			result.type = ret_type.WithSecret(is_sec);
			return result;
		}
		if (allow_builtin_intrinsic
		    && (name == "store_le16" || name == "store_le32" || name == "store_le64"
		        || name == "store_be16" || name == "store_be32" || name == "store_be64"))
		{
			if (m_contract_depth != 0 || m_in_lemma
			    || (m_current_function && m_current_function->is_spec))
				AddError(
					expression.span,
					"`" + name + "` cannot be used inside specifications, contracts, or lemmas"
				);
			const std::uint32_t bits =
				(name == "store_le64" || name == "store_be64") ? 64
				: (name == "store_le32" || name == "store_be32") ? 32
				                                                 : 16;
			const Type val_type = Type::Integer(bits, false, "u" + std::to_string(bits));
			const Type idx_type = Type::Integer(64, false, "usize");
			if (expression.arguments.size() != 3)
			{
				AddError(
					expression.span,
					"`" + name + "` requires `(u8[] seq, usize offset, " + val_type.ToString()
						+ " val)`"
				);
				result.type = Type::Error();
				return result;
			}
			ExpressionInfo seq = CheckExpression(*expression.arguments[0]);
			ExpressionInfo off = CheckExpression(*expression.arguments[1], &idx_type);
			ExpressionInfo val = CheckExpression(*expression.arguments[2], &val_type);
			if (seq.type.IsError() || off.type.IsError() || val.type.IsError())
			{
				result.type = Type::Error();
				return result;
			}
			if (!seq.type.IsSequence() || !seq.type.element
			    || !seq.type.element->IsConcreteInteger() || seq.type.element->is_signed
			    || seq.type.element->bit_width != 8)
			{
				AddError(
					expression.arguments[0]->span,
					"`" + name + "` requires a mutable `u8` slice or array as its first argument",
					"got " + seq.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			if (TypeContainsRefinementPredicate(*seq.type.element))
			{
				AddError(
					expression.arguments[0]->span,
					"`" + name + "` cannot store into slice or array with refined element type `"
						+ seq.type.element->ToString() + "`",
					"use element-wise assignments so each refined element predicate is verified"
				);
				result.type = Type::Error();
				return result;
			}
			const bool seq_mutable = seq.type.kind == Type::Kind::Slice
			                           ? !seq.type.is_const
			                           : (seq.is_mutable && !seq.type.is_const);
			if (!seq_mutable)
			{
				AddError(
					expression.arguments[0]->span,
					"`" + name + "` cannot write through an immutable `const` slice or array"
				);
				result.type = Type::Error();
				return result;
			}
			const bool dst_sec =
				seq.type.is_secret || (seq.type.element && seq.type.element->is_secret);
			if (val.type.is_secret && !dst_sec)
			{
				AddError(
					expression.arguments[2]->span,
					"cannot store `secret` value into public slice without `declassify(...)`"
				);
				result.type = Type::Error();
				return result;
			}
			if (!MakeAssignable(*expression.arguments[1], off, idx_type, "`" + name + "` offset")
			    || !MakeAssignable(
					*expression.arguments[2],
					val,
					val_type.WithSecret(dst_sec),
					"`" + name + "` value"
				))
			{
				result.type = Type::Error();
				return result;
			}
			if (m_enforce_modifies && m_current_function)
			{
				const bool through_view =
					seq.type.kind == Type::Kind::Slice || seq.type.kind == Type::Kind::Pointer
					|| IsTargetThroughSliceOrPointer(expression.arguments[0].get(), m_model);
				RecordFrameAccess(
					expression.arguments[0].get(),
					expression.span,
					true,
					true,
					through_view
				);
				std::unordered_set<const void*> roots;
				CollectFrameRoots(
					expression.arguments[0].get(),
					m_model,
					m_view_param_origins,
					roots
				);
				for (const ParameterSymbol& p: m_current_function->parameters)
					if (roots.count(p.symbol) != 0 && (p.out || through_view)
					    && m_allowed_modifies.count(p.symbol) == 0)
						AddError(
							expression.span,
							"cannot modify parameter `" + p.name + "` not listed in `modifies`"
						);
			}
			result.type = Type::Void();
			return result;
		}
		// =====================================================================
		// Pass 9b: First-class portable assembly builtins
		// =====================================================================
		if (allow_builtin_intrinsic)
		{
			auto is_vector_lane_expr = [&](const Expr& e) -> bool
			{
				const Expr* cur = &e;
				if (!cur || cur->kind != Expr::Kind::Index || !cur->first)
					return false;
				const ExpressionInfo* base_info = m_model.Get(cur->first.get());
				return base_info && (base_info->type.IsVector() || base_info->type.IsVectorMask());
			};
			auto check_out_lvalue = [&](const Expr& out_expr, const ExpressionInfo& out_info,
			                            const Type& expected_ty, bool needs_secret) -> bool
			{
				if (m_contract_depth != 0 || m_in_lemma
				    || (m_current_function && m_current_function->is_spec))
				{
					AddError(
						expression.span,
						"effectful builtin `" + name
							+ "` cannot be called inside contracts, assertions, specs, or lemmas"
					);
					return false;
				}
				if (!out_info.is_lvalue || !out_info.is_mutable)
				{
					AddError(
						out_expr.span,
						"`" + name + "` output argument must be a mutable lvalue"
					);
					return false;
				}
				if (is_vector_lane_expr(out_expr))
				{
					AddError(
						out_expr.span,
						"cannot pass SIMD vector lane as `" + name + "` output argument",
						"assign through a scalar temporary and write back to the vector lane"
					);
					return false;
				}
				if (TypeContainsRefinementPredicate(out_info.type))
				{
					AddError(
						out_expr.span,
						"`" + name + "` output argument cannot have refinement type `"
							+ out_info.type.ToString() + "`",
						"write into an unrefined `" + expected_ty.ToString()
							+ "` temporary and assign with a proved refinement check"
					);
					return false;
				}
				if (out_info.type.WithoutSecret() != expected_ty)
				{
					AddError(
						out_expr.span,
						"`" + name + "` output argument must have type `" + expected_ty.ToString()
							+ "`",
						"got `" + out_info.type.ToString() + "`"
					);
					return false;
				}
				if (needs_secret && !out_info.type.is_secret)
				{
					AddError(
						out_expr.span,
						"`" + name + "` cannot write `secret` output into non-secret variable `"
							+ out_info.type.ToString() + "`"
					);
					return false;
				}
				if (m_enforce_modifies && m_current_function)
				{
					const bool through_view = IsIndexOrDerefWrite(&out_expr);
					RecordFrameAccess(&out_expr, out_expr.span, true, true, through_view);
					std::unordered_set<const void*> roots;
					CollectFrameRoots(&out_expr, m_model, m_view_param_origins, roots);
					for (const ParameterSymbol& p: m_current_function->parameters)
						if (roots.count(p.symbol) != 0 && (p.out || through_view)
						    && m_allowed_modifies.count(p.symbol) == 0)
							AddError(
								out_expr.span,
								"cannot modify parameter `" + p.name
									+ "` not listed in `modifies`"
							);
				}
				return true;
			};

			if (name == "addc_u32" || name == "addc_u64" || name == "subb_u32"
			    || name == "subb_u64")
			{
				const bool is64 = (name == "addc_u64" || name == "subb_u64");
				const Type ty   = Type::Integer(is64 ? 64 : 32, false, is64 ? "u64" : "u32");
				if (expression.arguments.size() != 4)
				{
					AddError(
						expression.span,
						"`" + name + "` requires `(a, b, carry_in, out_carry)`"
					);
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a   = CheckExpression(*expression.arguments[0], &ty);
				ExpressionInfo b   = CheckExpression(*expression.arguments[1], &ty);
				ExpressionInfo cin = CheckExpression(*expression.arguments[2], &ty);
				const bool     prev_plain = m_in_plain_assign_target;
				m_in_plain_assign_target  = true;
				ExpressionInfo cout_arg   = CheckExpression(*expression.arguments[3]);
				m_in_plain_assign_target  = prev_plain;
				if (a.type.IsError() || b.type.IsError() || cin.type.IsError()
				    || cout_arg.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				const bool sec = a.type.is_secret || b.type.is_secret || cin.type.is_secret;
				if (!MakeAssignable(*expression.arguments[0], a, ty.WithSecret(a.type.is_secret), "`" + name + "` lhs")
				    || !MakeAssignable(*expression.arguments[1], b, ty.WithSecret(b.type.is_secret), "`" + name + "` rhs")
				    || !MakeAssignable(*expression.arguments[2], cin, ty.WithSecret(cin.type.is_secret), "`" + name + "` carry_in")
				    || !check_out_lvalue(*expression.arguments[3], cout_arg, ty, sec))
				{
					result.type = Type::Error();
					return result;
				}
				result.type = ty.WithSecret(sec);
				return result;
			}

			if (name == "mul_wide_u32" || name == "mul_wide_u64" || name == "mul_wide_i64"
			    || name == "clmul_u64")
			{
				const bool is_i64 = (name == "mul_wide_i64");
				const bool is32   = (name == "mul_wide_u32");
				const Type in_ty  = is_i64 ? Type::Integer(64, true, "i64")
				                  : is32   ? Type::Integer(32, false, "u32")
				                           : Type::Integer(64, false, "u64");
				const Type lo_ty  = is32 ? Type::Integer(32, false, "u32")
				                         : Type::Integer(64, false, "u64");
				if (expression.arguments.size() != 3)
				{
					AddError(expression.span, "`" + name + "` requires `(a, b, out_hi)`");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a          = CheckExpression(*expression.arguments[0], &in_ty);
				ExpressionInfo b          = CheckExpression(*expression.arguments[1], &in_ty);
				const bool     prev_plain = m_in_plain_assign_target;
				m_in_plain_assign_target  = true;
				ExpressionInfo hi         = CheckExpression(*expression.arguments[2]);
				m_in_plain_assign_target  = prev_plain;
				if (a.type.IsError() || b.type.IsError() || hi.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				const bool sec = a.type.is_secret || b.type.is_secret;
				if (!MakeAssignable(*expression.arguments[0], a, in_ty.WithSecret(a.type.is_secret), "`" + name + "` lhs")
				    || !MakeAssignable(*expression.arguments[1], b, in_ty.WithSecret(b.type.is_secret), "`" + name + "` rhs")
				    || !check_out_lvalue(*expression.arguments[2], hi, in_ty, sec))
				{
					result.type = Type::Error();
					return result;
				}
				result.type = lo_ty.WithSecret(sec);
				return result;
			}

			if (name == "umulh_u64" || name == "smulh_i64" || name == "pext32" || name == "pext64"
			    || name == "pdep32" || name == "pdep64" || name == "bzhi32" || name == "bzhi64")
			{
				const bool is_signed    = (name == "smulh_i64");
				const bool is_pext_pdep = (name == "pext32" || name == "pext64"
				                           || name == "pdep32" || name == "pdep64");
				const bool is_bzhi      = (name == "bzhi32" || name == "bzhi64");
				const bool is32         = (name == "pext32" || name == "pdep32"
				                           || name == "bzhi32");
				const Type ty = Type::Integer(
					is32 ? 32 : 64,
					is_signed,
					is_signed ? "i64" : (is32 ? "u32" : "u64")
				);
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires exactly 2 arguments");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a = CheckExpression(*expression.arguments[0], &ty);
				ExpressionInfo b = CheckExpression(*expression.arguments[1], &ty);
				if (a.type.IsError() || b.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (is_pext_pdep && b.type.is_secret)
				{
					AddError(
						expression.arguments[1]->span,
						"`" + name + "` mask cannot be `secret`",
						"hardware BMI2 `pext`/`pdep` has mask-dependent variable latency on AMD "
						"Zen 1/2 microarchitectures; pass a public mask or use constant-time bit "
						"manipulation"
					);
					result.type = Type::Error();
					return result;
				}
				if (is_bzhi && b.type.is_secret)
				{
					AddError(
						expression.arguments[1]->span,
						"`" + name + "` bit index cannot be `secret`",
						"portable fallback lowering may select on the bit index; pass a public "
						"index or use constant-time masking (`ct_select`)"
					);
					result.type = Type::Error();
					return result;
				}
				if (!MakeAssignable(*expression.arguments[0], a, ty.WithSecret(a.type.is_secret), "`" + name + "` lhs")
				    || !MakeAssignable(*expression.arguments[1], b, ty.WithSecret(b.type.is_secret), "`" + name + "` rhs"))
				{
					result.type = Type::Error();
					return result;
				}
				result.type = ty.WithSecret(a.type.is_secret || b.type.is_secret);
				return result;
			}

			if (name == "clmul_u64x2")
			{
				if (expression.arguments.size() != 3)
				{
					AddError(
						expression.span,
						"`clmul_u64x2` requires `(u64x2 a, u64x2 b, imm)` where `imm` is 0x00, "
						"0x01, 0x10, or 0x11"
					);
					result.type = Type::Error();
					return result;
				}
				const Type     vty    = *Type::ParseBuiltinVectorTypeName("u64x2");
				const Type     u32_ty = Type::Integer(32, false, "u32");
				ExpressionInfo a      = CheckExpression(*expression.arguments[0], &vty);
				ExpressionInfo b      = CheckExpression(*expression.arguments[1], &vty);
				ExpressionInfo imm    = CheckExpression(*expression.arguments[2], &u32_ty);
				if (a.type.IsError() || b.type.IsError() || imm.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (a.type.WithoutSecret() != vty || b.type.WithoutSecret() != vty)
				{
					AddError(
						expression.span,
						"`clmul_u64x2` requires two `u64x2` vector operands"
					);
					result.type = Type::Error();
					return result;
				}
				MakeAssignable(*expression.arguments[2], imm, u32_ty, "`clmul_u64x2` imm");
				if (!imm.interval.known || imm.interval.lower != imm.interval.upper
				    || (imm.interval.lower != 0x00 && imm.interval.lower != 0x01
				        && imm.interval.lower != 0x10 && imm.interval.lower != 0x11))
				{
					AddError(
						expression.arguments[2]->span,
						"`clmul_u64x2` immediate must be a compile-time constant in `{0x00, 0x01, "
						"0x10, 0x11}`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = vty.WithSecret(a.type.is_secret || b.type.is_secret);
				return result;
			}

			if (name == "rotl32" || name == "rotr32" || name == "rotl64" || name == "rotr64")
			{
				const bool is64   = (name == "rotl64" || name == "rotr64");
				const Type val_ty = Type::Integer(is64 ? 64 : 32, false, is64 ? "u64" : "u32");
				const Type cnt_ty = Type::Integer(32, false, "u32");
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires `(value, count)`");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo x = CheckExpression(*expression.arguments[0], &val_ty);
				ExpressionInfo k = CheckExpression(*expression.arguments[1], &cnt_ty);
				if (x.type.IsError() || k.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (k.type.is_secret)
				{
					AddError(
						expression.arguments[1]->span,
						"rotate count cannot be `secret` (variable-time shift/rotate side channel)"
					);
					result.type = Type::Error();
					return result;
				}
				if (!MakeAssignable(*expression.arguments[0], x, val_ty.WithSecret(x.type.is_secret), "`" + name + "` value")
				    || !MakeAssignable(*expression.arguments[1], k, cnt_ty, "`" + name + "` count"))
				{
					result.type = Type::Error();
					return result;
				}
				result.type = val_ty.WithSecret(x.type.is_secret);
				return result;
			}

			if (name == "ct_select")
			{
				if (expression.arguments.size() != 3)
				{
					AddError(
						expression.span,
						"`ct_select` requires `(cond, when_true, when_false)`"
					);
					result.type = Type::Error();
					return result;
				}
				const Type     bool_ty = Type::Bool();
				ExpressionInfo cond    = CheckExpression(*expression.arguments[0], &bool_ty);
				const Type*    br_exp  = expected && expected->IsConcreteInteger() ? nullptr : expected;
				ExpressionInfo a       = CheckExpression(*expression.arguments[1], br_exp);
				ExpressionInfo b       = CheckExpression(*expression.arguments[2], br_exp);
				if (cond.type.IsError() || a.type.IsError() || b.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (cond.type.WithoutSecret() != Type::Bool())
				{
					AddError(
						expression.arguments[0]->span,
						"`ct_select` condition must have type `bool` or `secret bool`"
					);
					result.type = Type::Error();
					return result;
				}
				if (a.type.kind == Type::Kind::UntypedInteger
				    && b.type.kind == Type::Kind::UntypedInteger && expected
				    && expected->IsConcreteInteger())
				{
					MakeAssignable(*expression.arguments[1], a, *expected, "`ct_select` branch");
					MakeAssignable(*expression.arguments[2], b, *expected, "`ct_select` branch");
				}
				if (a.type.kind == Type::Kind::UntypedInteger && b.type.IsConcreteInteger())
					MakeAssignable(
						*expression.arguments[1],
						a,
						b.type.WithoutSecret(),
						"`ct_select` branch"
					);
				if (b.type.kind == Type::Kind::UntypedInteger && a.type.IsConcreteInteger())
					MakeAssignable(
						*expression.arguments[2],
						b,
						a.type.WithoutSecret(),
						"`ct_select` branch"
					);
				if (a.type.WithoutSecret().WithoutRefinement()
				        != b.type.WithoutSecret().WithoutRefinement()
				    || (!a.type.IsConcreteInteger() && a.type.WithoutSecret() != Type::Bool()
				        && !a.type.IsVector()))
				{
					AddError(
						expression.span,
						"`ct_select` requires two matching integer, bool, or SIMD vector operands",
						"got `" + a.type.ToString() + "` and `" + b.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				const bool sec = cond.type.is_secret || a.type.is_secret || b.type.is_secret;
				if (sec && (a.type.IsFloat() || a.type.IsFloatVector()))
				{
					AddError(
						expression.span,
						"`ct_select` cannot produce a `secret` floating-point value",
						"floating-point hardware is not constant-time on subnormals"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = a.type.WithoutRefinement().WithSecret(sec);
				return result;
			}

			if (name == "declassify")
			{
				if (expression.arguments.size() != 1)
				{
					AddError(expression.span, "`declassify` requires exactly 1 argument");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo arg = CheckExpression(*expression.arguments[0]);
				if (arg.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!arg.type.is_secret)
				{
					AddError(
						expression.arguments[0]->span,
						"`declassify(...)` requires a `secret` value",
						"got public type `" + arg.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type            = arg.type.WithoutSecret();
				result.interval        = arg.interval;
				result.signed_constant = arg.signed_constant;
				return result;
			}

			if (name == "cpu_has" || name == "target_has")
			{
				const bool is_static = (name == "target_has");
				if (m_contract_depth != 0 || m_in_lemma
				    || (m_current_function && m_current_function->is_spec))
					AddError(
						expression.span,
						"`" + name + "(...)` cannot be used inside contracts, `spec`, or `lemma`",
						is_static ? "target ISA feature queries are code-generation dispatch hooks"
						          : "CPU feature detection depends on the runtime host CPU"
					);
				if (expression.arguments.size() != 1
				    || expression.arguments[0]->kind != Expr::Kind::String)
				{
					AddError(
						expression.span,
						"`" + name + "` requires a single string literal feature list",
						"example: `" + name + "(\"avx2\")` or `" + name
							+ "(\"pclmul,sse4.1\")`"
					);
					result.type = Type::Error();
					return result;
				}
				std::vector<std::string> parsed_feats;
				std::string              feat_err;
				if (!ParseTargetFeatureSpec(expression.arguments[0]->text, parsed_feats, feat_err))
				{
					AddError(expression.arguments[0]->span, feat_err);
					result.type = Type::Error();
					return result;
				}
				result.type            = Type::Bool();
				result.interval        = Interval{true, 0, 1};
				result.is_builtin_call = true;
				return result;
			}

			if (name == "likely" || name == "unlikely")
			{
				if (expression.arguments.size() != 1)
				{
					AddError(expression.span, "`" + name + "` requires a single `bool` condition");
					result.type = Type::Error();
					return result;
				}
				const Type     bool_ty = Type::Bool();
				ExpressionInfo arg     = CheckExpression(*expression.arguments[0], &bool_ty);
				if (arg.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (arg.type.is_secret)
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` cannot be applied to a `secret` condition",
						"branch weights can cause the backend to emit a conditional branch "
						"instead of constant-time code"
					);
					result.type = Type::Error();
					return result;
				}
				if (arg.type != Type::Bool())
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` requires a `bool` argument",
						"got `" + arg.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type            = Type::Bool();
				result.interval        = arg.interval;
				result.comptime_bool   = arg.comptime_bool;
				result.is_builtin_call = true;
				return result;
			}

			if (name == "prefetch_read" || name == "prefetch_write")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires `(slice, offset)`");
					result.type = Type::Error();
					return result;
				}
				const Type     idx_ty = Type::Integer(64, false, "usize");
				ExpressionInfo seq    = CheckExpression(*expression.arguments[0]);
				ExpressionInfo off    = CheckExpression(*expression.arguments[1], &idx_ty);
				if (seq.type.IsError() || off.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!seq.type.IsSequence())
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` requires a slice or array"
					);
					result.type = Type::Error();
					return result;
				}
				if (!MakeAssignable(*expression.arguments[1], off, idx_ty, "`" + name + "` offset"))
				{
					result.type = Type::Error();
					return result;
				}
				if (name == "prefetch_read")
				{
					if (m_enforce_reads && m_contract_depth == 0 && m_current_function
					    && (seq.type.kind == Type::Kind::Slice
					        || seq.type.kind == Type::Kind::Pointer))
					{
						RecordFrameAccess(expression.arguments[0].get(), expression.span, false);
						std::unordered_set<const void*> roots;
						CollectFrameRoots(
							expression.arguments[0].get(),
							m_model,
							m_view_param_origins,
							roots
						);
						for (const ParameterSymbol& p: m_current_function->parameters)
							if (roots.count(p.symbol) != 0
							    && m_allowed_reads.count(p.symbol) == 0)
								AddError(
									expression.span,
									"cannot read parameter `" + p.name
										+ "` not listed in `reads`"
								);
					}
				}
				else
				{
					if (m_enforce_modifies && m_contract_depth == 0 && m_current_function)
					{
						const bool through_view =
							seq.type.kind == Type::Kind::Slice
							|| seq.type.kind == Type::Kind::Pointer
							|| IsTargetThroughSliceOrPointer(
								expression.arguments[0].get(),
								m_model
							);
						RecordFrameAccess(
							expression.arguments[0].get(),
							expression.span,
							true,
							true,
							through_view
						);
						std::unordered_set<const void*> roots;
						CollectFrameRoots(
							expression.arguments[0].get(),
							m_model,
							m_view_param_origins,
							roots
						);
						for (const ParameterSymbol& p: m_current_function->parameters)
							if (roots.count(p.symbol) != 0 && (p.out || through_view)
							    && m_allowed_modifies.count(p.symbol) == 0)
								AddError(
									expression.span,
									"cannot modify parameter `" + p.name
										+ "` not listed in `modifies`"
								);
					}
				}
				result.type = Type::Void();
				return result;
			}
		}
		if (allow_builtin_intrinsic
		    && (name == "simd_mismatch_u8x16" || name == "simd_mismatch_u8x32"))
		{
			const bool is_32    = (name == "simd_mismatch_u8x32");
			const Type idx_type = Type::Integer(64, false, "usize");
			if (expression.arguments.size() != 4)
			{
				AddError(
					expression.span,
					"`" + name
						+ "` requires `(const u8[] a, usize a_off, const u8[] b, usize b_off)`"
				);
				result.type = Type::Error();
				return result;
			}
			ExpressionInfo a_seq = CheckExpression(*expression.arguments[0]);
			ExpressionInfo a_off = CheckExpression(*expression.arguments[1], &idx_type);
			ExpressionInfo b_seq = CheckExpression(*expression.arguments[2]);
			ExpressionInfo b_off = CheckExpression(*expression.arguments[3], &idx_type);
			if (a_seq.type.IsError() || a_off.type.IsError() || b_seq.type.IsError()
			    || b_off.type.IsError())
			{
				result.type = Type::Error();
				return result;
			}
			auto is_u8_seq = [](const Type& t)
			{
				return t.IsSequence() && t.element && t.element->IsConcreteInteger()
				    && !t.element->is_signed && t.element->bit_width == 8;
			};
			if (!is_u8_seq(a_seq.type))
			{
				AddError(
					expression.arguments[0]->span,
					"`" + name + "` requires a `u8` slice or array as its first argument",
					"got " + a_seq.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			if (!is_u8_seq(b_seq.type))
			{
				AddError(
					expression.arguments[2]->span,
					"`" + name + "` requires a `u8` slice or array as its third argument",
					"got " + b_seq.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			if (!MakeAssignable(
					*expression.arguments[1],
					a_off,
					idx_type,
					"`" + name + "` offset"
				)
			    || !MakeAssignable(
					*expression.arguments[3],
					b_off,
					idx_type,
					"`" + name + "` offset"
				))
			{
				result.type = Type::Error();
				return result;
			}
			if (m_enforce_reads && m_contract_depth == 0 && m_current_function)
			{
				for (const std::size_t ai: {std::size_t{0}, std::size_t{2}})
				{
					const ExpressionInfo& sinfo = (ai == 0) ? a_seq : b_seq;
					if (sinfo.type.kind != Type::Kind::Slice
					    && sinfo.type.kind != Type::Kind::Pointer)
						continue;
					RecordFrameAccess(expression.arguments[ai].get(), expression.span, false);
					std::unordered_set<const void*> roots;
					CollectFrameRoots(
						expression.arguments[ai].get(),
						m_model,
						m_view_param_origins,
						roots
					);
					for (const ParameterSymbol& p: m_current_function->parameters)
						if (roots.count(p.symbol) != 0 && m_allowed_reads.count(p.symbol) == 0)
							AddError(
								expression.span,
								"cannot read parameter `" + p.name + "` not listed in `reads`"
							);
				}
			}
			const bool is_sec =
				a_seq.type.is_secret || (a_seq.type.element && a_seq.type.element->is_secret)
				|| b_seq.type.is_secret || (b_seq.type.element && b_seq.type.element->is_secret);
			result.type            = Type::Integer(32, false, "u32").WithSecret(is_sec);
			result.interval        = Interval{true, 0, static_cast<std::uint64_t>(is_32 ? 32 : 16)};
			result.is_builtin_call = true;
			return result;
		}
		if (allow_builtin_intrinsic && name == "cfg")
		{
			if (expression.arguments.size() != 1
			    || expression.arguments[0]->kind != Expr::Kind::String)
			{
				AddError(
					expression.span,
					"`cfg` requires a single string literal flag name, e.g. `cfg(\"fast_encode\")`"
				);
				result.type = Type::Error();
				return result;
			}
			const DecodedByteLiteral decoded = DecodeByteLiteral(expression.arguments[0]->text);
			if (!decoded.valid || decoded.bytes.empty())
			{
				AddError(
					expression.arguments[0]->span,
					"invalid compile-time flag name in `cfg(...)`",
					decoded.valid ? "flag name cannot be empty" : decoded.error
				);
				result.type = Type::Error();
				return result;
			}
			const std::string flag_name(
				reinterpret_cast<const char*>(decoded.bytes.data()),
				decoded.bytes.size()
			);
			const auto it  = m_check_options.cfg_flags.find(flag_name);
			const bool val = (it != m_check_options.cfg_flags.end()) ? it->second : false;
			ExpressionInfo arg_info;
			arg_info.type          = Type::Array(Type::Integer(8, false, "u8"), decoded.bytes.size());
			arg_info.type.is_const = true;
			m_model.expressions[expression.arguments[0].get()] = arg_info;
			result.type            = Type::Bool();
			result.comptime_bool   = val;
			result.interval        = Interval::Exact(val ? 1 : 0);
			result.is_builtin_call = true;
			return result;
		}
		// =====================================================================
		// Pass 9a: First-class verified portable SIMD builtins
		// =====================================================================
		if (allow_builtin_intrinsic)
		{
			auto check_seq_reads = [&](const Expr& seq_expr, const ExpressionInfo& seq_info)
			{
				if (m_enforce_reads && m_contract_depth == 0 && m_current_function
				    && (seq_info.type.kind == Type::Kind::Slice
				        || seq_info.type.kind == Type::Kind::Pointer))
				{
					RecordFrameAccess(&seq_expr, expression.span, false);
					std::unordered_set<const void*> roots;
					CollectFrameRoots(&seq_expr, m_model, m_view_param_origins, roots);
					for (const ParameterSymbol& p: m_current_function->parameters)
						if (roots.count(p.symbol) != 0 && m_allowed_reads.count(p.symbol) == 0)
							AddError(
								expression.span,
								"cannot read parameter `" + p.name + "` not listed in `reads`"
							);
				}
			};
			auto check_seq_modifies = [&](const Expr& seq_expr, const ExpressionInfo& seq_info)
			{
				if (m_enforce_modifies && m_current_function)
				{
					const bool through_view =
						seq_info.type.kind == Type::Kind::Slice
						|| seq_info.type.kind == Type::Kind::Pointer
						|| IsTargetThroughSliceOrPointer(&seq_expr, m_model);
					RecordFrameAccess(&seq_expr, expression.span, true, true, through_view);
					std::unordered_set<const void*> roots;
					CollectFrameRoots(&seq_expr, m_model, m_view_param_origins, roots);
					for (const ParameterSymbol& p: m_current_function->parameters)
						if (roots.count(p.symbol) != 0 && (p.out || through_view)
						    && m_allowed_modifies.count(p.symbol) == 0)
							AddError(
								expression.span,
								"cannot modify parameter `" + p.name
									+ "` not listed in `modifies`"
							);
				}
			};
			auto parse_vec_type_arg = [&](const Expr& type_arg, bool allow_mask)
				-> std::optional<Type>
			{
				if (type_arg.kind != Expr::Kind::Name)
				{
					AddError(
						type_arg.span,
						"`" + name + "` requires a SIMD "
							+ (allow_mask ? "vector or mask" : "vector")
							+ " type name as its first argument"
					);
					return std::nullopt;
				}
				const auto vt = Type::ParseBuiltinVectorTypeName(type_arg.text);
				if (!vt || (!allow_mask && !vt->IsVector())
				    || (allow_mask && !vt->IsVector() && !vt->IsVectorMask()))
				{
					AddError(
						type_arg.span,
						"`" + type_arg.text + "` is not a valid SIMD "
							+ (allow_mask ? "vector or mask" : "vector") + " type"
					);
					return std::nullopt;
				}
				ExpressionInfo ti;
				ti.type                       = *vt;
				m_model.expressions[&type_arg] = ti;
				return vt;
			};

			// Memory loads: vload(VecT, seq, off), vload_bytes(VecT, bytes, off),
			// vload_partial(VecT, seq, off, count)
			if (name == "vload" || name == "vload_bytes" || name == "vload_partial")
			{
				const bool        is_partial = (name == "vload_partial");
				const bool        is_bytes   = (name == "vload_bytes");
				const std::size_t need_args  = is_partial ? 4 : 3;
				if (expression.arguments.size() != need_args)
				{
					AddError(
						expression.span,
						"`" + name + "` requires " + std::to_string(need_args) + " arguments"
					);
					result.type = Type::Error();
					return result;
				}
				const auto vt = parse_vec_type_arg(*expression.arguments[0], false);
				const Type idx_type = Type::Integer(64, false, "usize");
				ExpressionInfo seq  = CheckExpression(*expression.arguments[1]);
				ExpressionInfo off  = CheckExpression(*expression.arguments[2], &idx_type);
				ExpressionInfo cnt;
				if (is_partial)
					cnt = CheckExpression(*expression.arguments[3], &idx_type);
				if (!vt || seq.type.IsError() || off.type.IsError()
				    || (is_partial && cnt.type.IsError()))
				{
					result.type = Type::Error();
					return result;
				}
				const Type expected_elem =
					is_bytes ? Type::Integer(8, false, "u8") : *vt->element;
				if (!seq.type.IsSequence() || !seq.type.element
				    || seq.type.element->WithoutSecret().WithoutRefinement() != expected_elem)
				{
					AddError(
						expression.arguments[1]->span,
						"`" + name + "` requires a `" + expected_elem.ToString()
							+ "` slice or array",
						"got " + seq.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				if (!MakeAssignable(*expression.arguments[2], off, idx_type, "`" + name + "` offset")
				    || (is_partial
				        && !MakeAssignable(
							*expression.arguments[3],
							cnt,
							idx_type,
							"`" + name + "` count"
						)))
				{
					result.type = Type::Error();
					return result;
				}
				check_seq_reads(*expression.arguments[1], seq);
				const bool is_sec =
					seq.type.is_secret || (seq.type.element && seq.type.element->is_secret);
				if (is_sec && vt->IsFloatVector())
				{
					AddError(
						expression.span,
						"`" + name + "` cannot load `secret` data into floating-point vector `"
							+ vt->ToString() + "`",
						"floating-point hardware is not constant-time on subnormals"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = vt->WithSecret(is_sec);
				return result;
			}

			// Memory stores: vstore(seq, off, vec), vstore_bytes(bytes, off, vec),
			// vstore_stream(seq, off, vec), vstore_partial(seq, off, count, vec)
			if (name == "vstore" || name == "vstore_bytes" || name == "vstore_stream"
			    || name == "vstore_partial")
			{
				if (m_contract_depth != 0 || m_in_lemma
				    || (m_current_function && m_current_function->is_spec))
				{
					AddError(
						expression.span,
						"`" + name + "` cannot be used inside specifications, contracts, or lemmas"
					);
					result.type = Type::Error();
					return result;
				}
				const bool        is_partial = (name == "vstore_partial");
				const bool        is_bytes   = (name == "vstore_bytes");
				const std::size_t need_args  = is_partial ? 4 : 3;
				if (expression.arguments.size() != need_args)
				{
					AddError(
						expression.span,
						"`" + name + "` requires " + std::to_string(need_args) + " arguments"
					);
					result.type = Type::Error();
					return result;
				}
				const Type     idx_type = Type::Integer(64, false, "usize");
				ExpressionInfo seq      = CheckExpression(*expression.arguments[0]);
				ExpressionInfo off      = CheckExpression(*expression.arguments[1], &idx_type);
				ExpressionInfo cnt;
				if (is_partial)
					cnt = CheckExpression(*expression.arguments[2], &idx_type);
				ExpressionInfo vec = CheckExpression(*expression.arguments[need_args - 1]);
				if (seq.type.IsError() || off.type.IsError() || vec.type.IsError()
				    || (is_partial && cnt.type.IsError()))
				{
					result.type = Type::Error();
					return result;
				}
				if (!vec.type.IsVector() || !vec.type.element)
				{
					AddError(
						expression.arguments[need_args - 1]->span,
						"`" + name + "` value must be a SIMD vector",
						"got " + vec.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				const Type expected_elem =
					is_bytes ? Type::Integer(8, false, "u8") : *vec.type.element;
				if (!seq.type.IsSequence() || !seq.type.element
				    || seq.type.element->WithoutSecret().WithoutRefinement() != expected_elem)
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` requires a mutable `" + expected_elem.ToString()
							+ "` slice or array",
						"got " + seq.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				if (TypeContainsRefinementPredicate(*seq.type.element))
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` cannot store into slice or array with refined element type `"
							+ seq.type.element->ToString() + "`",
						"use element-wise assignments so each refined element predicate is verified"
					);
					result.type = Type::Error();
					return result;
				}
				const bool seq_mutable = seq.type.kind == Type::Kind::Slice
				                           ? !seq.type.is_const
				                           : (seq.is_mutable && !seq.type.is_const);
				if (!seq_mutable)
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` cannot write through an immutable `const` slice or array"
					);
					result.type = Type::Error();
					return result;
				}
				const bool dst_secret =
					seq.type.is_secret || (seq.type.element && seq.type.element->is_secret);
				if (vec.type.is_secret && !dst_secret)
				{
					AddError(
						expression.arguments[need_args - 1]->span,
						"cannot store `secret` vector into public slice without `declassify(...)`"
					);
					result.type = Type::Error();
					return result;
				}
				if (!MakeAssignable(*expression.arguments[1], off, idx_type, "`" + name + "` offset")
				    || (is_partial
				        && !MakeAssignable(
							*expression.arguments[2],
							cnt,
							idx_type,
							"`" + name + "` count"
						)))
				{
					result.type = Type::Error();
					return result;
				}
				check_seq_modifies(*expression.arguments[0], seq);
				result.type = Type::Void();
				return result;
			}

			// Binary lane-wise integer/float SIMD ops: vadd_sat, vsub_sat, vmin, vmax,
			// vabs_diff, vavg, vavg_round, vzip_lo, vzip_hi, vunzip_lo, vunzip_hi
			if (name == "vadd_sat" || name == "vsub_sat" || name == "vmin" || name == "vmax"
			    || name == "vabs_diff" || name == "vavg" || name == "vavg_round"
			    || name == "vzip_lo" || name == "vzip_hi" || name == "vunzip_lo"
			    || name == "vunzip_hi")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires exactly 2 vector arguments");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a = CheckExpression(*expression.arguments[0]);
				ExpressionInfo b = CheckExpression(*expression.arguments[1]);
				if (a.type.IsError() || b.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!a.type.IsVector() || a.type.WithoutSecret() != b.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"`" + name + "` requires two vectors of the same type",
						"got `" + a.type.ToString() + "` and `" + b.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				const bool needs_int =
					(name == "vadd_sat" || name == "vsub_sat" || name == "vabs_diff"
					 || name == "vavg" || name == "vavg_round");
				const bool needs_unsigned =
					(name == "vabs_diff" || name == "vavg" || name == "vavg_round");
				if (needs_int && !a.type.IsIntegerVector())
				{
					AddError(
						expression.span,
						"`" + name + "` requires integer vectors",
						"got `" + a.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				if (needs_unsigned && a.type.is_signed)
				{
					AddError(
						expression.span,
						"`" + name + "` requires unsigned integer vectors",
						"got `" + a.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				const bool sec = a.type.is_secret || b.type.is_secret;
				if (sec && a.type.IsFloatVector())
				{
					AddError(
						expression.span,
						"`" + name + "` cannot operate on `secret` floating-point vectors"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = a.type.WithSecret(sec);
				return result;
			}

			if (name == "vabs")
			{
				if (expression.arguments.size() != 1)
				{
					AddError(expression.span, "`vabs` requires exactly 1 vector argument");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a = CheckExpression(*expression.arguments[0]);
				if (a.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!a.type.IsVector() || (!a.type.IsFloatVector() && !a.type.is_signed))
				{
					AddError(
						expression.arguments[0]->span,
						"`vabs` requires a signed integer or floating-point vector",
						"got `" + a.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = a.type;
				return result;
			}

			if (name == "vfma")
			{
				if (expression.arguments.size() != 3)
				{
					AddError(expression.span, "`vfma` requires 3 floating-point vector arguments");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a = CheckExpression(*expression.arguments[0]);
				ExpressionInfo b = CheckExpression(*expression.arguments[1]);
				ExpressionInfo c = CheckExpression(*expression.arguments[2]);
				if (a.type.IsError() || b.type.IsError() || c.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!a.type.IsFloatVector() || a.type.WithoutSecret() != b.type.WithoutSecret()
				    || a.type.WithoutSecret() != c.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"`vfma` requires three matching floating-point vectors"
					);
					result.type = Type::Error();
					return result;
				}
				if (a.type.is_secret || b.type.is_secret || c.type.is_secret)
				{
					AddError(
						expression.span,
						"`vfma` cannot operate on `secret` floating-point vectors",
						"floating-point hardware is not constant-time on subnormals"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = a.type;
				return result;
			}

			// Type-parameterized vector conversions: vcast(DstVecT, v), vbitcast(DstVecT, v)
			if (name == "vcast" || name == "vbitcast")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(
						expression.span,
						"`" + name + "` requires `(DstVecT, value)`"
					);
					result.type = Type::Error();
					return result;
				}
				const auto     dst = parse_vec_type_arg(*expression.arguments[0], false);
				ExpressionInfo src = CheckExpression(*expression.arguments[1]);
				if (!dst || src.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!src.type.IsVector() || !src.type.element)
				{
					AddError(
						expression.arguments[1]->span,
						"`" + name + "` source must be a SIMD vector",
						"got `" + src.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				if (name == "vbitcast")
				{
					if (dst->bit_width != src.type.bit_width)
					{
						AddError(
							expression.span,
							"`vbitcast` requires vectors of identical total bit width",
							"source is " + std::to_string(src.type.bit_width) + " bits, target is "
								+ std::to_string(dst->bit_width) + " bits"
						);
						result.type = Type::Error();
						return result;
					}
				}
				else
				{
					if (dst->array_length != src.type.array_length)
					{
						AddError(
							expression.span,
							"`vcast` requires vectors with identical lane counts",
							"source has " + std::to_string(src.type.array_length)
								+ " lanes, target has " + std::to_string(dst->array_length)
						);
						result.type = Type::Error();
						return result;
					}
					if (src.type.IsFloatVector() && dst->IsIntegerVector())
					{
						AddError(
							expression.span,
							"float-to-integer `vcast` is not supported without proved per-lane "
							"finite in-range bounds",
							"`wrapping { ... }` does not define out-of-range float-to-integer "
							"conversions; convert via proved scalar `trunc(...)`"
						);
						result.type = Type::Error();
						return result;
					}
				}
				if (src.type.is_secret && dst->IsFloatVector())
				{
					AddError(
						expression.span,
						"cannot convert `secret` vector to floating-point vector `"
							+ dst->ToString() + "`",
						"floating-point hardware is not constant-time on subnormals; use explicit "
						"`declassify(...)` first if intentional"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = dst->WithSecret(src.type.is_secret);
				return result;
			}

			if (name == "vwiden_lo" || name == "vwiden_hi")
			{
				if (expression.arguments.size() != 1)
				{
					AddError(expression.span, "`" + name + "` requires 1 integer vector argument");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo src = CheckExpression(*expression.arguments[0]);
				if (src.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!src.type.IsIntegerVector() || !src.type.element
				    || src.type.array_length < 4
				    || (src.type.element->bit_width != 8 && src.type.element->bit_width != 16
				        && src.type.element->bit_width != 32))
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` requires an 8/16/32-bit integer vector with at least 4 "
						"lanes",
						"got `" + src.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				const Type wide_elem = Type::Integer(
					src.type.element->bit_width * 2,
					src.type.element->is_signed
				);
				result.type = Type::Vector(wide_elem, src.type.array_length / 2)
				                  .WithSecret(src.type.is_secret);
				return result;
			}

			if (name == "vnarrow_sat" || name == "vnarrow_trunc")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires 2 integer vector arguments");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo lo = CheckExpression(*expression.arguments[0]);
				ExpressionInfo hi = CheckExpression(*expression.arguments[1]);
				if (lo.type.IsError() || hi.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!lo.type.IsIntegerVector() || !lo.type.element
				    || lo.type.WithoutSecret() != hi.type.WithoutSecret()
				    || lo.type.array_length > 32
				    || (lo.type.element->bit_width != 16 && lo.type.element->bit_width != 32
				        && lo.type.element->bit_width != 64))
				{
					AddError(
						expression.span,
						"`" + name + "` requires two matching 16/32/64-bit integer vectors with "
						"<= 32 lanes",
						"got `" + lo.type.ToString() + "` and `" + hi.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				const Type narrow_elem = Type::Integer(
					lo.type.element->bit_width / 2,
					lo.type.element->is_signed
				);
				result.type = Type::Vector(narrow_elem, lo.type.array_length * 2)
				                  .WithSecret(lo.type.is_secret || hi.type.is_secret);
				return result;
			}

			// Mask & select builtins
			if (name == "vselect")
			{
				if (expression.arguments.size() != 3)
				{
					AddError(expression.span, "`vselect` requires `(mask, when_true, when_false)`");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo m = CheckExpression(*expression.arguments[0]);
				ExpressionInfo a = CheckExpression(*expression.arguments[1]);
				ExpressionInfo b = CheckExpression(*expression.arguments[2]);
				if (m.type.IsError() || a.type.IsError() || b.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!m.type.IsVectorMask() || !a.type.IsVector()
				    || a.type.WithoutSecret() != b.type.WithoutSecret()
				    || m.type.array_length != a.type.array_length)
				{
					AddError(
						expression.span,
						"`vselect` requires a matching mask and two identical vector types"
					);
					result.type = Type::Error();
					return result;
				}
				const bool sec = m.type.is_secret || a.type.is_secret || b.type.is_secret;
				if (sec && a.type.IsFloatVector())
				{
					AddError(
						expression.span,
						"`vselect` cannot produce a `secret` floating-point vector",
						"floating-point hardware is not constant-time on subnormals"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = a.type.WithSecret(sec);
				return result;
			}

			if (name == "vmovemask" || name == "vany" || name == "vall")
			{
				if (expression.arguments.size() != 1)
				{
					AddError(expression.span, "`" + name + "` requires 1 vector mask argument");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo m = CheckExpression(*expression.arguments[0]);
				if (m.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!m.type.IsVectorMask())
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` requires a vector mask (`maskN`)",
						"got `" + m.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = (name == "vmovemask" ? Type::Integer(64, false, "u64") : Type::Bool())
				                  .WithSecret(m.type.is_secret);
				return result;
			}

			if (name == "vmask_first" || name == "vmask_from_bits")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires `(maskN, value)`");
					result.type = Type::Error();
					return result;
				}
				const auto mt = parse_vec_type_arg(*expression.arguments[0], true);
				const Type val_ty = (name == "vmask_first") ? Type::Integer(64, false, "usize")
				                                            : Type::Integer(64, false, "u64");
				ExpressionInfo v = CheckExpression(*expression.arguments[1], &val_ty);
				if (!mt || !mt->IsVectorMask() || v.type.IsError())
				{
					if (mt && !mt->IsVectorMask())
						AddError(
							expression.arguments[0]->span,
							"`" + name + "` requires a mask type (`maskN`) as its first argument"
						);
					result.type = Type::Error();
					return result;
				}
				if (!MakeAssignable(
						*expression.arguments[1],
						v,
						val_ty.WithSecret(v.type.is_secret),
						"`" + name + "` argument"
					))
				{
					result.type = Type::Error();
					return result;
				}
				result.type = mt->WithSecret(v.type.is_secret);
				return result;
			}

			if (name == "vshuffle")
			{
				if (expression.arguments.size() < 4)
				{
					AddError(
						expression.span,
						"`vshuffle` requires `(a, b, idx0, idx1, ...)`"
					);
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a = CheckExpression(*expression.arguments[0]);
				ExpressionInfo b = CheckExpression(*expression.arguments[1]);
				if (a.type.IsError() || b.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!a.type.IsVector() || a.type.WithoutSecret() != b.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"`vshuffle` requires two matching SIMD vectors"
					);
					result.type = Type::Error();
					return result;
				}
				const std::uint64_t lanes = a.type.array_length;
				if (expression.arguments.size() != 2 + lanes)
				{
					AddError(
						expression.span,
						"`vshuffle` expects " + std::to_string(lanes) + " constant lane indices"
					);
					result.type = Type::Error();
					return result;
				}
				const Type u32_ty = Type::Integer(32, false, "u32");
				for (std::size_t i = 2; i < expression.arguments.size(); ++i)
				{
					ExpressionInfo idx = CheckExpression(*expression.arguments[i], &u32_ty);
					MakeAssignable(*expression.arguments[i], idx, u32_ty, "`vshuffle` index");
					if (!idx.interval.known || idx.interval.lower != idx.interval.upper
					    || idx.interval.lower >= 2 * lanes)
					{
						AddError(
							expression.arguments[i]->span,
							"`vshuffle` lane index must be a compile-time constant in `0.."
								+ std::to_string(2 * lanes - 1) + "`"
						);
						result.type = Type::Error();
						return result;
					}
				}
				const bool sec = a.type.is_secret || b.type.is_secret;
				if (sec && a.type.IsFloatVector())
				{
					AddError(
						expression.span,
						"`" + name + "` cannot operate on `secret` floating-point vectors"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = a.type.WithSecret(sec);
				return result;
			}

			if (name == "vpshufb")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`vpshufb` requires `(table, indices)`");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo tbl = CheckExpression(*expression.arguments[0]);
				ExpressionInfo idx = CheckExpression(*expression.arguments[1]);
				if (tbl.type.IsError() || idx.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!tbl.type.IsIntegerVector() || !tbl.type.element
				    || tbl.type.element->bit_width != 8 || tbl.type.element->is_signed
				    || (tbl.type.array_length != 16 && tbl.type.array_length != 32
				        && tbl.type.array_length != 64)
				    || tbl.type.WithoutSecret() != idx.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"`vpshufb` requires two matching `u8x16`, `u8x32`, or `u8x64` vectors",
						"got `" + tbl.type.ToString() + "` and `" + idx.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = tbl.type.WithSecret(tbl.type.is_secret || idx.type.is_secret);
				return result;
			}

			if (name == "vshift_lanes_left" || name == "vshift_lanes_right")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires `(vec, constant_lanes)`");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo v      = CheckExpression(*expression.arguments[0]);
				const Type     u32_ty = Type::Integer(32, false, "u32");
				ExpressionInfo k      = CheckExpression(*expression.arguments[1], &u32_ty);
				if (v.type.IsError() || k.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!v.type.IsVector())
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` requires a SIMD vector"
					);
					result.type = Type::Error();
					return result;
				}
				MakeAssignable(*expression.arguments[1], k, u32_ty, "`" + name + "` count");
				if (!k.interval.known || k.interval.lower != k.interval.upper
				    || k.interval.lower > v.type.array_length)
				{
					AddError(
						expression.arguments[1]->span,
						"`" + name + "` lane shift must be a compile-time constant in `0.."
							+ std::to_string(v.type.array_length) + "`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = v.type;
				return result;
			}

			// Horizontal reductions & dot products
			if (name == "vhsum" || name == "vhsum_wide" || name == "vhmin" || name == "vhmax")
			{
				if (expression.arguments.size() != 1)
				{
					AddError(expression.span, "`" + name + "` requires 1 SIMD vector argument");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo v = CheckExpression(*expression.arguments[0]);
				if (v.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!v.type.IsVector() || !v.type.element)
				{
					AddError(
						expression.arguments[0]->span,
						"`" + name + "` requires a SIMD vector",
						"got `" + v.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				if (name == "vhsum_wide")
				{
					if (!v.type.IsIntegerVector())
					{
						AddError(
							expression.arguments[0]->span,
							"`vhsum_wide` requires an integer SIMD vector"
						);
						result.type = Type::Error();
						return result;
					}
					result.type = Type::Integer(64, v.type.is_signed, v.type.is_signed ? "i64" : "u64")
					                  .WithSecret(v.type.is_secret);
				}
				else
				{
					result.type = v.type.element->WithSecret(v.type.is_secret);
				}
				return result;
			}

			if (name == "vsad")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`vsad` requires two matching `u8xN` vectors");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a = CheckExpression(*expression.arguments[0]);
				ExpressionInfo b = CheckExpression(*expression.arguments[1]);
				if (a.type.IsError() || b.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				if (!a.type.IsIntegerVector() || !a.type.element || a.type.element->bit_width != 8
				    || a.type.element->is_signed
				    || a.type.WithoutSecret() != b.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"`vsad` requires two matching `u8x8`, `u8x16`, `u8x32`, or `u8x64` vectors",
						"got `" + a.type.ToString() + "` and `" + b.type.ToString() + "`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = Type::Integer(64, false, "u64")
				                  .WithSecret(a.type.is_secret || b.type.is_secret);
				return result;
			}

			if (name == "vdot_i16" || name == "vdot_u8_i8" || name == "vdot_u8_u8")
			{
				if (expression.arguments.size() != 2)
				{
					AddError(expression.span, "`" + name + "` requires 2 SIMD vector arguments");
					result.type = Type::Error();
					return result;
				}
				ExpressionInfo a = CheckExpression(*expression.arguments[0]);
				ExpressionInfo b = CheckExpression(*expression.arguments[1]);
				if (a.type.IsError() || b.type.IsError())
				{
					result.type = Type::Error();
					return result;
				}
				const bool sec = a.type.is_secret || b.type.is_secret;
				if (name == "vdot_i16")
				{
					if (!a.type.IsIntegerVector() || !a.type.element
					    || a.type.element->bit_width != 16 || !a.type.element->is_signed
					    || a.type.WithoutSecret() != b.type.WithoutSecret()
					    || a.type.array_length < 4)
					{
						AddError(
							expression.span,
							"`vdot_i16` requires two matching `i16x4`/`i16x8`/`i16x16`/`i16x32` "
							"vectors"
						);
						result.type = Type::Error();
						return result;
					}
					result.type =
						Type::Vector(Type::Integer(32, true, "i32"), a.type.array_length / 2)
							.WithSecret(sec);
					return result;
				}
				if (name == "vdot_u8_i8")
				{
					if (!a.type.IsIntegerVector() || !a.type.element
					    || a.type.element->bit_width != 8 || a.type.element->is_signed
					    || !b.type.IsIntegerVector() || !b.type.element
					    || b.type.element->bit_width != 8 || !b.type.element->is_signed
					    || a.type.array_length != b.type.array_length || a.type.array_length < 8)
					{
						AddError(
							expression.span,
							"`vdot_u8_i8` requires `(u8xN, i8xN)` with matching lane count >= 8"
						);
						result.type = Type::Error();
						return result;
					}
					result.type =
						Type::Vector(Type::Integer(16, true, "i16"), a.type.array_length / 2)
							.WithSecret(sec);
					return result;
				}
				// vdot_u8_u8
				if (!a.type.IsIntegerVector() || !a.type.element || a.type.element->bit_width != 8
				    || a.type.element->is_signed
				    || a.type.WithoutSecret() != b.type.WithoutSecret()
				    || a.type.array_length < 8)
				{
					AddError(
						expression.span,
						"`vdot_u8_u8` requires two matching `u8x8`/`u8x16`/`u8x32`/`u8x64` vectors"
					);
					result.type = Type::Error();
					return result;
				}
				result.type =
					Type::Vector(Type::Integer(32, false, "u32"), a.type.array_length / 4)
						.WithSecret(sec);
				return result;
			}
		}

		if (!qualified_import_call && !in_scope_user_function
		    && Type::ParseBuiltinVectorTypeName(name).has_value())
		{
			const Type target = *Type::ParseBuiltinVectorTypeName(name);
			if (expression.arguments.size() != 1)
			{
				AddError(
					expression.span,
					"vector splat `" + name + "(value)` requires exactly one scalar argument"
				);
				result.type = Type::Error();
				return result;
			}
			const Type     lane_type = target.IsVectorMask() ? Type::Bool() : *target.element;
			ExpressionInfo scalar    = CheckExpression(*expression.arguments[0], &lane_type);
			const Type     expected_lane = lane_type.WithSecret(scalar.type.is_secret);
			if (!MakeAssignable(
					*expression.arguments[0],
					scalar,
					expected_lane,
					"vector splat value"
				))
			{
				result.type = Type::Error();
				return result;
			}
			if (scalar.type.is_secret && target.IsFloatVector())
			{
				AddError(
					expression.span,
					"cannot splat `secret` value into floating-point vector `" + target.ToString()
						+ "`"
				);
				result.type = Type::Error();
				return result;
			}
			result.type = target.WithSecret(scalar.type.is_secret);
			return result;
		}
		if ((!qualified_import_call
		     && (IsIntegerTypeName(name) || IsFloatTypeName(name)
		         || (IsCTypeAliasName(name) && name != "c_void") || name == "float8"
		         || name == "bool"))
		    || m_model.enums.count(name) != 0 || m_model.type_aliases.count(name) != 0)
		{
			TypeSyntax syntax = TypeSyntax::Named(name, expression.first->span);
			Type       target = ResolveType(syntax);
			if (expression.arguments.size() != 1)
			{
				AddError(expression.span, "explicit conversion requires exactly one argument");
				result.type = Type::Error();
				return result;
			}
			const Type*    source_expected = target.IsConcreteFloat() ? &target : nullptr;
			ExpressionInfo source = CheckExpression(*expression.arguments[0], source_expected);
			if (target.IsError())
			{
				result.type = Type::Error();
				return result;
			}
			if (source.type.kind == Type::Kind::UntypedInteger
			    && (target.IsConcreteInteger() || target.kind == Type::Kind::Enum))
			{
				const Type specialize_target =
					(target.kind == Type::Kind::Enum && target.element
					 && expression.arguments[0]->kind == Expr::Kind::Integer)
						? *target.element
						: target;
				if (!MakeAssignable(
						*expression.arguments[0],
						source,
						specialize_target,
						"explicit integer conversion"
					))
				{
					result.type = Type::Error();
					return result;
				}
			}
			if (source.type.kind == Type::Kind::UntypedInteger)
			{
				RequireConcreteInteger(
					*expression.arguments[0],
					source,
					"an explicit conversion to " + target.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			const bool source_integer = source.type.IsInteger()
			                         || source.type.kind == Type::Kind::Enum
			                         || source.type.WithoutSecret() == Type::Bool();
			const bool target_integer = target.IsConcreteInteger()
			                         || target.kind == Type::Kind::Enum
			                         || target.WithoutSecret() == Type::Bool();
			const bool rounded_float_to_int =
				target.IsConcreteInteger() && source.type.IsConcreteFloat()
				&& expression.arguments[0]->kind == Expr::Kind::Call
				&& expression.arguments[0]->first
				&& expression.arguments[0]->first->kind == Expr::Kind::Name
				&& (expression.arguments[0]->first->text == "trunc"
				    || expression.arguments[0]->first->text == "floor"
				    || expression.arguments[0]->first->text == "ceil"
				    || expression.arguments[0]->first->text == "round");
			const bool target_is_container =
				target.kind == Type::Kind::Slice || target.kind == Type::Kind::Pointer
				|| target.kind == Type::Kind::Array || target.kind == Type::Kind::DynamicArray;
			const bool target_is_readonly_view =
				(target.kind == Type::Kind::Slice || target.kind == Type::Kind::Pointer)
				&& target.is_const;
			const bool alias_refinement_cast =
				m_model.type_aliases.count(name) != 0
				&& source.type.WithoutSecret() == target.WithoutSecret()
				&& (!target_is_container
				    || (!TypeHasRefinementPredicate(target)
				        && TypesMatchRefinementCompat(
							source.type,
							target,
							target_is_readonly_view
						)));
			const bool allowed = alias_refinement_cast || rounded_float_to_int
			                  || (target.IsConcreteFloat() ? source_integer || source.type.IsFloat()
			                                               : target_integer && source_integer);
			if (source.type.is_secret && target.IsConcreteFloat())
			{
				AddError(
					expression.span,
					"cannot convert `secret` value to floating point without `declassify(...)`",
					"floating-point instructions are not constant-time"
				);
			}
			else if (!allowed)
			{
				AddError(
					expression.span,
					"unsupported explicit conversion from " + source.type.ToString() + " to "
						+ target.ToString(),
					"integer, bool, and enum values may convert to floating point; floating-point "
					"values may change floating width; float-to-integer conversion requires an "
					"explicit rounding operation (`trunc`, `floor`, `ceil`, or `round`)"
				);
			}
			result.type = target.IsConcreteFloat()
			                ? target
			                : target.WithSecret(source.type.is_secret || target.is_secret);
			if (!target.IsConcreteFloat() && target.WithoutSecret() == Type::Bool())
			{
				if (source.signed_constant.known)
					result.interval = Interval::Exact(source.signed_constant.value != 0 ? 1 : 0);
				else if (source.interval.known)
				{
					if (source.interval.upper == 0)
						result.interval = Interval::Exact(0);
					else if (source.interval.lower > 0)
						result.interval = Interval::Exact(1);
					else
						result.interval = Interval{true, 0, 1};
				}
			}
			else if (!target.IsConcreteFloat())
			{
				const Type underlying =
					(target.kind == Type::Kind::Enum && target.element) ? *target.element : target;
				auto fold_wrapping_bits = [&](std::uint64_t raw)
				{
					const std::uint32_t w = underlying.bit_width;
					if (w == 0 || w > 64)
						return;
					const std::uint64_t masked = raw & UnsignedMaximum(w);
					if (!underlying.is_signed)
					{
						result.interval = Interval::Exact(masked);
						return;
					}
					const std::uint64_t sign_bit = std::uint64_t{1} << (w - 1);
					if ((masked & sign_bit) == 0)
						result.interval = Interval::Exact(masked);
					else
					{
						const std::uint64_t sign_ext =
							w == 64 ? masked : (masked | (~std::uint64_t{0} << w));
						result.signed_constant =
							SignedConstant::Exact(static_cast<std::int64_t>(sign_ext));
					}
				};
				if (underlying.IsConcreteInteger())
				{
					if (source.interval.known)
					{
						if (FitsPositiveBits(source.interval.upper, PositiveValueBits(underlying)))
							result.interval = source.interval;
						else if (m_wrapping_depth > 0
						         && source.interval.lower == source.interval.upper)
							fold_wrapping_bits(source.interval.lower);
					}
					if (source.signed_constant.known && source.signed_constant.value < 0)
					{
						const std::uint64_t magnitude =
							std::uint64_t{0}
							- static_cast<std::uint64_t>(source.signed_constant.value);
						if (underlying.is_signed && underlying.bit_width <= 64
						    && FitsNegativeMagnitude(magnitude, underlying))
							result.signed_constant = source.signed_constant;
						else if (m_wrapping_depth > 0)
							fold_wrapping_bits(
								static_cast<std::uint64_t>(source.signed_constant.value)
							);
					}
				}
			}
			result.is_type_conversion = true;
			return result;
		}
		if (m_wrapping_depth != 0)
			AddError(
				expression.span,
				"function calls are not allowed inside a `wrapping` block",
				"evaluate the call before entering `wrapping`; explicit type conversions remain "
				"available inside the block"
			);
		if (allow_builtin_intrinsic && IsHostedIOFunction(name))
		{
			if (m_contract_depth != 0 || m_in_lemma)
				AddError(
					expression.span,
					m_in_lemma || (m_current_function && m_current_function->is_spec)
						? "specification and lemma expressions must be pure"
						: "`requires` expressions must be pure",
					"hosted I/O cannot be used in a contract, spec, or lemma because they emit no "
					"runtime evaluation"
				);
			const HostedIOFunction hosted_function = ClassifyHostedIOFunction(name);
			if (expression.arguments.size() != 1)
			{
				AddError(
					expression.span,
					"wrong number of arguments in call to `" + name + "`",
					"expected 1, got " + std::to_string(expression.arguments.size())
				);
				for (const auto& argument: expression.arguments)
					CheckExpression(*argument);
				result.type = Type::Error();
				return result;
			}
			const Type     byte_type  = Type::Integer(8, false, "u8");
			const Type     slice_type = Type::Slice(byte_type, true);
			ExpressionInfo argument   = CheckExpression(*expression.arguments.front(), &slice_type);
			const bool     compatible_sequence = (argument.type.kind == Type::Kind::Array
                                              || argument.type.kind == Type::Kind::DynamicArray
                                              || argument.type.kind == Type::Kind::Slice)
			                              && argument.type.element
			                              && *argument.type.element == byte_type;
			if (!compatible_sequence)
				MakeAssignable(
					*expression.arguments.front(),
					argument,
					slice_type,
					"hosted I/O argument"
				);
			if (m_enforce_reads && m_contract_depth == 0 && m_current_function)
			{
				RecordFrameAccess(expression.arguments.front().get(), expression.span, false);
				std::unordered_set<const void*> roots;
				CollectFrameRoots(
					expression.arguments.front().get(),
					m_model,
					m_view_param_origins,
					roots
				);
				for (const ParameterSymbol& p: m_current_function->parameters)
					if (roots.count(p.symbol) != 0 && m_allowed_reads.count(p.symbol) == 0)
						AddError(
							expression.arguments.front()->span,
							"cannot read parameter `" + p.name + "` not listed in `reads`"
						);
			}
			result.type = HostedIOAppendsNewline(hosted_function)
			                ? Type::Void()
			                : Type::Integer(64, true, "isize");
			return result;
		}

		const auto function =
			(!m_current_import_alias.empty() && name.find('.') == std::string::npos)
				? m_model.functions.end()
				: m_model.functions.find(name);
		if (function == m_model.functions.end())
		{
			AddError(expression.first->span, "unknown function `" + name + "`");
			result.type = Type::Error();
			for (const auto& argument: expression.arguments)
				CheckExpression(*argument);
			return result;
		}
		m_model.resolved_calls[&expression] = function->first;
		const FunctionSymbol& symbol       = function->second;
		const bool            is_stmt_call = m_in_expression_stmt;
		m_in_expression_stmt               = false;
		if (symbol.is_unsafe && m_unsafe_depth == 0)
			AddError(
				expression.span,
				"call to unsafe function `" + name + "` requires an `unsafe { ... }` block",
				"wrap raw foreign or unsafe calls in an explicit `unsafe { ... }` block"
			);
		for (const std::string& req_feat: symbol.target_features)
		{
			if (m_active_target_features.count(req_feat) == 0)
			{
				AddError(
					expression.span,
					"call to `target_feature(\"" + req_feat + "\")` function `" + name
						+ "` requires `" + req_feat + "` to be proved available at runtime",
					"guard the call with `if (cpu_has(\"" + req_feat
						+ "\"))` or annotate the caller with `target_feature(\"" + req_feat
						+ "\")`"
				);
			}
		}
		if (symbol.is_spec && m_contract_depth == 0 && !m_in_lemma)
			AddError(
				expression.span,
				"`spec` function `" + name
					+ "` may only be called in specifications, contracts, assertions, or lemmas"
			);
		if (symbol.is_lemma)
		{
			if (!is_stmt_call || m_contract_depth != 0)
				AddError(
					expression.span,
					"`lemma` `" + name + "` may only be invoked as a standalone proof statement"
				);
			else if (m_defer_depth != 0)
				AddError(
					expression.span,
					"`lemma` `" + name + "` cannot be called inside `defer`"
				);
		}
		if (m_in_lemma && !symbol.is_lemma && !symbol.is_spec
		    && symbol.contract_purity != FunctionSymbol::ContractPurity::Pure)
			AddError(
				expression.span,
				"lemmas may only call `spec` functions, other `lemma`s, or pure functions"
			);
		if (m_contract_depth != 0 && symbol.contract_purity != FunctionSymbol::ContractPurity::Pure)
			AddError(
				expression.span,
				"`requires` expressions must call only pure, defined functions",
				"`" + name
					+ "` is external, recursive, has unproved loop/jump termination, writes "
					  "through a caller-visible parameter, or transitively calls such a function"
			);
		if ((symbol.is_spec || symbol.is_lemma) && m_current_function
		    && symbol.declaration == m_current_function->declaration
		    && !m_current_function->has_decreases)
			AddError(
				expression.span,
				std::string("recursive `") + (symbol.is_spec ? "spec` function `" : "lemma` `")
					+ name + "` must declare a `decreases` measure"
			);
		if (expression.arguments.size() != symbol.parameters.size())
		{
			AddError(
				expression.span,
				"wrong number of arguments in call to `" + name + "`",
				"expected " + std::to_string(symbol.parameters.size()) + ", got "
					+ std::to_string(expression.arguments.size())
			);
		}
		const std::size_t count = std::min(expression.arguments.size(), symbol.parameters.size());
		std::unordered_set<const void*> consumed_call_symbols;
		std::unordered_set<const void*> borrowed_call_symbols;
		for (std::size_t index = 0; index < expression.arguments.size(); ++index)
		{
			const Type* expected   = index < count ? &symbol.parameters[index].type : nullptr;
			const bool  prev_plain = m_in_plain_assign_target;
			if (index < count && symbol.parameters[index].out && !symbol.ReadsParam(index))
				m_in_plain_assign_target = true;
			if (symbol.is_lemma)
				++m_contract_depth;
			ExpressionInfo argument = CheckExpression(*expression.arguments[index], expected);
			if (symbol.is_lemma)
				--m_contract_depth;
			m_in_plain_assign_target = prev_plain;
			if (index >= count)
				continue;
			const ParameterSymbol& parameter = symbol.parameters[index];
			if (parameter.is_consume)
			{
				if (argument.symbol && borrowed_call_symbols.count(argument.symbol) != 0)
					AddError(
						expression.arguments[index]->span,
						"linear variable cannot be both borrowed and consumed in the same call"
					);
				if (argument.symbol)
					consumed_call_symbols.insert(argument.symbol);
				ConsumeLinearExpr(*expression.arguments[index]);
			}
			else if (TypeContainsConsume(parameter.type))
			{
				if (argument.symbol)
				{
					if (consumed_call_symbols.count(argument.symbol) != 0)
						AddError(
							expression.arguments[index]->span,
							"linear variable cannot be both borrowed and consumed in the same call"
						);
					borrowed_call_symbols.insert(argument.symbol);
				}
				else if (!argument.type.IsError())
				{
					AddError(
						expression.arguments[index]->span,
						"cannot pass temporary linear value to borrowed parameter `"
							+ parameter.name + "`",
						"bind the linear value to a local variable first so it can be consumed"
					);
				}
			}
			const bool             arg_array_elem_secret =
				argument.type.is_secret
				|| (argument.type.element && argument.type.element->is_secret);
			const bool             param_slice_elem_secret =
				parameter.type.is_secret
				|| (parameter.type.element && parameter.type.element->is_secret);
			const bool             same_element_array_to_slice =
				!parameter.out && parameter.type.kind == Type::Kind::Slice
				&& (argument.type.kind == Type::Kind::Array
				    || argument.type.kind == Type::Kind::DynamicArray)
				&& parameter.type.element && argument.type.element
				&& parameter.type.element->WithoutSecret()
				       == argument.type.element->WithoutSecret()
				&& ((arg_array_elem_secret == param_slice_elem_secret)
				    || (parameter.type.is_const && param_slice_elem_secret
				        && !arg_array_elem_secret));
			if (parameter.out)
			{
				const Expr* out_cur = expression.arguments[index].get();
				const bool  is_vec_lane =
					out_cur && out_cur->kind == Expr::Kind::Index && out_cur->first
					&& m_model.Get(out_cur->first.get())
					&& (m_model.Get(out_cur->first.get())->type.IsVector()
					    || m_model.Get(out_cur->first.get())->type.IsVectorMask());
				if (!argument.is_lvalue || !argument.is_mutable)
				{
					AddError(
						expression.arguments[index]->span,
						"`out` argument must be a mutable lvalue"
					);
				}
				else if (is_vec_lane)
				{
					AddError(
						expression.arguments[index]->span,
						"cannot pass SIMD vector lane as `out` argument",
						"assign through a scalar temporary and write back to the vector lane"
					);
				}
				else if (!argument.type.IsError() && !parameter.type.IsError())
				{
					if (parameter.type.kind == Type::Kind::Slice
					    && (argument.type.kind == Type::Kind::Array
					        || argument.type.kind == Type::Kind::DynamicArray))
					{
						AddError(
							expression.arguments[index]->span,
							"cannot pass array directly to `out` slice parameter",
							"an `out` slice parameter writes a slice descriptor; bind a mutable "
							"slice variable first"
						);
					}
					else if (argument.type.WithoutSecret() != parameter.type.WithoutSecret())
					{
						AddError(
							expression.arguments[index]->span,
							"`out` argument type must match parameter type exactly",
							"expected `" + parameter.type.ToString() + "`, got `"
								+ argument.type.ToString() + "`"
						);
					}
					else if (argument.type.is_secret != parameter.type.is_secret
					         || (parameter.type.element && argument.type.element
					             && parameter.type.element->is_secret
					                    != argument.type.element->is_secret))
					{
						AddError(
							expression.arguments[index]->span,
							"`out` argument secrecy must match parameter type",
							"expected `" + parameter.type.ToString() + "`, got `"
								+ argument.type.ToString() + "`"
						);
					}
					else if (!TypesMatchRefinementCompat(argument.type, parameter.type, false))
					{
						AddError(
							expression.arguments[index]->span,
							"`out` argument refinement type must match parameter type",
							"expected `" + parameter.type.ToString() + "`, got `"
								+ argument.type.ToString() + "`"
						);
					}
				}
			}
			else if (same_element_array_to_slice)
			{
				const bool array_is_mutable = argument.is_mutable && !argument.type.is_const;
				if (!parameter.type.is_const && !array_is_mutable)
					AddError(
						expression.arguments[index]->span,
						"cannot pass immutable array to mutable slice parameter",
						"expected " + parameter.type.ToString()
							+ "; remove `const` on the array declaration or accept `const` slice "
							  "elements"
					);
				else if (!TypesMatchRefinementCompat(
							 *argument.type.element,
							 *parameter.type.element,
							 parameter.type.is_const
						 ))
					AddError(
						expression.arguments[index]->span,
						"slice element refinement type must match destination",
						"source is `" + argument.type.ToString() + "`, while destination requires `"
							+ parameter.type.ToString() + "`"
					);
			}
			else
			{
				MakeAssignable(
					*expression.arguments[index],
					argument,
					parameter.type,
					"function argument"
				);
			}
			if (m_current_function && m_contract_depth == 0)
			{
				const bool callee_modifies = symbol.ModifiesParam(index);
				const bool callee_reads    = symbol.ReadsParam(index);
				if (m_enforce_modifies && callee_modifies
				    && (parameter.out || TypeContainsMutableViewOrPointer(parameter.type)))
					RecordFrameAccess(
						expression.arguments[index].get(),
						expression.arguments[index]->span,
						true,
						false,
						true
					);
				if (m_enforce_reads && callee_reads
				    && (parameter.out || TypeContainsSliceOrPointer(parameter.type)))
					RecordFrameAccess(
						expression.arguments[index].get(),
						expression.arguments[index]->span,
						false
					);
				std::unordered_set<const void*> roots;
				CollectFrameRoots(
					expression.arguments[index].get(),
					m_model,
					m_view_param_origins,
					roots
				);
				for (const ParameterSymbol& p: m_current_function->parameters)
				{
					if (roots.count(p.symbol) == 0)
						continue;
					if (m_enforce_modifies && callee_modifies
					    && (parameter.out || p.out
					        || TypeContainsMutableViewOrPointer(parameter.type))
					    && m_allowed_modifies.count(p.symbol) == 0)
						AddError(
							expression.arguments[index]->span,
							"cannot pass parameter `" + p.name
								+ "` to modifying call without listing it in `modifies`"
						);
					if (m_enforce_reads && callee_reads
					    && (parameter.out || TypeContainsSliceOrPointer(parameter.type))
					    && m_allowed_reads.count(p.symbol) == 0)
						AddError(
							expression.arguments[index]->span,
							"cannot pass parameter `" + p.name
								+ "` to reading call without listing it in `reads`"
						);
				}
			}
		}
		// Enforce callee global-read frame contracts under `reads`.
		if (m_current_function && m_enforce_reads && m_contract_depth == 0)
		{
			for (const void* gsym: symbol.reads_globals)
			{
				if (m_allowed_reads.count(gsym) != 0)
					continue;
				std::string gname = "<global>";
				for (const auto& [k, g]: m_model.globals)
					if (g.symbol == gsym)
					{
						gname = k;
						break;
					}
				AddError(
					expression.span,
					"cannot call `" + name + "` because it reads global `" + gname
						+ "` not listed in `reads`"
				);
			}
		}
		// Second pass AFTER all arguments are checked so `out` parameters or mutable
		// slices/pointers to view-bearing aggregates preceding view arguments see
		// every argument's checked ExpressionInfo and propagate lifetime + frame roots.
		auto type_has_mut_view_container = [&](const Type& root_type) -> bool
		{
			std::unordered_set<std::string> visited;
			auto walk = [&](const auto& self, const Type& t) -> bool
			{
				if (t.kind == Type::Kind::Slice || t.kind == Type::Kind::Pointer)
				{
					if (!t.is_const && t.element && TypeContainsSliceOrPointer(*t.element))
						return true;
					return t.element ? self(self, *t.element) : false;
				}
				if (t.kind == Type::Kind::Array || t.kind == Type::Kind::DynamicArray)
					return t.element ? self(self, *t.element) : false;
				if (t.kind == Type::Kind::Struct)
				{
					if (!visited.insert("S:" + t.name).second)
						return false;
					const auto it = m_model.structs.find(t.name);
					if (it == m_model.structs.end())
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
					const auto it = m_model.unions.find(t.name);
					if (it == m_model.unions.end())
						return false;
					for (const UnionVariantSymbol& v: it->second.variants)
						if (self(self, v.type))
							return true;
					return false;
				}
				return false;
			};
			return walk(walk, root_type);
		};
		for (std::size_t index = 0; index < count; ++index)
		{
			const ParameterSymbol& parameter = symbol.parameters[index];
			const bool is_mut_view_container = type_has_mut_view_container(parameter.type);
			const bool accepts_view_store =
				(parameter.out && TypeContainsSliceOrPointer(parameter.type))
				|| is_mut_view_container;
			if (!accepts_view_store)
				continue;
			const bool dst_has_slice = TypeContainsSliceThroughPointers(parameter.type);
			const bool through_view  = !parameter.out;
			const void* direct = RegionRoot(expression.arguments[index].get(), m_model);
			if (parameter.out && parameter.type.kind == Type::Kind::Slice && direct)
				PoisonSliceOrigin(direct);
			const bool arg_through_view =
				through_view || !direct
				|| IsTargetThroughSliceOrPointer(expression.arguments[index].get(), m_model);
			std::unordered_set<const void*> dst_roots;
			if (direct)
				dst_roots.insert(direct);
			if (arg_through_view)
			{
				static const std::unordered_map<const void*, std::unordered_set<const void*>>
					kEmpty;
				std::unordered_set<const void*> direct_arg;
				CollectFrameRoots(expression.arguments[index].get(), m_model, kEmpty, direct_arg);
				for (const void* r: direct_arg)
					if (r)
						dst_roots.insert(r);
				std::unordered_set<const void*> expanded;
				CollectFrameRoots(
					expression.arguments[index].get(),
					m_model,
					m_view_param_origins,
					expanded
				);
				for (const void* r: expanded)
					if (r && (r == direct || m_view_container_symbols.count(r) != 0))
						dst_roots.insert(r);
			}
			for (const void* dst_root: dst_roots)
			{
				for (std::size_t other = 0; other < count; ++other)
				{
					if (other == index)
						continue;
					const ExpressionInfo* other_info =
						m_model.Get(expression.arguments[other].get());
					if (other_info
					    && (TypeContainsSliceThroughPointers(other_info->type)
					        || other_info->type.kind == Type::Kind::Array
					        || other_info->type.kind == Type::Kind::DynamicArray))
						if (dst_has_slice)
							RecordViewFlow(
								dst_root,
								*expression.arguments[other],
								expression.arguments[index]->span,
								false,
								arg_through_view
							);
					if (other_info
					    && (TypeContainsSliceOrPointer(other_info->type)
					        || other_info->type.kind == Type::Kind::Array
					        || other_info->type.kind == Type::Kind::DynamicArray))
						RecordOriginFlow(
							dst_root,
							expression.arguments[other].get(),
							expression.arguments[index].get(),
							arg_through_view,
							true
						);
				}
			}
		}
		m_disjoint_calls.push_back(DisjointCallRecord{
			&expression,
			&symbol,
			m_stmt_order,
			m_defer_depth > 0 ? m_defer_scope_depth : 0u,
			m_defer_depth > 0,
		});
		CheckCallDisjointness(expression, symbol);
		result.type   = symbol.return_type;
		result.symbol = symbol.declaration;
		return result;
	}

	void TypeChecker::CheckCallDisjointness(
		const Expr&                                                          call,
		const FunctionSymbol&                                                function,
		const std::unordered_map<const void*, std::unordered_set<const void*>>* override_origins,
		const std::unordered_map<const void*, std::unordered_set<const void*>>*
			override_slice_origins
	)
	{
		const auto& active_origins = override_origins ? *override_origins : m_view_param_origins;
		const auto& active_slice_origins =
			override_slice_origins ? *override_slice_origins : m_slice_origins;
		enum class OriginKind
		{
			Unknown,
			Local,
			Borrowed,
			Global,
			ImmutableLiteral,
		};
		struct Origin
		{
			OriginKind  kind                 = OriginKind::Unknown;
			const void* symbol               = nullptr;
			bool        contract_noalias     = false;
			bool        contract_out         = false;
			bool        unaliased_local_slot = false;
			bool        is_slice             = false;
		};

		auto type_contains_array = [&](const auto& self, const Type& type) -> bool
		{
			if (type.kind == Type::Kind::Array || type.kind == Type::Kind::DynamicArray)
				return true;
			if (type.kind == Type::Kind::Struct)
			{
				const auto found = m_model.structs.find(type.name);
				if (found == m_model.structs.end())
					return false;
				for (const StructFieldSymbol& field: found->second.fields)
					if (self(self, field.type))
						return true;
				return false;
			}
			if (type.kind == Type::Kind::Union)
			{
				const auto found = m_model.unions.find(type.name);
				if (found == m_model.unions.end())
					return false;
				for (const UnionVariantSymbol& variant: found->second.variants)
					if (self(self, variant.type))
						return true;
				return false;
			}
			return false;
		};

		auto is_direct_member_chain = [&](const Expr& argument) -> bool
		{
			const Expr* cur = &argument;
			while (cur)
			{
				if (cur->kind == Expr::Kind::Name)
					return true;
				if (cur->kind == Expr::Kind::Member && cur->first)
					cur = cur->first.get();
				else
					return false;
			}
			return false;
		};

		// Detect whether an argument expression traverses a slice or pointer indirection
		// (e.g., `s[0..5]`, `box.buf`, `b.buf[0]`) rather than directly accessing owned
		// local array/struct storage.
		auto traverses_view_or_pointer = [&](const Expr& argument, bool skip_outer_param) -> bool
		{
			const Expr* cur = &argument;
			while (cur)
			{
				if (cur->kind == Expr::Kind::Unary && cur->text == "*")
					return true;
				if (cur->kind == Expr::Kind::Index && cur->first)
				{
					const ExpressionInfo* bi = m_model.Get(cur->first.get());
					if (bi
					    && (bi->type.kind == Type::Kind::Slice
					        || bi->type.kind == Type::Kind::Pointer))
					{
						if (!(skip_outer_param && cur->first->kind == Expr::Kind::Name))
							return true;
					}
					cur = cur->first.get();
					continue;
				}
				if (cur->kind == Expr::Kind::Member && cur->first)
				{
					const ExpressionInfo* ci = m_model.Get(cur);
					const ExpressionInfo* bi = m_model.Get(cur->first.get());
					if (bi && bi->type.kind == Type::Kind::Pointer)
						return true;
					if (ci
					    && (ci->type.kind == Type::Kind::Slice
					        || ci->type.kind == Type::Kind::Pointer))
						return true;
					cur = cur->first.get();
					continue;
				}
				if (cur->kind == Expr::Kind::Name)
				{
					if (!skip_outer_param)
					{
						const ExpressionInfo* ni = m_model.Get(cur);
						if (ni
						    && (ni->type.kind == Type::Kind::Slice
						        || ni->type.kind == Type::Kind::Pointer))
							return true;
					}
					break;
				}
				break;
			}
			return false;
		};

		auto origin_for = [&](const Expr& argument,
		                      bool        is_out_param,
		                      bool        param_is_const_view,
		                      bool        allow_const_view_slot) -> Origin
		{
			const ExpressionInfo* arg_info = m_model.Get(&argument);
			const bool            arg_is_slice =
				arg_info && arg_info->type.kind == Type::Kind::Slice;
			{
				const Expr* lit = &argument;
				while (lit && lit->kind == Expr::Kind::Index && lit->first)
					lit = lit->first.get();
				if (lit
				    && (lit->kind == Expr::Kind::ByteString || lit->kind == Expr::Kind::String))
					return Origin{
						OriginKind::ImmutableLiteral,
						lit,
						false,
						false,
						false,
						arg_is_slice
					};
			}
			const Expr* base = RegionBase(&argument);
			const void* root = RegionRoot(&argument, m_model);
			if (!base || !root)
				return Origin{OriginKind::Unknown, nullptr, false, false, false, arg_is_slice};
			const auto global = m_model.globals.find(base->text);
			if (global != m_model.globals.end() && global->second.symbol == root)
			{
				if (traverses_view_or_pointer(argument, false))
					return Origin{OriginKind::Unknown, nullptr, false, false, false, arg_is_slice};
				return Origin{OriginKind::Global, root, false, false, false, arg_is_slice};
			}
			auto chain_derefs_pointer = [&](const Expr& expr) -> bool
			{
				const Expr* cur = &expr;
				while (cur && cur->kind == Expr::Kind::Member && cur->first)
				{
					const ExpressionInfo* bi = m_model.Get(cur->first.get());
					if (bi && bi->type.kind == Type::Kind::Pointer)
						return true;
					cur = cur->first.get();
				}
				return false;
			};
			if (m_current_function)
				for (const ParameterSymbol& parameter: m_current_function->parameters)
					if (parameter.symbol == root)
					{
						const bool param_is_view =
							parameter.type.kind == Type::Kind::Slice
							|| parameter.type.kind == Type::Kind::Pointer;
						if (traverses_view_or_pointer(argument, param_is_view))
							return Origin{
								OriginKind::Unknown,
								nullptr,
								false,
								false,
								false,
								arg_is_slice
							};
						// For an `out` slice/pointer parameter read as a value (not passed as
						// an `out` slot), the `out` contract covers only the parameter slot,
						// NOT the pointee buffer it holds on entry — fail closed.
						if (parameter.out && !is_out_param
						    && TypeContainsSliceOrPointer(parameter.type))
							return Origin{
								OriginKind::Unknown,
								nullptr,
								false,
								false,
								false,
								arg_is_slice
							};
						const bool borrowed =
							parameter.out
							|| (parameter.is_const && parameter.type.kind == Type::Kind::Struct)
							|| TypeContainsSliceOrPointer(parameter.type);
						const bool unaliased_slot =
							is_out_param && !borrowed && is_direct_member_chain(argument)
							&& !chain_derefs_pointer(argument)
							&& !type_contains_array(type_contains_array, parameter.type)
							&& !TypeContainsSliceOrPointer(parameter.type);
						return Origin{
							borrowed ? OriginKind::Borrowed : OriginKind::Local,
							root,
							parameter.noalias,
							parameter.out && !TypeContainsSliceOrPointer(parameter.type),
							unaliased_slot,
							arg_is_slice
						};
					}
			const ExpressionInfo* base_info = m_model.Get(base);
			if (is_out_param && is_direct_member_chain(argument) && !chain_derefs_pointer(argument)
			    && base_info && !type_contains_array(type_contains_array, base_info->type)
			    && (!TypeContainsSliceOrPointer(base_info->type)
			        || (param_is_const_view && allow_const_view_slot))
			    && (!traverses_view_or_pointer(argument, false) || param_is_const_view))
				return Origin{OriginKind::Local, root, false, false, true, arg_is_slice};
			if (traverses_view_or_pointer(argument, false))
				return Origin{OriginKind::Unknown, nullptr, false, false, false, arg_is_slice};
			return Origin{OriginKind::Local, root, false, false, false, arg_is_slice};
		};
		auto is_memory_parameter = [&](const ParameterSymbol& parameter)
		{
			return parameter.out || TypeContainsSliceOrPointer(parameter.type);
		};
		auto origin_for_symbol = [&](const void* sym) -> Origin
		{
			if (!sym)
				return Origin{OriginKind::Unknown, nullptr, false, false, false, true};
			if (sym == &kLiteralSliceOrigin)
				return Origin{OriginKind::ImmutableLiteral, sym, false, false, false, true};
			if (sym == &kUnknownSliceOrigin)
				return Origin{OriginKind::Unknown, nullptr, false, false, false, true};
			for (const auto& [gname, global]: m_model.globals)
				if (global.symbol == sym)
					return Origin{OriginKind::Global, sym, false, false, false, true};
			if (m_current_function)
				for (const ParameterSymbol& parameter: m_current_function->parameters)
					if (parameter.symbol == sym)
					{
						// `out` slice/pointer parameters carry an unknown caller buffer on
						// entry; `contract_out` describes only the slot, never pointee contents.
						if (parameter.out && TypeContainsSliceOrPointer(parameter.type))
							return Origin{OriginKind::Unknown, nullptr, false, false, false, true};
						const bool borrowed =
							parameter.out
							|| (parameter.is_const && parameter.type.kind == Type::Kind::Struct)
							|| TypeContainsSliceOrPointer(parameter.type);
						return Origin{
							borrowed ? OriginKind::Borrowed : OriginKind::Local,
							sym,
							parameter.noalias,
							parameter.out && !TypeContainsSliceOrPointer(parameter.type),
							false,
							true
						};
					}
			return Origin{OriginKind::Local, sym, false, false, false, true};
		};
		auto collect_arg_origins = [&](const auto&          self,
		                               const Expr&          arg,
		                               bool                 is_out_param,
		                               bool                 param_is_const_view,
		                               bool                 allow_const_view_slot,
		                               std::vector<Origin>& out) -> void
		{
			const ExpressionInfo* info = m_model.Get(&arg);
			const bool is_view_aggregate =
				info
				&& (info->type.kind == Type::Kind::Struct || info->type.kind == Type::Kind::Union)
				&& TypeContainsSliceOrPointer(info->type);
			const bool is_view_sequence =
				info
				&& (info->type.kind == Type::Kind::Array
				    || info->type.kind == Type::Kind::DynamicArray
				    || info->type.kind == Type::Kind::Slice)
				&& info->type.element && TypeContainsSliceOrPointer(*info->type.element);
			if (is_view_aggregate || is_view_sequence)
			{
				if (is_out_param)
					out.push_back(origin_for(arg, true, false, false));
				if (arg.kind == Expr::Kind::CompoundLiteral)
				{
					for (const Expr::InitializerItem& item: arg.initializers)
					{
						if (!item.value)
							continue;
						const ExpressionInfo* vi = m_model.Get(item.value.get());
						if (vi
						    && (TypeContainsSliceOrPointer(vi->type)
						        || vi->type.kind == Type::Kind::Array
						        || vi->type.kind == Type::Kind::DynamicArray))
							self(self, *item.value, false, false, false, out);
					}
					return;
				}
				if (arg.kind == Expr::Kind::Conditional && arg.second && arg.third)
				{
					self(self, *arg.second, false, false, false, out);
					self(self, *arg.third, false, false, false, out);
					return;
				}
				if (arg.kind == Expr::Kind::Call)
				{
					const bool is_union_ctor = m_model.resolved_calls.count(&arg) == 0;
					if (is_union_ctor)
					{
						for (const auto& a: arg.arguments)
						{
							if (!a)
								continue;
							const ExpressionInfo* ai = m_model.Get(a.get());
							if (ai
							    && (TypeContainsSliceOrPointer(ai->type)
							        || ai->type.kind == Type::Kind::Array
							        || ai->type.kind == Type::Kind::DynamicArray))
								self(self, *a, false, false, false, out);
						}
						return;
					}
					out.push_back(Origin{OriginKind::Unknown, nullptr, false, false, false, true});
					return;
				}
				// Local variable / parameter / member holding a view-bearing aggregate or
				// slice-of-slices: expand tracked slice/array origins; fall back to Unknown.
				std::unordered_set<const void*> roots;
				CollectFrameRoots(&arg, m_model, active_origins, roots);
				const void* self_root = RegionRoot(&arg, m_model);
				bool        added     = false;
				for (const void* sym: roots)
				{
					if (sym == self_root && active_origins.count(sym) != 0)
						continue;
					out.push_back(origin_for_symbol(sym));
					added = true;
				}
				if (!added)
					out.push_back(Origin{OriginKind::Unknown, nullptr, false, false, false, true});
				return;
			}
			if (!is_out_param && arg.kind == Expr::Kind::Conditional && arg.second && arg.third)
			{
				self(
					self,
					*arg.second,
					false,
					param_is_const_view,
					allow_const_view_slot,
					out
				);
				self(
					self,
					*arg.third,
					false,
					param_is_const_view,
					allow_const_view_slot,
					out
				);
				return;
			}
			if (!is_out_param && info && info->type.kind == Type::Kind::Slice)
			{
				// Check if `arg` is a local slice variable (or sub-slice chain thereof, e.g.
				// `sub` or `sub[a..b]`). Expand its tracked exact origins fail-closed so
				// binding `const u8[] sub = src[a..b];` preserves `src`'s provenance while
				// any unknown/reassigned/address-taken/loop-aliased slice stays `Unknown`.
				const Expr* base_expr     = &arg;
				bool        pure_subslice = true;
				while (base_expr && base_expr->kind == Expr::Kind::Index)
				{
					const ExpressionInfo* fi =
						base_expr->first ? m_model.Get(base_expr->first.get()) : nullptr;
					const bool step_is_subslice =
						base_expr->second && base_expr->second->kind == Expr::Kind::Range && fi
						&& fi->type.kind == Type::Kind::Slice;
					if (!step_is_subslice)
					{
						pure_subslice = false;
						break;
					}
					base_expr = base_expr->first.get();
				}
				if (pure_subslice && base_expr && base_expr->kind == Expr::Kind::Name)
				{
					const ExpressionInfo* binfo = m_model.Get(base_expr);
					const void*           bsym  = binfo ? binfo->symbol : nullptr;
					bool                  is_param_or_global = false;
					if (bsym && m_current_function)
						for (const ParameterSymbol& p: m_current_function->parameters)
							if (p.symbol == bsym)
								is_param_or_global = true;
					if (bsym && !is_param_or_global)
						if (const auto git = m_model.globals.find(base_expr->text);
						    git != m_model.globals.end() && git->second.symbol == bsym)
							is_param_or_global = true;
					if (bsym && !is_param_or_global && binfo->type.kind == Type::Kind::Slice)
					{
						std::unordered_set<const void*> leaves;
						std::unordered_set<const void*> visited;
						bool                            unknown = false;
						auto expand = [&](auto&& rec, const void* sym) -> void
						{
							if (!sym || sym == &kUnknownSliceOrigin
							    || m_address_taken_symbols.count(sym) != 0)
							{
								unknown = true;
								return;
							}
							if (!visited.insert(sym).second)
								return;
							if (m_current_function)
							{
								for (const ParameterSymbol& p: m_current_function->parameters)
								{
									if (p.symbol != sym)
										continue;
									// An `out` slice/pointer parameter holds an unknown caller
									// value on entry; a later reassignment (`o = b"lit"`) cannot
									// erase an earlier read (`s = o`).
									if (p.out && TypeContainsSliceOrPointer(p.type))
									{
										unknown = true;
										return;
									}
									// Non-`out` parameter always retains its entry root `sym`,
									// plus any slice origins assigned to it in the body.
									leaves.insert(sym);
									if (const auto pit = active_slice_origins.find(sym);
									    pit != active_slice_origins.end())
									{
										if (pit->second.empty())
										{
											unknown = true;
											return;
										}
										for (const void* parent: pit->second)
											rec(rec, parent);
									}
									return;
								}
							}
							const auto it = active_slice_origins.find(sym);
							if (it != active_slice_origins.end())
							{
								if (it->second.empty())
								{
									unknown = true;
									return;
								}
								for (const void* parent: it->second)
									rec(rec, parent);
								return;
							}
							if (sym == bsym)
							{
								// Unrecorded local slice variable: fail closed.
								unknown = true;
								return;
							}
							leaves.insert(sym);
						};
						expand(expand, bsym);
						if (unknown || leaves.empty())
							out.push_back(
								Origin{OriginKind::Unknown, nullptr, false, false, false, true}
							);
						else
							for (const void* leaf: leaves)
								out.push_back(origin_for_symbol(leaf));
						return;
					}
				}
			}
			out.push_back(
				origin_for(arg, is_out_param, param_is_const_view, allow_const_view_slot)
			);
		};
		auto disjoint = [](const Origin& left, const Origin& right, bool out_required)
		{
			if (left.kind == OriginKind::ImmutableLiteral
			    || right.kind == OriginKind::ImmutableLiteral)
				return true;
			if (left.symbol && right.symbol && left.symbol == right.symbol)
				return false;
			if (left.unaliased_local_slot && right.is_slice)
				return true;
			if (right.unaliased_local_slot && left.is_slice)
				return true;
			if (!left.symbol || !right.symbol || left.kind == OriginKind::Unknown
			    || right.kind == OriginKind::Unknown)
				return false;
			if (left.kind == OriginKind::Local || right.kind == OriginKind::Local)
				return true;
			if (left.kind == OriginKind::Global && right.kind == OriginKind::Global)
				return true;
			return left.contract_noalias || right.contract_noalias
			    || (out_required && (left.contract_out || right.contract_out));
		};

		const std::size_t count = std::min(call.arguments.size(), function.parameters.size());
		for (std::size_t left = 0; left < count; ++left)
		{
			if (!is_memory_parameter(function.parameters[left]))
				continue;
			for (std::size_t right = left + 1; right < count; ++right)
			{
				if (!is_memory_parameter(function.parameters[right]))
					continue;
				const bool noalias_required =
					function.parameters[left].noalias || function.parameters[right].noalias;
				const bool out_required =
					function.parameters[left].out || function.parameters[right].out;
				if (!noalias_required && !out_required)
					continue;
				const auto is_const_view_param = [](const ParameterSymbol& p)
				{
					return (p.type.kind == Type::Kind::Slice
					        || p.type.kind == Type::Kind::Pointer)
					    && p.type.is_const;
				};
				std::vector<Origin> left_origins;
				std::vector<Origin> right_origins;
				collect_arg_origins(
					collect_arg_origins,
					*call.arguments[left],
					function.parameters[left].out,
					is_const_view_param(function.parameters[left]),
					!noalias_required,
					left_origins
				);
				collect_arg_origins(
					collect_arg_origins,
					*call.arguments[right],
					function.parameters[right].out,
					is_const_view_param(function.parameters[right]),
					!noalias_required,
					right_origins
				);
				bool all_disjoint = true;
				for (const Origin& lo: left_origins)
					for (const Origin& ro: right_origins)
						if (!disjoint(lo, ro, out_required))
							all_disjoint = false;
				if (all_disjoint)
					continue;
				m_reported_disjoint_calls.insert(&call);
				AddError(
					call.span,
					"cannot prove `" + std::string(noalias_required ? "noalias" : "out")
						+ "` arguments " + std::to_string(left + 1) + " and "
						+ std::to_string(right + 1) + " to `" + function.name + "` are disjoint",
					"pass distinct local storage or propagate enclosing `noalias`/`out` "
					"parameters; unproved writable aliases cannot reach LLVM"
				);
			}
		}
	}

	ExpressionInfo TypeChecker::CheckBinary(const Expr& expression, const Type* expected)
	{
		ExpressionInfo result;
		const Type*    floating_expected =
            expected && expected->IsConcreteFloat() ? expected : nullptr;
		const bool equality_op = expression.text == "==" || expression.text == "!=";
		ExpressionInfo left;
		ExpressionInfo right;
		if (equality_op && expression.first && expression.first->kind == Expr::Kind::EnumShorthand
		    && expression.second && expression.second->kind != Expr::Kind::EnumShorthand)
		{
			right = CheckExpression(*expression.second, floating_expected);
			const Type* left_expected =
				right.type.kind == Type::Kind::Enum ? &right.type : floating_expected;
			left = CheckExpression(*expression.first, left_expected);
		}
		else
		{
			left = CheckExpression(*expression.first, floating_expected);
			const Type* right_expected =
				equality_op && left.type.kind == Type::Kind::Enum ? &left.type : floating_expected;
			if (expression.text == "&&" || expression.text == "||")
			{
				const auto               saved_features = m_active_target_features;
				const auto               before_linear  = m_linear_states;
				std::vector<std::string> extra;
				ExtractGuaranteedCpuFeatures(
					m_model,
					expression.first.get(),
					expression.text == "&&",
					extra
				);
				if (!extra.empty())
				{
					for (const std::string& f: extra)
						m_active_target_features.insert(f);
					ExpandTargetFeatureSet(m_active_target_features);
				}
				right                    = CheckExpression(*expression.second, right_expected);
				m_active_target_features = saved_features;
				const bool rhs_always_runs =
					left.comptime_bool.has_value()
					&& (*left.comptime_bool == (expression.text == "&&"));
				if (!rhs_always_runs)
				{
					for (const auto& [sym, before]: before_linear)
					{
						const auto cur = m_linear_states.find(sym);
						if (cur != m_linear_states.end() && cur->second.state != before.state)
						{
							AddError(
								expression.second->span,
								"linear variable `" + before.name
									+ "` cannot be conditionally consumed on the right-hand side "
									  "of `"
									+ expression.text + "`",
								"use an `if` statement so every path consumes `" + before.name
									+ "` consistently"
							);
							cur->second.state = LinearState::Consumed;
						}
					}
				}
			}
			else
			{
				right = CheckExpression(*expression.second, right_expected);
			}
		}
		bool           operands_valid = true;
		if (left.type.kind == Type::Kind::UntypedInteger
		    && right.type.kind == Type::Kind::UntypedInteger && expected
		    && expected->IsConcreteInteger())
		{
			operands_valid = MakeAssignable(*expression.first, left, *expected, "binary expression")
			              && operands_valid;
			operands_valid =
				MakeAssignable(*expression.second, right, *expected, "binary expression")
				&& operands_valid;
		}
		if (left.type.kind == Type::Kind::UntypedInteger && right.type.IsConcreteInteger())
			operands_valid = MakeAssignable(*expression.first, left, right.type, "binary operand")
			              && operands_valid;
		if (right.type.kind == Type::Kind::UntypedInteger && left.type.IsConcreteInteger())
			operands_valid = MakeAssignable(
				                 *expression.second,
				                 right,
				                 IsShift(expression.text) ? left.type.WithoutSecret() : left.type,
				                 "binary operand"
			                 )
			              && operands_valid;
		if (left.type.kind == Type::Kind::UntypedFloat && right.type.IsConcreteFloat())
			operands_valid = MakeAssignable(*expression.first, left, right.type, "binary operand")
			              && operands_valid;
		if (right.type.kind == Type::Kind::UntypedFloat && left.type.IsConcreteFloat())
			operands_valid = MakeAssignable(*expression.second, right, left.type, "binary operand")
			              && operands_valid;
		if (left.type.kind == Type::Kind::UntypedFloat
		    && right.type.kind == Type::Kind::UntypedFloat)
		{
			if (floating_expected)
			{
				operands_valid =
					MakeAssignable(*expression.first, left, *floating_expected, "binary operand")
					&& operands_valid;
				operands_valid =
					MakeAssignable(*expression.second, right, *floating_expected, "binary operand")
					&& operands_valid;
			}
			else if (IsComparison(expression.text))
			{
				const Type default_type = Type::Float(64);
				operands_valid =
					MakeAssignable(*expression.first, left, default_type, "binary operand")
					&& operands_valid;
				operands_valid =
					MakeAssignable(*expression.second, right, default_type, "binary operand")
					&& operands_valid;
			}
		}
		if (left.type.kind == Type::Kind::Null && right.type.kind == Type::Kind::Pointer)
			operands_valid = MakeAssignable(*expression.first, left, right.type, "binary operand")
			              && operands_valid;
		if (right.type.kind == Type::Kind::Null && left.type.kind == Type::Kind::Pointer)
			operands_valid = MakeAssignable(*expression.second, right, left.type, "binary operand")
			              && operands_valid;
		if (!operands_valid || left.type.IsError() || right.type.IsError())
		{
			result.type = Type::Error();
			return result;
		}

		if (expression.text == "&&" || expression.text == "||")
		{
			const bool ghost_ctx = m_contract_depth != 0 || m_assert_depth != 0 || m_in_lemma
			                    || (m_current_function && m_current_function->is_spec);
			if (!ghost_ctx && (left.type.is_secret || right.type.is_secret))
			{
				AddError(
					expression.span,
					"cannot use short-circuit logical operator `" + expression.text
						+ "` on `secret` bool",
					"short-circuiting branches on the left operand; use bitwise `&` / `|` on "
					"`secret bool` or `ct_select(...)` instead"
				);
				result.type = Type::Error();
				return result;
			}
			if (left.type.WithoutSecret() != Type::Bool()
			    || right.type.WithoutSecret() != Type::Bool())
			{
				AddError(expression.span, "logical operators require two bool operands");
				result.type = Type::Error();
				return result;
			}
			result.type = Type::Bool().WithSecret(left.type.is_secret || right.type.is_secret);
			if (expression.text == "&&")
			{
				// Only fold `a && b` when the left operand itself is compile-time known:
				// a runtime left operand may carry side effects or proof obligations
				// (e.g. `setit(i) && false` or `a[0] == 0 && false`) that must not be skipped.
				if (left.comptime_bool && !*left.comptime_bool)
					result.comptime_bool = false;
				else if (left.comptime_bool && *left.comptime_bool && right.comptime_bool)
					result.comptime_bool = *right.comptime_bool;
			}
			else
			{
				// Symmetrically, never fold `a || true` unless `a` is compile-time known.
				if (left.comptime_bool && *left.comptime_bool)
					result.comptime_bool = true;
				else if (left.comptime_bool && !*left.comptime_bool && right.comptime_bool)
					result.comptime_bool = *right.comptime_bool;
			}
			if (result.comptime_bool)
				result.interval = Interval::Exact(*result.comptime_bool ? 1 : 0);
			else if (left.interval.known && left.interval.lower == left.interval.upper
			         && right.interval.known && right.interval.lower == right.interval.upper)
				result.interval = Interval::Exact(
					expression.text == "&&" ? left.interval.lower != 0 && right.interval.lower != 0
											: left.interval.lower != 0 || right.interval.lower != 0
				);
			return result;
		}
		if (IsComparison(expression.text))
		{
			if (left.type.kind == Type::Kind::Null && right.type.kind == Type::Kind::Null)
			{
				AddError(
					expression.span,
					"cannot compare two untyped `null` literals without a pointer type"
				);
				result.type = Type::Error();
				return result;
			}
			if (left.type.kind == Type::Kind::Pointer || right.type.kind == Type::Kind::Pointer)
			{
				if (!equality_op)
				{
					AddError(
						expression.span,
						"ordered comparisons are not supported for raw pointers",
						"only `==` and `!=` are allowed on pointers"
					);
					result.type = Type::Error();
					return result;
				}
				const bool same_pointee = left.type.kind == Type::Kind::Pointer
				                       && right.type.kind == Type::Kind::Pointer
				                       && left.type.element && right.type.element
				                       && *left.type.element == *right.type.element;
				if (!same_pointee)
				{
					AddError(
						expression.span,
						"pointer comparison operands must have compatible pointer types",
						"left is " + left.type.ToString() + ", right is " + right.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				result.type = Type::Bool();
				return result;
			}
			if (left.type.IsVector() || right.type.IsVector() || left.type.IsVectorMask()
			    || right.type.IsVectorMask())
			{
				const bool combined_secret = left.type.is_secret || right.type.is_secret;
				if (left.type.WithoutSecret() != right.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"vector comparison operands must have the same vector type",
						"left is " + left.type.ToString() + ", right is " + right.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				if (left.type.IsVectorMask() && !equality_op)
				{
					AddError(
						expression.span,
						"ordered comparisons are not supported for vector masks",
						"only `==` and `!=` are allowed on masks"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = Type::VectorMask(left.type.array_length).WithSecret(combined_secret);
				return result;
			}
			if (left.type.kind == Type::Kind::UntypedInteger
			    && right.type.kind == Type::Kind::UntypedInteger)
			{
				AddError(
					expression.span,
					"cannot infer a concrete type for ideal integer comparison operands",
					"add a suffix to either operand or compare with a concrete integer value"
				);
				result.type = Type::Error();
				return result;
			}
			if (left.type.WithoutSecret() != right.type.WithoutSecret() && !left.type.IsError()
			    && !right.type.IsError())
			{
				AddError(
					expression.span,
					"comparison operands must have the same exact type",
					"left is " + left.type.ToString() + ", right is " + right.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			result.type = Type::Bool().WithSecret(left.type.is_secret || right.type.is_secret);
			if (!left.type.IsFloat())
				if (const auto lhs = ExactWideConstant(left), rhs = ExactWideConstant(right);
				    lhs && rhs)
				{
					bool value = false;
					if (expression.text == "==")
						value = *lhs == *rhs;
					else if (expression.text == "!=")
						value = *lhs != *rhs;
					else if (expression.text == "<")
						value = *lhs < *rhs;
					else if (expression.text == "<=")
						value = *lhs <= *rhs;
					else if (expression.text == ">")
						value = *lhs > *rhs;
					else if (expression.text == ">=")
						value = *lhs >= *rhs;
					result.interval = Interval::Exact(value);
				}
			return result;
		}
		if (IsShift(expression.text))
		{
			if (right.type.is_secret)
			{
				AddError(
					expression.second->span,
					"shift count cannot be `secret`",
					"shift by a public count or use constant-time `ct_select` over fixed shifts"
				);
				result.type = Type::Error();
				return result;
			}
			if (left.type.kind == Type::Kind::UntypedInteger
			    && right.type.kind == Type::Kind::UntypedInteger)
			{
				result.type = Type::UntypedInteger();
				if (left.interval.known && left.interval.lower == left.interval.upper
				    && right.interval.known && right.interval.lower == right.interval.upper
				    && right.interval.lower < 64)
				{
					const std::uint64_t value  = left.interval.lower;
					const std::uint64_t amount = right.interval.lower;
					if (expression.text == ">>")
						result.interval = Interval::Exact(value >> amount);
					else if (value <= (std::numeric_limits<std::uint64_t>::max() >> amount))
						result.interval = Interval::Exact(value << amount);
				}
				return result;
			}
			if (left.type.IsIntegerVector() && left.type.element)
			{
				if (right.type.kind == Type::Kind::UntypedInteger)
					MakeAssignable(
						*expression.second,
						right,
						*left.type.element,
						"vector shift count"
					);
				const bool scalar_shift_ok =
					right.type.IsConcreteInteger() && !right.type.is_signed;
				const bool vec_shift_ok =
					right.type.IsIntegerVector() && right.type.element
					&& !right.type.element->is_signed
					&& right.type.array_length == left.type.array_length
					&& right.type.element->bit_width == left.type.element->bit_width;
				if (!right.type.IsError() && !scalar_shift_ok && !vec_shift_ok)
				{
					AddError(
						expression.second->span,
						"vector shift count must be an unsigned integer or matching unsigned "
						"vector"
					);
					result.type = Type::Error();
					return result;
				}
				result.type =
					left.type.WithSecret(left.type.is_secret || right.type.is_secret);
				return result;
			}
			bool valid = true;
			if (!left.type.IsConcreteInteger())
			{
				AddError(
					expression.first->span,
					"shift left operand must have a concrete integer type"
				);
				valid = false;
			}
			if (!right.type.IsInteger() || (right.type.IsConcreteInteger() && right.type.is_signed))
			{
				AddError(expression.second->span, "shift count must be an unsigned integer");
				valid = false;
			}
			result.type = valid ? left.type.WithoutRefinement() : Type::Error();
			if (valid && left.interval.known && left.interval.lower == left.interval.upper
			    && right.interval.known && right.interval.lower == right.interval.upper
			    && right.interval.lower < left.type.bit_width)
			{
				const std::uint64_t value  = left.interval.lower;
				const std::uint64_t amount = right.interval.lower;
				if (expression.text == ">>")
					result.interval =
						Interval::Exact(amount >= 64 ? std::uint64_t{0} : (value >> amount));
				else if (value == 0)
					result.interval = Interval::Exact(0);
				else if (amount < 64)
				{
					const std::uint64_t max_val = IntegerMaximum(left.type);
					if (value <= max_val && value <= (max_val >> amount))
						result.interval = Interval::Exact(value << amount);
				}
			}
			return result;
		}
		if (IsArithmetic(expression.text))
		{
			if (left.type.kind == Type::Kind::UntypedInteger
			    && right.type.kind == Type::Kind::UntypedInteger)
			{
				result.type = Type::UntypedInteger();
				if (left.interval.known && left.interval.lower == left.interval.upper
				    && right.interval.known && right.interval.lower == right.interval.upper)
				{
					const std::uint64_t          lhs = left.interval.lower;
					const std::uint64_t          rhs = right.interval.lower;
					std::optional<std::uint64_t> value;
					if (expression.text == "+"
					    && lhs <= std::numeric_limits<std::uint64_t>::max() - rhs)
						value = lhs + rhs;
					else if (expression.text == "-" && lhs >= rhs)
						value = lhs - rhs;
					else if (expression.text == "*"
					         && (rhs == 0
					             || lhs <= std::numeric_limits<std::uint64_t>::max() / rhs))
						value = lhs * rhs;
					else if (expression.text == "/" && rhs != 0)
						value = lhs / rhs;
					else if (expression.text == "%" && rhs != 0)
						value = lhs % rhs;
					else if (expression.text == "&")
						value = lhs & rhs;
					else if (expression.text == "|")
						value = lhs | rhs;
					else if (expression.text == "^")
						value = lhs ^ rhs;
					if (value)
						result.interval = Interval::Exact(*value);
				}
				return result;
			}
			if (left.type.kind == Type::Kind::UntypedFloat
			    && right.type.kind == Type::Kind::UntypedFloat)
			{
				if (expression.text != "+" && expression.text != "-" && expression.text != "*"
				    && expression.text != "/")
				{
					AddError(
						expression.span,
						"operator `" + expression.text
							+ "` is not supported for floating-point operands"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = Type::UntypedFloat();
				return result;
			}
			if (left.type.IsVectorMask() || right.type.IsVectorMask())
			{
				const bool combined_secret = left.type.is_secret || right.type.is_secret;
				if (!left.type.IsVectorMask()
				    || left.type.WithoutSecret() != right.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"mask operator requires operands of the same mask type",
						"left is " + left.type.ToString() + ", right is " + right.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				if (expression.text != "&" && expression.text != "|" && expression.text != "^")
				{
					AddError(
						expression.span,
						"operator `" + expression.text + "` is not defined for vector masks",
						"vector masks support `&`, `|`, and `^`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = left.type.WithSecret(combined_secret);
				return result;
			}
			if (left.type.IsVector() || right.type.IsVector())
			{
				const bool combined_secret = left.type.is_secret || right.type.is_secret;
				if (!left.type.IsVector()
				    || left.type.WithoutSecret() != right.type.WithoutSecret())
				{
					AddError(
						expression.span,
						"vector operator requires operands of the same exact vector type",
						"left is " + left.type.ToString() + ", right is " + right.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				if (left.type.IsFloatVector())
				{
					if (expression.text != "+" && expression.text != "-" && expression.text != "*"
					    && expression.text != "/")
					{
						AddError(
							expression.span,
							"operator `" + expression.text
								+ "` is not defined for floating-point vectors",
							"floating-point vectors support `+`, `-`, `*`, and `/`"
						);
						result.type = Type::Error();
						return result;
					}
				}
				else if (expression.text == "/" || expression.text == "%")
				{
					AddError(
						expression.span,
						"integer vectors do not support hardware `/` or `%`",
						"use shifts, reciprocals (`umulh_u64`), or scalar division"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = left.type.WithSecret(combined_secret);
				return result;
			}
			if (left.type.IsFloat() || right.type.IsFloat())
			{
				if (!left.type.IsConcreteFloat() || left.type != right.type)
				{
					AddError(
						expression.span,
						"floating-point operator requires operands of the same exact type",
						"left is " + left.type.ToString() + ", right is " + right.type.ToString()
					);
					result.type = Type::Error();
					return result;
				}
				if (expression.text != "+" && expression.text != "-" && expression.text != "*"
				    && expression.text != "/")
				{
					AddError(
						expression.span,
						"operator `" + expression.text
							+ "` is not defined for floating-point values",
						"floating-point arithmetic supports `+`, `-`, `*`, and `/`"
					);
					result.type = Type::Error();
					return result;
				}
				result.type = left.type.WithoutRefinement();
				return result;
			}
			if (left.type.WithoutSecret() == Type::Bool()
			    && right.type.WithoutSecret() == Type::Bool()
			    && (expression.text == "&" || expression.text == "|" || expression.text == "^"))
			{
				result.type = Type::Bool().WithSecret(left.type.is_secret || right.type.is_secret);
				if (left.interval.known && left.interval.lower == left.interval.upper
				    && right.interval.known && right.interval.lower == right.interval.upper)
				{
					const bool a = left.interval.lower != 0;
					const bool b = right.interval.lower != 0;
					const bool v = expression.text == "&" ? (a && b)
					             : expression.text == "|" ? (a || b)
					                                      : (a != b);
					result.interval = Interval::Exact(v ? 1 : 0);
				}
				return result;
			}
			if (!left.type.IsConcreteInteger()
			    || left.type.WithoutSecret() != right.type.WithoutSecret())
			{
				AddError(
					expression.span,
					"integer operator requires operands of the same exact type",
					"left is " + left.type.ToString() + ", right is " + right.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			const bool combined_secret = left.type.is_secret || right.type.is_secret;
			if (combined_secret && (expression.text == "/" || expression.text == "%"))
			{
				AddError(
					expression.span,
					"division and remainder are forbidden on `secret` values (hardware divider "
					"is variable-time)",
					"use shifts for powers of two or constant-time Barrett/Montgomery reduction "
					"via `mul_wide_u64` / `umulh_u64`"
				);
				result.type = Type::Error();
				return result;
			}
			result.type = left.type.WithoutRefinement().WithSecret(combined_secret);
			if (result.type.is_signed && result.type.bit_width >= 1 && result.type.bit_width <= 64)
			{
				if (const auto lhs = ExactWideConstant(left), rhs = ExactWideConstant(right);
				    lhs && rhs)
				{
					const Int128 minimum = -static_cast<Int128>(
						std::uint64_t{1} << (result.type.bit_width - 1)
					);
					const Int128          maximum = static_cast<Int128>(IntegerMaximum(result.type));
					std::optional<Int128> value;
					if (expression.text == "+")
						value = *lhs + *rhs;
					else if (expression.text == "-")
						value = *lhs - *rhs;
					else if (expression.text == "*")
						value = *lhs * *rhs;
					else if (expression.text == "/" && *rhs != 0)
						value = *lhs / *rhs;
					else if (expression.text == "%" && *rhs != 0)
						value = *lhs % *rhs;
					if (value && *value >= minimum && *value <= maximum)
					{
						if (*value >= 0)
							result.interval = Interval::Exact(static_cast<std::uint64_t>(*value));
						else
							result.signed_constant =
								SignedConstant::Exact(static_cast<std::int64_t>(*value));
					}
				}
			}
			else if (left.interval.known && left.interval.lower == left.interval.upper
			         && right.interval.known && right.interval.lower == right.interval.upper)
			{
				const std::uint64_t          lhs     = left.interval.lower;
				const std::uint64_t          rhs     = right.interval.lower;
				const std::uint64_t          maximum = IntegerMaximum(result.type);
				std::optional<std::uint64_t> value;
				if (expression.text == "+" && lhs <= maximum && rhs <= maximum - lhs)
					value = lhs + rhs;
				else if (expression.text == "-" && lhs >= rhs)
					value = lhs - rhs;
				else if (expression.text == "*" && (rhs == 0 || lhs <= maximum / rhs))
					value = lhs * rhs;
				else if (expression.text == "/" && rhs != 0)
					value = lhs / rhs;
				else if (expression.text == "%" && rhs != 0)
					value = lhs % rhs;
				else if (expression.text == "&")
					value = lhs & rhs;
				else if (expression.text == "|")
					value = lhs | rhs;
				else if (expression.text == "^")
					value = lhs ^ rhs;
				if (value && *value <= maximum)
					result.interval = Interval::Exact(*value);
			}
			return result;
		}
		AddError(expression.span, "unsupported binary operator `" + expression.text + "`");
		result.type = Type::Error();
		return result;
	}

	ExpressionInfo TypeChecker::CheckMember(const Expr& expression, const Type*)
	{
		ExpressionInfo result;
		if (!m_current_import_alias.empty() && expression.first)
		{
			auto flatten = [](const auto& self, const Expr* e, std::string& out) -> bool
			{
				if (!e)
					return false;
				if (e->kind == Expr::Kind::Name)
				{
					out = e->text;
					return true;
				}
				if (e->kind == Expr::Kind::Member && e->first && self(self, e->first.get(), out))
				{
					out += '.';
					out += e->text;
					return true;
				}
				return false;
			};
			std::string base_chain;
			if (flatten(flatten, expression.first.get(), base_chain))
			{
				if (const auto map_it = m_module_canonical_to_alias.find(base_chain);
				    map_it != m_module_canonical_to_alias.end())
				{
					const std::string full   = map_it->second + "." + expression.text;
					const auto        global = m_model.globals.find(full);
					if (global != m_model.globals.end())
					{
						m_model.resolved_globals[&expression] = full;
						result.type                           = global->second.type;
						result.symbol                         = global->second.symbol;
						result.is_lvalue                      = true;
						result.is_mutable                     = false;
						if (global->second.declaration && global->second.declaration->value)
						{
							if (const ExpressionInfo* initializer =
							        m_model.Get(global->second.declaration->value.get()))
							{
								result.interval        = initializer->interval;
								result.signed_constant = initializer->signed_constant;
								result.comptime_bool   = initializer->comptime_bool;
							}
						}
						return result;
					}
				}
				const std::size_t last_dot = base_chain.rfind('.');
				if (last_dot != std::string::npos)
				{
					const std::string mod_part = base_chain.substr(0, last_dot);
					const std::string ty_part  = base_chain.substr(last_dot + 1);
					if (const auto map_it = m_module_canonical_to_alias.find(mod_part);
					    map_it != m_module_canonical_to_alias.end())
					{
						const std::string owner = map_it->second + "." + ty_part;
						if (const auto en = m_model.enums.find(owner); en != m_model.enums.end())
						{
							const auto item = en->second.cases.find(expression.text);
							if (item != en->second.cases.end())
							{
								result.type = en->second.type;
								const bool signed_enum =
									en->second.type.element && en->second.type.element->is_signed;
								if (signed_enum && static_cast<std::int64_t>(item->second) < 0)
									result.signed_constant = SignedConstant::Exact(
										static_cast<std::int64_t>(item->second)
									);
								else
									result.interval = Interval::Exact(item->second);
								return result;
							}
						}
					}
				}
			}
		}
		if (expression.first && expression.first->kind == Expr::Kind::Member
		    && expression.first->first && expression.first->first->kind == Expr::Kind::Name
		    && m_model.import_aliases.count(expression.first->first->text) != 0
		    && LookupVariable(expression.first->first->text) == nullptr)
		{
			const std::string owner =
				expression.first->first->text + "." + expression.first->text;
			const auto enumeration = m_model.enums.find(owner);
			if (enumeration != m_model.enums.end())
			{
				const auto item = enumeration->second.cases.find(expression.text);
				if (item == enumeration->second.cases.end())
				{
					AddError(
						expression.span,
						"enum `" + owner + "` has no case `" + expression.text + "`"
					);
					result.type = Type::Error();
				}
				else
				{
					result.type = enumeration->second.type;
					const bool signed_enum =
						enumeration->second.type.element
						&& enumeration->second.type.element->is_signed;
					if (signed_enum && static_cast<std::int64_t>(item->second) < 0)
						result.signed_constant =
							SignedConstant::Exact(static_cast<std::int64_t>(item->second));
					else
						result.interval = Interval::Exact(item->second);
				}
				return result;
			}
			const auto tagged = m_model.unions.find(owner);
			if (tagged != m_model.unions.end())
			{
				const auto var_it = tagged->second.variant_indices.find(expression.text);
				if (var_it == tagged->second.variant_indices.end())
				{
					AddError(
						expression.span,
						"union `" + owner + "` has no variant `" + expression.text + "`"
					);
					result.type = Type::Error();
				}
				else
				{
					const UnionVariantSymbol& variant = tagged->second.variants[var_it->second];
					if (variant.type.kind != Type::Kind::Void)
					{
						AddError(
							expression.span,
							"union variant `" + owner + "." + expression.text
								+ "` requires a payload of type `" + variant.type.ToString() + "`",
							"construct it with `" + owner + "." + expression.text + "(value)`"
						);
						result.type = Type::Error();
					}
					else
					{
						result.type     = tagged->second.type;
						result.interval = Interval::Exact(variant.tag);
					}
				}
				return result;
			}
		}
		if (expression.first && expression.first->kind == Expr::Kind::Name)
		{
			const std::string& owner = expression.first->text;
			if (m_model.import_aliases.count(owner) != 0 && LookupVariable(owner) == nullptr)
			{
				const std::string full   = owner + "." + expression.text;
				const auto        global = m_model.globals.find(full);
				if (global != m_model.globals.end())
				{
					if (m_enforce_reads && m_contract_depth == 0
					    && m_allowed_reads.count(global->second.symbol) == 0)
						AddError(
							expression.span,
							"cannot read global `" + full + "` not listed in `reads`"
						);
					m_model.resolved_globals[&expression] = full;
					result.type                           = global->second.type;
					result.symbol                         = global->second.symbol;
					result.is_lvalue                      = true;
					result.is_mutable                     = false;
					if (global->second.declaration && global->second.declaration->value)
					{
						const ExpressionInfo* initializer =
							m_model.Get(global->second.declaration->value.get());
						if (initializer)
						{
							result.interval        = initializer->interval;
							result.signed_constant = initializer->signed_constant;
							result.comptime_bool   = initializer->comptime_bool;
						}
					}
					return result;
				}
				AddError(
					expression.span,
					"imported module `" + owner + "` has no public symbol `" + expression.text + "`"
				);
				result.type = Type::Error();
				return result;
			}
			auto enumeration = m_model.enums.end();
			if (!m_current_import_alias.empty())
				enumeration = m_model.enums.find(m_current_import_alias + "." + owner);
			else
				enumeration = m_model.enums.find(owner);
			if (enumeration != m_model.enums.end())
			{
				const auto item = enumeration->second.cases.find(expression.text);
				if (item == enumeration->second.cases.end())
				{
					AddError(
						expression.span,
						"enum `" + owner + "` has no case `" + expression.text + "`"
					);
					result.type = Type::Error();
				}
				else
				{
					result.type = enumeration->second.type;
					const bool signed_enum =
						enumeration->second.type.element
						&& enumeration->second.type.element->is_signed;
					if (signed_enum && static_cast<std::int64_t>(item->second) < 0)
						result.signed_constant =
							SignedConstant::Exact(static_cast<std::int64_t>(item->second));
					else
						result.interval = Interval::Exact(item->second);
				}
				return result;
			}
			auto tagged = m_model.unions.end();
			if (!m_current_import_alias.empty())
				tagged = m_model.unions.find(m_current_import_alias + "." + owner);
			else
				tagged = m_model.unions.find(owner);
			if (tagged != m_model.unions.end())
			{
				const auto var_it = tagged->second.variant_indices.find(expression.text);
				if (var_it == tagged->second.variant_indices.end())
				{
					AddError(
						expression.span,
						"union `" + owner + "` has no variant `" + expression.text + "`"
					);
					result.type = Type::Error();
				}
				else
				{
					const UnionVariantSymbol& variant = tagged->second.variants[var_it->second];
					if (variant.type.kind != Type::Kind::Void)
					{
						AddError(
							expression.span,
							"union variant `" + owner + "." + expression.text
								+ "` requires a payload of type `" + variant.type.ToString() + "`",
							"construct it with `" + owner + "." + expression.text + "(value)`"
						);
						result.type = Type::Error();
					}
					else
					{
						result.type     = tagged->second.type;
						result.interval = Interval::Exact(variant.tag);
					}
				}
				return result;
			}
			if (expression.text == "max" && IsIntegerTypeName(owner))
			{
				TypeSyntax syntax = TypeSyntax::Named(owner, expression.first->span);
				result.type       = ResolveType(syntax);
				if (result.type.IsError())
					return result;
				if (PositiveValueBits(result.type) > 64)
				{
					AddError(
						expression.span,
						"`" + owner + ".max` exceeds the current 64-bit constant domain"
					);
					result.type = Type::Error();
				}
				else
					result.interval = Interval::Exact(IntegerMaximum(result.type));
				return result;
			}
			if (expression.text == "lanes"
			    && Type::ParseBuiltinVectorTypeName(owner).has_value())
			{
				const Type vt   = *Type::ParseBuiltinVectorTypeName(owner);
				result.type     = Type::Integer(64, false, "usize");
				result.interval = Interval::Exact(vt.array_length);
				return result;
			}
			if (expression.text == "min" && IsIntegerTypeName(owner))
			{
				TypeSyntax syntax = TypeSyntax::Named(owner, expression.first->span);
				result.type       = ResolveType(syntax);
				if (result.type.IsError())
					return result;
				if (!result.type.is_signed)
					result.interval = Interval::Exact(0);
				else if (result.type.bit_width > 64)
				{
					AddError(
						expression.span,
						"`" + owner + ".min` exceeds the current 64-bit constant domain"
					);
					result.type = Type::Error();
				}
				else
				{
					const std::uint64_t magnitude = std::uint64_t{1} << (result.type.bit_width - 1);
					result.signed_constant        = SignedConstant::Exact(
                        static_cast<std::int64_t>(std::uint64_t{0} - magnitude)
                    );
				}
				return result;
			}
		}
		ExpressionInfo base = CheckExpression(*expression.first);
		if (expression.text == "lanes" && (base.type.IsVector() || base.type.IsVectorMask()))
		{
			result.type     = Type::Integer(64, false, "usize");
			result.interval = Interval::Exact(base.type.array_length);
			return result;
		}
		if (expression.text == "len" && base.type.IsSequence())
		{
			result.type = Type::Integer(64, false, "usize");
			if (base.type.kind == Type::Kind::Array)
				result.interval = Interval::Exact(base.type.array_length);
			return result;
		}
		if (expression.text == "bits" && base.type.IsConcreteInteger())
		{
			// `bits` is a compile-time projection consumed by the following index;
			// strip refinement so `.bits` can never launder an expression's refinement.
			result.type = base.type;
			result.type.refinement.clear();
			return result;
		}
		if (base.type.kind == Type::Kind::Struct)
		{
			const auto found = m_model.structs.find(base.type.name);
			if (found != m_model.structs.end())
			{
				const auto field_it = found->second.field_indices.find(expression.text);
				if (field_it != found->second.field_indices.end())
				{
					const StructFieldSymbol& field = found->second.fields[field_it->second];
					if (base.type.is_secret && TypeContainsFloat(field.type))
					{
						AddError(
							expression.span,
							"cannot project floating-point member `" + expression.text
								+ "` from `secret` struct `" + base.type.name + "`",
							"floating-point hardware is not constant-time on subnormals"
						);
						result.type = Type::Error();
					}
					else
					{
						result.type = (base.type.is_secret && field.type.kind != Type::Kind::Void)
						                  ? PropagateSecret(field.type)
						                  : field.type;
					}
					result.is_lvalue  = base.is_lvalue;
					result.is_mutable =
						base.is_lvalue && base.is_mutable && !field.is_const;
					return result;
				}
			}
			AddError(
				expression.span,
				"struct `" + base.type.name + "` has no field `" + expression.text + "`"
			);
			result.type = Type::Error();
			return result;
		}
		if (base.type.kind == Type::Kind::Union)
		{
			AddError(
				expression.span,
				"cannot access variant `" + expression.text + "` of tagged union `"
					+ base.type.name + "` directly",
				"use `match` to inspect the active variant safely"
			);
			result.type = Type::Error();
			return result;
		}
		AddError(
			expression.span,
			"type `" + base.type.ToString() + "` has no member `" + expression.text + "`"
		);
		result.type = Type::Error();
		return result;
	}

	ExpressionInfo TypeChecker::CheckCompoundLiteral(
		const Expr& expression,
		const Type* expected
	)
	{
		ExpressionInfo result;
		Type           target = Type::Error();
		if (expression.type_operand)
			target = ResolveType(*expression.type_operand);
		else if (expected)
			target = *expected;
		else
		{
			AddError(
				expression.span,
				"compound literal requires an expected struct or fixed array type",
				"provide a typed destination or write an explicit type prefix such as `Point{ ... }`"
			);
			result.type = Type::Error();
			return result;
		}
		if (target.IsError())
		{
			result.type = Type::Error();
			return result;
		}
		if (target.kind == Type::Kind::Struct)
		{
			const auto found = m_model.structs.find(target.name);
			if (found == m_model.structs.end())
			{
				result.type = Type::Error();
				return result;
			}
			const StructSymbol& structure = found->second;
			bool                has_designated = false;
			bool                has_positional = false;
			for (const Expr::InitializerItem& item: expression.initializers)
			{
				if (item.field_name.empty())
					has_positional = true;
				else
					has_designated = true;
			}
			if (has_designated && has_positional)
			{
				AddError(
					expression.span,
					"cannot mix designated and positional initializers in a struct literal"
				);
				for (const Expr::InitializerItem& item: expression.initializers)
					if (item.value)
						CheckExpression(*item.value);
				result.type = Type::Error();
				return result;
			}
			if (has_designated)
			{
				std::vector<bool> initialized(structure.fields.size(), false);
				for (const Expr::InitializerItem& item: expression.initializers)
				{
					const auto field_it = structure.field_indices.find(item.field_name);
					if (field_it == structure.field_indices.end())
					{
						AddError(
							item.name_span,
							"struct `" + structure.name + "` has no field `" + item.field_name + "`"
						);
						if (item.value)
							CheckExpression(*item.value);
						continue;
					}
					const std::uint32_t field_index = field_it->second;
					if (initialized[field_index])
						AddError(
							item.name_span,
							"duplicate initializer for field `" + item.field_name + "`"
						);
					initialized[field_index] = true;
					if (item.value)
					{
						const StructFieldSymbol& field = structure.fields[field_index];
						ExpressionInfo           value = CheckExpression(*item.value, &field.type);
						MakeAssignable(
							*item.value,
							value,
							field.type,
							"struct field `" + field.name + "` initializer"
						);
					}
				}
				for (std::size_t index = 0; index < structure.fields.size(); ++index)
				{
					if (!initialized[index])
						AddError(
							expression.span,
							"missing initializer for field `" + structure.fields[index].name
								+ "` of struct `" + structure.name + "`"
						);
				}
			}
			else
			{
				if (expression.initializers.size() != structure.fields.size())
					AddError(
						expression.span,
						"struct `" + structure.name + "` expects "
							+ std::to_string(structure.fields.size()) + " field initializer(s), got "
							+ std::to_string(expression.initializers.size())
					);
				const std::size_t count =
					std::min(expression.initializers.size(), structure.fields.size());
				for (std::size_t index = 0; index < count; ++index)
				{
					const Expr::InitializerItem& item  = expression.initializers[index];
					const StructFieldSymbol&     field = structure.fields[index];
					if (item.value)
					{
						ExpressionInfo value = CheckExpression(*item.value, &field.type);
						MakeAssignable(
							*item.value,
							value,
							field.type,
							"struct field `" + field.name + "` initializer"
						);
					}
				}
				for (std::size_t index = count; index < expression.initializers.size(); ++index)
					if (expression.initializers[index].value)
						CheckExpression(*expression.initializers[index].value);
			}
			result.type = target;
			return result;
		}
		if (target.kind == Type::Kind::Union)
		{
			const auto found = m_model.unions.find(target.name);
			if (found == m_model.unions.end())
			{
				result.type = Type::Error();
				return result;
			}
			const UnionSymbol& tagged = found->second;
			if (expression.initializers.size() != 1
			    || expression.initializers[0].field_name.empty())
			{
				AddError(
					expression.span,
					"tagged union compound literal must initialize exactly one designated variant "
					"such as `{ .variant = value }`"
				);
				for (const Expr::InitializerItem& item: expression.initializers)
					if (item.value)
						CheckExpression(*item.value);
				result.type = Type::Error();
				return result;
			}
			const Expr::InitializerItem& item = expression.initializers[0];
			const auto var_it = tagged.variant_indices.find(item.field_name);
			if (var_it == tagged.variant_indices.end())
			{
				AddError(
					item.name_span,
					"union `" + tagged.name + "` has no variant `" + item.field_name + "`"
				);
				if (item.value)
					CheckExpression(*item.value);
				result.type = Type::Error();
				return result;
			}
			const UnionVariantSymbol& variant = tagged.variants[var_it->second];
			if (variant.type.kind == Type::Kind::Void)
			{
				AddError(
					item.name_span,
					"void variant `" + variant.name + "` carries no payload",
					"use `." + variant.name + "` or `" + tagged.name + "." + variant.name + "`"
				);
				if (item.value)
					CheckExpression(*item.value);
				result.type = Type::Error();
				return result;
			}
			if (item.value)
			{
				ExpressionInfo value = CheckExpression(*item.value, &variant.type);
				MakeAssignable(
					*item.value,
					value,
					variant.type,
					"union variant `" + variant.name + "` payload"
				);
				if (TypeContainsConsume(variant.type))
					ConsumeLinearExpr(*item.value);
			}
			result.type     = target;
			result.interval = Interval::Exact(variant.tag);
			return result;
		}
		if ((target.kind == Type::Kind::Vector && target.element)
		    || target.kind == Type::Kind::VectorMask)
		{
			const Type elem_target =
				target.kind == Type::Kind::VectorMask
					? Type::Bool().WithSecret(target.is_secret)
					: target.element->WithSecret(target.is_secret);
			bool any_secret = target.is_secret;
			for (const Expr::InitializerItem& item: expression.initializers)
			{
				if (!item.field_name.empty())
					AddError(item.name_span, "vector literal cannot use field designators");
				if (item.value)
				{
					ExpressionInfo value = CheckExpression(*item.value, &elem_target);
					any_secret           = any_secret || value.type.is_secret;
					MakeAssignable(
						*item.value,
						value,
						elem_target.WithSecret(any_secret),
						"vector lane initializer"
					);
				}
			}
			if (expression.initializers.size() != target.array_length)
				AddError(
					expression.span,
					"vector literal has " + std::to_string(expression.initializers.size())
						+ " lane(s), expected " + std::to_string(target.array_length)
				);
			result.type = target.WithSecret(any_secret);
			return result;
		}
		if (target.kind == Type::Kind::Array && target.element)
		{
			for (const Expr::InitializerItem& item: expression.initializers)
			{
				if (!item.field_name.empty())
					AddError(item.name_span, "array compound literal cannot use field designators");
				if (item.value)
				{
					ExpressionInfo value = CheckExpression(*item.value, target.element.get());
					MakeAssignable(*item.value, value, *target.element, "array element initializer");
				}
			}
			if (expression.initializers.size() != target.array_length)
				AddError(
					expression.span,
					"array literal has " + std::to_string(expression.initializers.size())
						+ " element(s), expected " + std::to_string(target.array_length)
				);
			result.type = target;
			return result;
		}
		AddError(
			expression.span,
			"compound literal cannot initialize type `" + target.ToString() + "`",
			"compound literals initialize struct or fixed array types"
		);
		for (const Expr::InitializerItem& item: expression.initializers)
			if (item.value)
				CheckExpression(*item.value);
		result.type = Type::Error();
		return result;
	}

	bool TypeChecker::SpecializeIdealInteger(
		const Expr&        expression,
		const Type&        target,
		const std::string& context
	)
	{
		ExpressionInfo* info = m_model.Get(&expression);
		if (!info)
			return false;
		if (info->type.IsError())
			return false;
		if (info->type == target)
			return true;
		if (info->type.kind != Type::Kind::UntypedInteger)
			return false;
		if (!target.IsConcreteInteger() && target.kind != Type::Kind::Enum)
		{
			AddError(
				expression.span,
				context + " does not provide an integer type",
				"got " + target.ToString()
			);
			info->type = Type::Error();
			return false;
		}

		bool valid      = true;
		auto specialize = [&](const std::unique_ptr<Expr>& child)
		{
			if (!child)
				return;
			ExpressionInfo* child_info = m_model.Get(child.get());
			if (child_info && child_info->type.kind == Type::Kind::UntypedInteger)
				valid = SpecializeIdealInteger(*child, target, context) && valid;
			else if (child_info && !child_info->type.IsError() && child_info->type != target)
			{
				AddError(
					child->span,
					context + " contains a concrete integer of a different type",
					"expected " + target.ToString() + ", got " + child_info->type.ToString()
				);
				valid = false;
			}
		};

		switch (expression.kind)
		{
			case Expr::Kind::Integer:
				if (!FitsPositiveBits(expression.integer_value, PositiveValueBits(target)))
				{
					AddError(
						expression.span,
						"integer literal `" + expression.text + "` does not fit "
							+ target.ToString()
					);
					valid = false;
				}
				else if (target.kind == Type::Kind::Enum)
				{
					const auto en_it      = m_model.enums.find(target.name);
					bool       found_case = false;
					if (en_it != m_model.enums.end())
					{
						const bool signed_enum =
							en_it->second.type.element && en_it->second.type.element->is_signed;
						const Int128 lit_val = static_cast<Int128>(expression.integer_value);
						for (const auto& [cname, cval]: en_it->second.cases)
						{
							(void)cname;
							const Int128 case_val =
								signed_enum
									? (cval >= (std::uint64_t{1} << 63)
									       ? (static_cast<Int128>(
												  cval - (std::uint64_t{1} << 63)
											  )
									          - static_cast<Int128>(
												  std::uint64_t{1} << 63
											  ))
									       : static_cast<Int128>(cval))
									: static_cast<Int128>(cval);
							if (case_val == lit_val)
							{
								found_case = true;
								break;
							}
						}
					}
					if (!found_case)
					{
						AddError(
							expression.span,
							"integer literal `" + expression.text
								+ "` is not a declared case of enum `" + target.name + "`"
						);
						valid = false;
					}
				}
				break;
			case Expr::Kind::Unary:
				if (target.kind == Type::Kind::Enum)
				{
					AddError(
						expression.span,
						"an enum context accepts only a single unsuffixed integer literal"
					);
					valid = false;
					break;
				}
				if (expression.text == "-" && expression.first
				    && expression.first->kind == Expr::Kind::Integer)
				{
					const Expr&     literal    = *expression.first;
					ExpressionInfo* child_info = m_model.Get(&literal);
					if (!target.is_signed && literal.integer_value != 0)
					{
						AddError(
							expression.span,
							"negative ideal integer expression cannot be represented as "
								+ target.ToString(),
							"use a signed contextual type; unsigned integer values begin at zero"
						);
						valid = false;
					}
					else if (!FitsNegativeMagnitude(literal.integer_value, target))
					{
						AddError(
							expression.span,
							"integer literal `-" + literal.text + "` does not fit "
								+ target.ToString()
						);
						valid = false;
					}
					if (child_info)
						child_info->type = valid ? target : Type::Error();
					if (valid)
					{
						if (literal.integer_value == 0)
							info->interval = Interval::Exact(0);
						else if (target.bit_width <= 64)
							info->signed_constant = SignedConstant::Exact(
								static_cast<std::int64_t>(std::uint64_t{0} - literal.integer_value)
							);
					}
					break;
				}
				if (expression.text == "-" && !target.is_signed)
				{
					const ExpressionInfo* operand = m_model.Get(expression.first.get());
					const bool            zero    = operand && operand->interval.known
					               && operand->interval.lower == 0 && operand->interval.upper == 0;
					if (!zero)
					{
						AddError(
							expression.span,
							"negative ideal integer expression cannot be represented as "
								+ target.ToString(),
							"use a signed contextual type; unsigned integer values begin at zero"
						);
						valid = false;
					}
				}
				specialize(expression.first);
				break;
			case Expr::Kind::Binary:
				if (target.kind == Type::Kind::Enum)
				{
					AddError(
						expression.span,
						"an enum context accepts only a single unsuffixed integer literal"
					);
					valid = false;
					break;
				}
				specialize(expression.first);
				specialize(expression.second);
				break;
			case Expr::Kind::Conditional:
				if (target.kind == Type::Kind::Enum)
				{
					AddError(
						expression.span,
						"an enum context accepts only a single unsuffixed integer literal"
					);
					valid = false;
					break;
				}
				specialize(expression.second);
				specialize(expression.third);
				break;
			default:
				AddError(
					expression.span,
					"cannot contextually type this ideal integer expression",
					"add an explicit integer suffix"
				);
				valid = false;
				break;
		}

		info->type = valid ? target : Type::Error();
		return valid;
	}

	bool TypeChecker::RequireConcreteInteger(
		const Expr&        expression,
		ExpressionInfo&    value,
		const std::string& context
	)
	{
		if (value.type.kind != Type::Kind::UntypedInteger)
			return !value.type.IsError();
		AddError(
			expression.span,
			"cannot infer a concrete type for ideal integer expression",
			context
				+ " provides no integer type; add a suffix or use the expression in a typed "
				  "initializer, assignment, argument, return, or operation with a concrete "
				  "integer"
		);
		value.type                       = Type::Error();
		m_model.expressions[&expression] = value;
		return false;
	}

	bool TypeChecker::ValidateGlobalConstant(
		const Expr&                            expression,
		const std::unordered_set<std::string>& initialized_globals
	)
	{
		const ExpressionInfo* info = m_model.Get(&expression);
		if (!info || info->type.IsError())
			return false;
		switch (expression.kind)
		{
			case Expr::Kind::Integer:
			case Expr::Kind::Float:
			case Expr::Kind::Bool:
			case Expr::Kind::Null:
			case Expr::Kind::ByteCharacter:
			case Expr::Kind::ByteString:
			case Expr::Kind::String:
			case Expr::Kind::EnumShorthand:
			case Expr::Kind::Sizeof:
			case Expr::Kind::Alignof: return true;
			case Expr::Kind::Name:
				if (initialized_globals.count(expression.text) != 0)
					return true;
				if (m_model.globals.count(expression.text) != 0)
				{
					AddError(
						expression.span,
						"global constant initializer references `" + expression.text
							+ "` before its declaration",
						"declare referenced global constants earlier in the module"
					);
					return false;
				}
				AddError(
					expression.span,
					"global constant initializer must be a compile-time constant"
				);
				return false;
			case Expr::Kind::Member:
				if (m_model.resolved_globals.count(&expression) != 0)
					return true;
				if (expression.first && expression.first->kind == Expr::Kind::Member
				    && expression.first->first
				    && expression.first->first->kind == Expr::Kind::Name
				    && m_model.import_aliases.count(expression.first->first->text) != 0)
				{
					const std::string qname =
						expression.first->first->text + "." + expression.first->text;
					if (m_model.enums.count(qname) != 0 || m_model.unions.count(qname) != 0)
						return true;
				}
				if (expression.first && expression.first->kind == Expr::Kind::Name
				    && (m_model.enums.count(expression.first->text) != 0
				        || m_model.unions.count(expression.first->text) != 0
				        || ((expression.text == "max" || expression.text == "min")
				            && IsIntegerTypeName(expression.first->text))))
					return true;
				if (expression.text == "len" && expression.first)
				{
					const ExpressionInfo* base = m_model.Get(expression.first.get());
					if (base && base->type.kind == Type::Kind::Array)
						return ValidateGlobalConstant(*expression.first, initialized_globals);
				}
				if (expression.first)
				{
					const ExpressionInfo* base = m_model.Get(expression.first.get());
					if (base && base->type.kind == Type::Kind::Struct)
						return ValidateGlobalConstant(*expression.first, initialized_globals);
				}
				AddError(
					expression.span,
					"global constant initializer must be a compile-time constant"
				);
				return false;
			case Expr::Kind::Unary:
				if ((expression.text == "+" || expression.text == "-" || expression.text == "!"
				     || expression.text == "~")
				    && expression.first)
				{
					return ValidateGlobalConstant(*expression.first, initialized_globals);
				}
				AddError(
					expression.span,
					"global constant initializer must be a compile-time constant"
				);
				return false;
			case Expr::Kind::Binary:
				{
					if (!expression.first || !expression.second)
						return false;
					const ExpressionInfo* left  = m_model.Get(expression.first.get());
					const ExpressionInfo* right = m_model.Get(expression.second.get());
					if ((left && left->type.IsFloat()) || (right && right->type.IsFloat()))
					{
						AddError(
							expression.span,
							"global floating-point constant must be a literal, negation, or "
							"reference to an earlier global constant",
							"floating-point arithmetic is not constant-folded in global "
							"initializers"
						);
						return false;
					}
					if (info->type.IsConcreteInteger() && info->type.bit_width > 64)
					{
						AddError(
							expression.span,
							"global constant binary arithmetic currently supports widths through "
							"64 bits"
						);
						return false;
					}
					return ValidateGlobalConstant(*expression.first, initialized_globals)
					    && ValidateGlobalConstant(*expression.second, initialized_globals);
				}
			case Expr::Kind::Conditional:
				return expression.first && expression.second && expression.third
				    && ValidateGlobalConstant(*expression.first, initialized_globals)
				    && ValidateGlobalConstant(*expression.second, initialized_globals)
				    && ValidateGlobalConstant(*expression.third, initialized_globals);
			case Expr::Kind::Call:
				if (expression.first && expression.arguments.size() == 1
				    && (expression.first->kind == Expr::Kind::EnumShorthand
				        || (expression.first->kind == Expr::Kind::Member && expression.first->first
				            && expression.first->first->kind == Expr::Kind::Name
				            && m_model.unions.count(expression.first->first->text) != 0)))
					return ValidateGlobalConstant(*expression.arguments[0], initialized_globals);
				if (expression.first && expression.first->kind == Expr::Kind::Name
				    && expression.arguments.size() == 1)
				{
					const std::string& name = expression.first->text;
					if (IsUnshadowedBuiltinCall(m_model, &expression, "cfg") && info
					    && info->comptime_bool.has_value())
						return true;
					if (IsIntegerTypeName(name) || name == "bool"
					    || m_model.enums.count(name) != 0)
					{
						const ExpressionInfo* source = m_model.Get(expression.arguments[0].get());
						if (source && !source->type.IsFloat()
						    && (!source->type.IsConcreteInteger() || source->type.bit_width <= 64)
						    && (!info->type.IsConcreteInteger() || info->type.bit_width <= 64))
							return ValidateGlobalConstant(
								*expression.arguments[0],
								initialized_globals
							);
					}
				}
				AddError(
					expression.span,
					"global constant initializer cannot call functions or perform unsupported "
					"compile-time conversions",
					"use literal constants, scalar conversions, or earlier global constants"
				);
				return false;
			case Expr::Kind::Index:
				if (expression.first && expression.first->kind == Expr::Kind::Member
				    && expression.first->text == "bits" && expression.first->first)
					return ValidateGlobalConstant(*expression.first->first, initialized_globals);
				AddError(
					expression.span,
					"global constant initializer must be a compile-time constant"
				);
				return false;
			case Expr::Kind::Lut:
				return expression.first
				    && ValidateGlobalConstant(*expression.first, initialized_globals);
			case Expr::Kind::CompoundLiteral:
				for (const Expr::InitializerItem& item: expression.initializers)
					if (!item.value || !ValidateGlobalConstant(*item.value, initialized_globals))
						return false;
				return true;
			case Expr::Kind::Old:
			case Expr::Kind::Forall:
			case Expr::Kind::Range:
				AddError(
					expression.span,
					"global constant initializer must be a compile-time constant"
				);
				return false;
		}
		return false;
	}

	bool TypeChecker::MakeAssignable(
		const Expr&        expression,
		ExpressionInfo&    value,
		const Type&        target,
		const std::string& context
	)
	{
		// Enforce element refinement compatibility across slices, pointers, and arrays.
		// Mutable views/arrays require exact element refinement match; read-only views
		// (`const T[]` / `const T*`) allow weakening (dropping refinement) but forbid
		// strengthening unrefined elements into a refined element type without proof.
		const bool target_is_container =
			(target.kind == Type::Kind::Slice || target.kind == Type::Kind::Pointer
			 || target.kind == Type::Kind::Array || target.kind == Type::Kind::DynamicArray)
			&& target.element;
		const bool value_is_container =
			(value.type.kind == Type::Kind::Slice || value.type.kind == Type::Kind::Pointer
			 || value.type.kind == Type::Kind::Array || value.type.kind == Type::Kind::DynamicArray)
			&& value.type.element;
		if (target_is_container && value_is_container
		    && target.element->WithoutSecret() == value.type.element->WithoutSecret())
		{
			const bool target_is_readonly_view =
				(target.kind == Type::Kind::Slice || target.kind == Type::Kind::Pointer)
				&& target.is_const;
			if (!TypesMatchRefinementCompat(*value.type.element, *target.element, target_is_readonly_view))
			{
				AddError(
					expression.span,
					"element refinement type must match destination",
					"source is `" + value.type.ToString() + "`, while destination requires `"
						+ target.ToString() + "`"
				);
				return false;
			}
		}
		if (value.type == target || value.type.IsError() || target.IsError())
		{
			return true;
		}
		// Implicit public -> secret widening is sound only for value types without mutable
		// view/pointer aliasing; otherwise writes through the `secret` copy leak into public storage.
		if (target.is_secret && !value.type.is_secret
		    && value.type.WithoutSecret() == target.WithoutSecret())
		{
			if (TypeContainsMutableViewOrPointer(value.type))
			{
				AddError(
					expression.span,
					"cannot implicitly widen type `" + value.type.ToString()
						+ "` containing a mutable slice or pointer to `" + target.ToString() + "`",
					"writes through the `secret` view would leak secrets into public storage; "
					"use `const` views or declare the storage `secret` at origin"
				);
				return false;
			}
			return true;
		}
		if (!target.is_secret && value.type.is_secret
		    && value.type.WithoutSecret() == target.WithoutSecret())
		{
			AddError(
				expression.span,
				"cannot implicitly convert `secret` value to public type `" + target.ToString()
					+ "`",
				"use explicit `declassify(...)` at the intentional public output boundary"
			);
			return false;
		}
		if (target.kind == Type::Kind::Slice && target.element
		    && (value.type.kind == Type::Kind::Array || value.type.kind == Type::Kind::DynamicArray)
		    && value.type.element
		    && value.type.element->WithoutSecret() == target.element->WithoutSecret())
		{
			const bool src_secret = value.type.is_secret || value.type.element->is_secret;
			const bool dst_secret = target.is_secret || target.element->is_secret;
			if (src_secret && !dst_secret)
			{
				AddError(
					expression.span,
					"cannot convert `secret` array to public slice without `declassify(...)`",
					"source is `" + value.type.ToString() + "`, while destination requires `"
						+ target.ToString() + "`"
				);
				return false;
			}
			if (!src_secret && dst_secret && !target.is_const)
			{
				AddError(
					expression.span,
					"cannot alias mutable public array as mutable `secret` slice",
					"writes through `" + target.ToString() + "` would leak secrets into public `"
						+ value.type.ToString() + "`; use `const secret` for read-only views"
				);
				return false;
			}
			if (!target.is_const && (!value.is_mutable || value.type.is_const))
			{
				AddError(
					expression.span,
					"cannot create mutable slice from immutable array",
					"array storage is `const`, while destination requires `" + target.ToString()
						+ "`"
				);
				return false;
			}
			return true;
		}
		if (target.kind == Type::Kind::Slice && value.type.kind == Type::Kind::Slice
		    && target.element && value.type.element
		    && target.element->WithoutSecret() == value.type.element->WithoutSecret())
		{
			const bool src_secret = value.type.is_secret || value.type.element->is_secret;
			const bool dst_secret = target.is_secret || target.element->is_secret;
			if (src_secret && !dst_secret)
			{
				AddError(
					expression.span,
					"cannot convert `secret` slice to public slice without `declassify(...)`",
					"source is `" + value.type.ToString() + "`, while destination requires `"
						+ target.ToString() + "`"
				);
				return false;
			}
			if (!src_secret && dst_secret && !target.is_const)
			{
				AddError(
					expression.span,
					"cannot alias mutable public slice as mutable `secret` slice",
					"writes through `" + target.ToString() + "` would leak secrets into public `"
						+ value.type.ToString() + "`; use `const secret` for read-only views"
				);
				return false;
			}
			if (!target.is_const && value.type.is_const)
			{
				AddError(
					expression.span,
					"cannot convert read-only slice to mutable slice",
					"source is `" + value.type.ToString() + "`, while destination requires `"
						+ target.ToString() + "`"
				);
				return false;
			}
			return true;
		}
		if (value.type.kind == Type::Kind::UntypedInteger
		    && (target.IsConcreteInteger() || target.kind == Type::Kind::Enum))
		{
			const bool specialized = SpecializeIdealInteger(expression, target, context);
			if (const ExpressionInfo* specialized_value = m_model.Get(&expression))
				value = *specialized_value;
			return specialized;
		}
		if (value.type.kind == Type::Kind::Null && target.kind == Type::Kind::Pointer)
		{
			value.type                       = target;
			m_model.expressions[&expression] = value;
			return true;
		}
		if (target.kind == Type::Kind::Pointer && value.type.kind == Type::Kind::Pointer
		    && target.element && value.type.element
		    && target.element->WithoutSecret() == value.type.element->WithoutSecret())
		{
			const bool src_secret = value.type.is_secret || value.type.element->is_secret;
			const bool dst_secret = target.is_secret || target.element->is_secret;
			if (src_secret && !dst_secret)
			{
				AddError(
					expression.span,
					"cannot convert `secret` pointer to public pointer without `declassify(...)`",
					"source is `" + value.type.ToString() + "`, while destination requires `"
						+ target.ToString() + "`"
				);
				return false;
			}
			if (!src_secret && dst_secret && !target.is_const)
			{
				AddError(
					expression.span,
					"cannot alias mutable public pointer as mutable `secret` pointer",
					"use `const secret` for read-only views"
				);
				return false;
			}
			if (!target.is_const && value.type.is_const)
			{
				AddError(
					expression.span,
					"cannot convert read-only pointer to mutable pointer",
					"source is `" + value.type.ToString() + "`, while destination requires `"
						+ target.ToString() + "`"
				);
				return false;
			}
			return true;
		}
		if (value.type.kind == Type::Kind::UntypedFloat && target.IsConcreteFloat())
		{
			SpecializeIdealFloat(expression, target);
			value.type                       = target;
			m_model.expressions[&expression] = value;
			return true;
		}
		if (expression.kind == Expr::Kind::EnumShorthand && target.kind == Type::Kind::Enum)
		{
			const auto enumeration = m_model.enums.find(target.name);
			if (enumeration != m_model.enums.end())
			{
				const auto item = enumeration->second.cases.find(expression.text);
				if (item != enumeration->second.cases.end())
				{
					value.type = target;
					const bool signed_enum =
						enumeration->second.type.element
						&& enumeration->second.type.element->is_signed;
					if (signed_enum && static_cast<std::int64_t>(item->second) < 0)
						value.signed_constant =
							SignedConstant::Exact(static_cast<std::int64_t>(item->second));
					else
						value.interval = Interval::Exact(item->second);
					m_model.expressions[&expression] = value;
					return true;
				}
			}
		}
		AddError(
			expression.span,
			context + " has incompatible type",
			"expected " + target.ToString() + ", got " + value.type.ToString()
				+ "; Rhenium does not perform numeric promotions or implicit width conversions"
		);
		return false;
	}

	void TypeChecker::SpecializeIdealFloat(const Expr& expression, const Type& target)
	{
		if (auto* info = m_model.Get(&expression);
		    info && info->type.kind == Type::Kind::UntypedFloat)
			info->type = target;
		if (expression.kind == Expr::Kind::Unary && expression.first)
			SpecializeIdealFloat(*expression.first, target);
		else if (expression.kind == Expr::Kind::Binary && expression.first && expression.second)
		{
			SpecializeIdealFloat(*expression.first, target);
			SpecializeIdealFloat(*expression.second, target);
		}
		else if (expression.kind == Expr::Kind::Conditional && expression.second
		         && expression.third)
		{
			SpecializeIdealFloat(*expression.second, target);
			SpecializeIdealFloat(*expression.third, target);
		}
	}

	void TypeChecker::AnalyzeTerminationCycles(const Module& module)
	{
		// Build the intra-module call graph across all local functions (including
		// `spec` functions). VerificationIR checks direct self-recursion `decreases`,
		// so any mutual-recursion cycle involving a `spec` function or a function
		// declaring `decreases` must be rejected explicitly rather than silently
		// escaping termination checking.
		std::unordered_map<std::string, std::vector<std::string>> graph;
		std::unordered_map<std::string, const FunctionDecl*>      decls;

		auto collect_expr = [&](auto&& self, const Expr* e, std::vector<std::string>& out,
		                        std::unordered_set<std::string>& seen) -> void
		{
			if (!e)
				return;
			if (e->kind == Expr::Kind::Call)
			{
				const auto it = m_model.resolved_calls.find(e);
				if (it != m_model.resolved_calls.end())
				{
					const auto fn_it = m_model.functions.find(it->second);
					if (fn_it != m_model.functions.end() && !fn_it->second.is_imported
					    && !fn_it->second.is_extern)
					{
						if (seen.insert(it->second).second)
							out.push_back(it->second);
					}
				}
			}
			self(self, e->first.get(), out, seen);
			self(self, e->second.get(), out, seen);
			self(self, e->third.get(), out, seen);
			for (const auto& arg: e->arguments)
				self(self, arg.get(), out, seen);
			for (const auto& item: e->initializers)
				self(self, item.value.get(), out, seen);
		};
		auto collect_stmt = [&](auto&& self, const Stmt* s, std::vector<std::string>& out,
		                        std::unordered_set<std::string>& seen) -> void
		{
			if (!s)
				return;
			collect_expr(collect_expr, s->array_extent.get(), out, seen);
			collect_expr(collect_expr, s->expression.get(), out, seen);
			collect_expr(collect_expr, s->condition.get(), out, seen);
			for (const auto& child: s->statements)
				self(self, child.get(), out, seen);
			for (const auto& arm: s->arms)
				self(self, arm.get(), out, seen);
			self(self, s->initializer.get(), out, seen);
			self(self, s->iteration.get(), out, seen);
			self(self, s->then_branch.get(), out, seen);
			self(self, s->else_branch.get(), out, seen);
		};

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Function || !declaration->function)
				continue;
			const FunctionDecl& fn = *declaration->function;
			if (!fn.body)
				continue;
			decls[fn.name] = &fn;
			std::vector<std::string>        callees;
			std::unordered_set<std::string> seen;
			for (const auto& c: fn.contracts)
				collect_expr(collect_expr, c.get(), callees, seen);
			for (const auto& e: fn.ensures)
				collect_expr(collect_expr, e.get(), callees, seen);
			collect_expr(collect_expr, fn.decreases.get(), callees, seen);
			collect_stmt(collect_stmt, fn.body.get(), callees, seen);
			graph[fn.name] = std::move(callees);
		}

		// Tarjan strongly connected components.
		std::unordered_map<std::string, std::uint32_t> index_map;
		std::unordered_map<std::string, std::uint32_t> lowlink;
		std::unordered_set<std::string>                on_stack;
		std::vector<std::string>                       stack;
		std::uint32_t                                  next_index = 1;

		auto strongconnect = [&](auto&& self, const std::string& v) -> void
		{
			index_map[v] = next_index;
			lowlink[v]   = next_index;
			++next_index;
			stack.push_back(v);
			on_stack.insert(v);

			if (const auto it = graph.find(v); it != graph.end())
			{
				for (const std::string& w: it->second)
				{
					if (index_map.find(w) == index_map.end())
					{
						self(self, w);
						lowlink[v] = std::min(lowlink[v], lowlink[w]);
					}
					else if (on_stack.count(w) != 0)
					{
						lowlink[v] = std::min(lowlink[v], index_map[w]);
					}
				}
			}

			if (lowlink[v] == index_map[v])
			{
				std::vector<std::string> scc;
				for (;;)
				{
					std::string w = std::move(stack.back());
					stack.pop_back();
					on_stack.erase(w);
					scc.push_back(w);
					if (w == v)
						break;
				}
				if (scc.size() > 1)
				{
					std::sort(scc.begin(), scc.end());
					std::string cycle_desc;
					for (std::size_t i = 0; i < scc.size(); ++i)
					{
						if (i > 0)
							cycle_desc += ", ";
						cycle_desc += "`" + scc[i] + "`";
					}
					for (const std::string& member: scc)
					{
						const auto dit = decls.find(member);
						if (dit == decls.end() || !dit->second)
							continue;
						const FunctionDecl& fn = *dit->second;
						if (fn.is_spec)
						{
							AddError(
								fn.span,
								"mutually recursive `spec` function `" + fn.name
									+ "` is not allowed",
								"cycle involves: " + cycle_desc
									+ "; `spec` functions must terminate via direct self-recursion "
									  "with a `decreases` measure"
							);
						}
						else if (fn.is_lemma)
						{
							AddError(
								fn.span,
								"mutually recursive `lemma` `" + fn.name + "` is not allowed",
								"cycle involves: " + cycle_desc
									+ "; `lemma`s must terminate via direct self-recursion with a "
									  "`decreases` measure"
							);
						}
						else if (fn.decreases)
						{
							AddError(
								fn.decreases->span,
								"mutually recursive function `" + fn.name
									+ "` cannot verify termination with `decreases` alone",
								"mutual recursion cycle involves: " + cycle_desc
									+ "; unify into a directly recursive function or remove mutual "
									  "recursion"
							);
						}
					}
				}
			}
		};

		for (const auto& [name, _]: decls)
			if (index_map.find(name) == index_map.end())
				strongconnect(strongconnect, name);
	}

	void TypeChecker::AnalyzeStackBudgets(const Module& module)
	{
		constexpr std::uint64_t kBaseFrameBytes = 64;

		struct DirectCall
		{
			std::string   callee;
			SourceSpan    span;
			std::uint64_t count = 1;
		};

		struct StackAnalysis
		{
			bool                     bounded     = true;
			std::uint64_t            local_bytes = 0;
			std::uint64_t            total_bytes = 0;
			std::vector<std::string> max_chain;
			std::string              unbounded_reason;
		};

		std::unordered_map<std::string, std::uint64_t>           local_frames;
		std::unordered_map<std::string, std::vector<DirectCall>> call_graph;

		auto collect_expr_calls =
			[&](auto&& self, const Expr* expr, std::vector<DirectCall>& out,
		        std::unordered_map<std::string, std::size_t>& call_index) -> void
		{
			if (!expr)
				return;
			if (expr->kind == Expr::Kind::Call)
			{
				const auto it = m_model.resolved_calls.find(expr);
				if (it != m_model.resolved_calls.end())
				{
					const auto fn_it = m_model.functions.find(it->second);
					if (fn_it != m_model.functions.end() && !fn_it->second.is_spec
					    && !fn_it->second.is_lemma)
					{
						auto [slot_it, inserted] =
							call_index.emplace(it->second, out.size());
						if (inserted)
							out.push_back(DirectCall{it->second, expr->span, 1});
						else
							out[slot_it->second].count += 1;
					}
				}
			}
			self(self, expr->first.get(), out, call_index);
			self(self, expr->second.get(), out, call_index);
			self(self, expr->third.get(), out, call_index);
			for (const auto& arg: expr->arguments)
				self(self, arg.get(), out, call_index);
			for (const auto& item: expr->initializers)
				self(self, item.value.get(), out, call_index);
		};

		auto walk_stmt =
			[&](auto&& self, const Stmt* stmt, std::uint64_t& frame_bytes,
		        std::vector<DirectCall>& calls,
		        std::unordered_map<std::string, std::size_t>& call_index) -> void
		{
			if (!stmt)
				return;
			if (stmt->kind == Stmt::Kind::Assert)
				return;

			if (stmt->kind == Stmt::Kind::Variable)
			{
				const auto type_it = m_model.statement_types.find(stmt);
				if (type_it != m_model.statement_types.end())
				{
					if (type_it->second.kind == Type::Kind::DynamicArray)
						AddStackSlot(frame_bytes, 16, 8);
					else if (const auto layout = ComputeTypeLayout(type_it->second, m_model))
						AddStackSlot(frame_bytes, layout->size, layout->align);
				}
			}
			else if (stmt->kind == Stmt::Kind::RangeFor)
			{
				AddStackSlot(frame_bytes, 8, 8);
				if (const ExpressionInfo* seq = m_model.Get(stmt->expression.get()))
					if (seq->type.element)
						if (const auto layout = ComputeTypeLayout(*seq->type.element, m_model))
							AddStackSlot(frame_bytes, layout->size, layout->align);
			}
			else if (stmt->kind == Stmt::Kind::Match)
			{
				const auto arm_it = m_model.union_match_arms.find(stmt);
				if (arm_it != m_model.union_match_arms.end())
					for (const auto& arm: arm_it->second)
						if (arm && arm->has_payload && !arm->binding_name.empty())
							if (const auto layout = ComputeTypeLayout(arm->payload_type, m_model))
								AddStackSlot(frame_bytes, layout->size, layout->align);
			}

			collect_expr_calls(collect_expr_calls, stmt->array_extent.get(), calls, call_index);
			collect_expr_calls(collect_expr_calls, stmt->expression.get(), calls, call_index);
			collect_expr_calls(collect_expr_calls, stmt->condition.get(), calls, call_index);

			for (const auto& child: stmt->statements)
				self(self, child.get(), frame_bytes, calls, call_index);
			for (const auto& arm: stmt->arms)
				self(self, arm.get(), frame_bytes, calls, call_index);
			self(self, stmt->initializer.get(), frame_bytes, calls, call_index);
			self(self, stmt->iteration.get(), frame_bytes, calls, call_index);
			self(self, stmt->then_branch.get(), frame_bytes, calls, call_index);
			self(self, stmt->else_branch.get(), frame_bytes, calls, call_index);
		};

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Function || !declaration->function)
				continue;
			const FunctionDecl& fn    = *declaration->function;
			const auto          fn_it = m_model.functions.find(fn.name);
			if (fn_it == m_model.functions.end() || fn_it->second.is_spec || fn_it->second.is_lemma
			    || fn_it->second.is_extern)
				continue;

			std::uint64_t frame_bytes = kBaseFrameBytes;
			for (const ParameterSymbol& param: fn_it->second.parameters)
			{
				if (param.out)
					AddStackSlot(frame_bytes, 8, 8);
				else if (const auto layout = ComputeTypeLayout(param.type, m_model))
					AddStackSlot(frame_bytes, layout->size, layout->align);
				else
					AddStackSlot(frame_bytes, 16, 8);
			}
			std::vector<DirectCall>                      calls;
			std::unordered_map<std::string, std::size_t> call_index;
			walk_stmt(walk_stmt, fn.body.get(), frame_bytes, calls, call_index);
			AddStackSlot(frame_bytes, 0, 16);
			local_frames[fn.name] = frame_bytes;
			call_graph[fn.name]   = std::move(calls);
		}

		std::unordered_map<std::string, StackAnalysis> bounded_memo;

		auto compute_stack = [&](const std::string& root) -> StackAnalysis
		{
			std::vector<std::string>        stack;
			std::unordered_set<std::string> on_stack;

			auto dfs = [&](auto&& self, const std::string& name) -> StackAnalysis
			{
				if (const auto memo_it = bounded_memo.find(name); memo_it != bounded_memo.end())
					return memo_it->second;

				const auto fn_it = m_model.functions.find(name);
				if (fn_it == m_model.functions.end())
					return StackAnalysis{};
				const FunctionSymbol& sym = fn_it->second;

				if (sym.is_imported)
				{
					StackAnalysis res;
					if (sym.declaration && sym.declaration->computed_stack_bytes > 0)
					{
						res.local_bytes = sym.declaration->computed_stack_bytes;
						res.total_bytes = sym.declaration->computed_stack_bytes;
						res.max_chain.push_back(
							name + " (" + std::to_string(res.total_bytes) + "B, imported)"
						);
						bounded_memo[name] = res;
						return res;
					}
					if (sym.declaration && sym.declaration->stack_limit)
					{
						res.local_bytes = *sym.declaration->stack_limit;
						res.total_bytes = *sym.declaration->stack_limit;
						res.max_chain.push_back(
							name + " (" + std::to_string(res.total_bytes) + "B, stack_limit)"
						);
						bounded_memo[name] = res;
						return res;
					}
					res.bounded = false;
					res.unbounded_reason =
						"calls imported function `" + name + "` without a static stack bound";
					return res;
				}
				if (sym.is_extern)
				{
					StackAnalysis res;
					if (sym.declaration && sym.declaration->stack_limit)
					{
						res.local_bytes = *sym.declaration->stack_limit;
						res.total_bytes = *sym.declaration->stack_limit;
						res.max_chain.push_back(
							name + " (" + std::to_string(res.total_bytes) + "B, extern)"
						);
						bounded_memo[name] = res;
						return res;
					}
					res.bounded = false;
					res.unbounded_reason = "calls extern function `" + name
					                     + "` without a `stack_limit` annotation";
					return res;
				}

				if (on_stack.count(name) != 0)
				{
					std::string cycle;
					bool        started = false;
					for (const std::string& node: stack)
					{
						if (node == name)
							started = true;
						if (started)
						{
							if (!cycle.empty())
								cycle += " -> ";
							cycle += node;
						}
					}
					if (!cycle.empty())
						cycle += " -> ";
					cycle += name;
					StackAnalysis res;
					res.bounded          = false;
					res.unbounded_reason = "recursive call cycle: " + cycle;
					return res;
				}

				stack.push_back(name);
				on_stack.insert(name);

				const std::uint64_t own = local_frames[name];
				StackAnalysis       best;
				best.bounded     = true;
				best.local_bytes = own;
				best.total_bytes = own;
				best.max_chain.push_back(name + " (" + std::to_string(own) + "B)");

				// `inline` (`alwaysinline`) callees hoist their local allocas into the
				// caller's entry block, so multiple call sites sum into the caller frame
				// rather than sharing stack space sequentially.
				std::uint64_t inlined_sum = 0;
				const auto    edges_it    = call_graph.find(name);
				if (edges_it != call_graph.end())
				{
					std::uint64_t            max_non_inlined_child = 0;
					std::vector<std::string> max_child_chain;
					for (const DirectCall& edge: edges_it->second)
					{
						StackAnalysis child = self(self, edge.callee);
						if (!child.bounded)
						{
							best.bounded          = false;
							best.unbounded_reason = std::move(child.unbounded_reason);
							break;
						}
						const auto c_it = m_model.functions.find(edge.callee);
						const bool callee_inlined =
							c_it != m_model.functions.end() && c_it->second.declaration
							&& c_it->second.declaration->is_inline;
						if (callee_inlined)
						{
							for (std::uint64_t k = 0; k < edge.count; ++k)
								inlined_sum = SaturatingAdd(inlined_sum, child.local_bytes);
							const std::uint64_t child_sub =
								child.total_bytes > child.local_bytes
									? child.total_bytes - child.local_bytes
									: 0;
							if (child_sub > max_non_inlined_child)
							{
								max_non_inlined_child = child_sub;
								max_child_chain       = child.max_chain;
							}
						}
						else if (child.total_bytes > max_non_inlined_child)
						{
							max_non_inlined_child = child.total_bytes;
							max_child_chain       = child.max_chain;
						}
					}
					if (best.bounded)
					{
						const std::uint64_t effective_own = SaturatingAdd(own, inlined_sum);
						best.local_bytes = effective_own;
						best.total_bytes = SaturatingAdd(effective_own, max_non_inlined_child);
						best.max_chain.clear();
						best.max_chain.push_back(
							name + " (" + std::to_string(effective_own) + "B)"
						);
						best.max_chain.insert(
							best.max_chain.end(),
							max_child_chain.begin(),
							max_child_chain.end()
						);
					}
				}

				on_stack.erase(name);
				stack.pop_back();
				if (best.bounded)
					bounded_memo[name] = best;
				return best;
			};

			return dfs(dfs, root);
		};

		auto format_chain = [](const StackAnalysis& info) -> std::string
		{
			std::string out = "worst-case call chain: ";
			for (std::size_t i = 0; i < info.max_chain.size(); ++i)
			{
				if (i > 0)
					out += " -> ";
				out += info.max_chain[i];
			}
			out += " = " + std::to_string(info.total_bytes) + " bytes";
			return out;
		};

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Function || !declaration->function)
				continue;
			const FunctionDecl& fn    = *declaration->function;
			const auto          fn_it = m_model.functions.find(fn.name);
			if (fn_it == m_model.functions.end() || fn_it->second.is_spec || fn_it->second.is_lemma
			    || fn_it->second.is_extern)
				continue;

			const StackAnalysis result = compute_stack(fn.name);
			if (result.bounded)
				m_model.function_stack_bytes[fn.name] = result.total_bytes;

			bool reported_unbounded = false;
			if (fn.stack_limit)
			{
				if (!result.bounded)
				{
					reported_unbounded = true;
					AddError(
						fn.span,
						"function `" + fn.name + "` cannot satisfy `stack_limit "
							+ std::to_string(*fn.stack_limit) + "`: " + result.unbounded_reason,
						"remove recursion or annotate called `extern` functions with `stack_limit`"
					);
				}
				else if (result.total_bytes > *fn.stack_limit)
				{
					AddError(
						fn.span,
						"function `" + fn.name + "` exceeds `stack_limit "
							+ std::to_string(*fn.stack_limit) + "` (worst-case stack usage is "
							+ std::to_string(result.total_bytes) + " bytes)",
						format_chain(result)
					);
				}
			}

			if (m_check_options.max_stack_bytes)
			{
				if (!result.bounded && !reported_unbounded)
				{
					AddError(
						fn.span,
						"function `" + fn.name + "` cannot satisfy `--max-stack-bytes="
							+ std::to_string(*m_check_options.max_stack_bytes)
							+ "`: " + result.unbounded_reason,
						"remove recursion or annotate called `extern` functions with `stack_limit`"
					);
				}
				else if (result.bounded && result.total_bytes > *m_check_options.max_stack_bytes)
				{
					AddError(
						fn.span,
						"function `" + fn.name + "` exceeds `--max-stack-bytes="
							+ std::to_string(*m_check_options.max_stack_bytes)
							+ "` (worst-case stack usage is " + std::to_string(result.total_bytes)
							+ " bytes)",
						format_chain(result)
					);
				}
			}
		}
	}

	void TypeChecker::AddError(
		const SourceSpan&  span,
		const std::string& message,
		const std::string& detail
	)
	{
		m_model.diagnostics.push_back(
			Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::TypeChecker,
				span,
				message,
				detail,
			}
		);
	}

	const TypeChecker::Variable* TypeChecker::LookupVariable(const std::string& name) const
	{
		for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
		{
			const auto found = scope->find(name);
			if (found != scope->end())
				return &found->second;
		}
		return nullptr;
	}

	void TypeChecker::PushScope() { m_scopes.emplace_back(); }

	void TypeChecker::PopScope()
	{
		if (!m_scopes.empty())
		{
			const std::uint32_t exiting_depth = CurrentScopeDepth();
			for (FrameAccess& fa: m_frame_accesses)
				if (fa.defer_scope_depth == exiting_depth)
				{
					fa.order             = m_stmt_order;
					fa.defer_scope_depth = 0;
				}
			for (DisjointCallRecord& dc: m_disjoint_calls)
				if (dc.defer_scope_depth == exiting_depth)
				{
					dc.order             = m_stmt_order;
					dc.defer_scope_depth = 0;
				}
			// Preserve deferred origin edges at their original registration order (so
			// backward `goto`s exiting this scope before its end still observe the defer's
			// assignments) AND append a scope-exit copy at `m_stmt_order` for code after
			// the scope.
			std::vector<OriginEdge> exit_origin_edges;
			for (OriginEdge& oe: m_origin_edges)
				if (oe.defer_scope_depth == exiting_depth)
				{
					oe.defer_scope_depth = 0;
					OriginEdge at_exit   = oe;
					at_exit.order        = m_stmt_order;
					exit_origin_edges.push_back(at_exit);
				}
			m_origin_edges.insert(
				m_origin_edges.end(), exit_origin_edges.begin(), exit_origin_edges.end()
			);
			std::vector<OriginEdge> exit_slice_edges;
			for (OriginEdge& oe: m_slice_origin_edges)
				if (oe.defer_scope_depth == exiting_depth)
				{
					oe.defer_scope_depth = 0;
					OriginEdge at_exit   = oe;
					at_exit.order        = m_stmt_order;
					exit_slice_edges.push_back(at_exit);
				}
			m_slice_origin_edges.insert(
				m_slice_origin_edges.end(), exit_slice_edges.begin(), exit_slice_edges.end()
			);
			m_scopes.pop_back();
		}
	}

	void Prover::Prove(const Module& module, SemanticModel& model, const ProofOptions& options)
	{
		model.proof_checked                  = true;
		model.proof_complete                 = false;
		VerificationBuildResult verification = BuildVerificationIR(module, model);
		for (const VerificationFunction& vfn: verification.module.functions)
		{
			if (vfn.is_global_initializer || vfn.blocks.empty())
				continue;
			const std::string fn_name(verification.module.String(vfn.name));
			const auto        fit = model.functions.find(fn_name);
			if (fit == model.functions.end())
				continue;
			const std::size_t n = std::min(
				fit->second.parameters.size(),
				std::min(vfn.out_param_fields_known.size(), vfn.out_param_written_masks.size())
			);
			for (std::size_t pi = 0; pi < n; ++pi)
			{
				fit->second.parameters[pi].out_fields_known = vfn.out_param_fields_known[pi];
				fit->second.parameters[pi].out_written_field_mask =
					vfn.out_param_written_masks[pi];
			}
		}
		model.diagnostics.insert(
			model.diagnostics.end(),
			std::make_move_iterator(verification.diagnostics.begin()),
			std::make_move_iterator(verification.diagnostics.end())
		);
		for (VerificationIRIssue& issue: VerifyVerificationIR(verification.module))
			model.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Prover,
					issue.span,
					"internal verification IR invariant failed",
					std::move(issue.message),
				}
			);
		if (HasErrors(model.diagnostics))
			return;

		VerificationProofResult verification_proof =
			ProveVerificationIR(verification.module, options);
		model.proof_certificate      = std::move(verification_proof.certificate);
		model.kernel_result          = std::move(verification_proof.kernel_result);
		model.proof_function_reports = std::move(verification_proof.function_reports);
		if (options.collect_explain)
		{
			auto type_has_secret = [&](const auto& self, const Type& t) -> bool
			{
				if (t.is_secret)
					return true;
				if (t.element && self(self, *t.element))
					return true;
				if (t.kind == Type::Kind::Struct)
				{
					const auto sit = model.structs.find(t.name);
					if (sit != model.structs.end() && sit->second.contains_secret)
						return true;
				}
				if (t.kind == Type::Kind::Union)
				{
					const auto uit = model.unions.find(t.name);
					if (uit != model.unions.end() && uit->second.contains_secret)
						return true;
				}
				return false;
			};
			auto stmt_uses_secret = [&](const auto& self, const Stmt* stmt) -> bool
			{
				if (!stmt)
					return false;
				if (const auto sit = model.statement_types.find(stmt);
				    sit != model.statement_types.end()
				    && type_has_secret(type_has_secret, sit->second))
					return true;
				for (const auto& child: stmt->statements)
					if (self(self, child.get()))
						return true;
				for (const auto& arm: stmt->arms)
					if (self(self, arm.get()))
						return true;
				if (self(self, stmt->initializer.get()) || self(self, stmt->iteration.get())
				    || self(self, stmt->then_branch.get()) || self(self, stmt->else_branch.get()))
					return true;
				return false;
			};
			for (FunctionProofExplain& fn_rep: model.proof_function_reports)
			{
				if (fn_rep.uses_secret_types)
					continue;
				const auto fit = model.functions.find(fn_rep.name);
				if (fit == model.functions.end())
					continue;
				if (type_has_secret(type_has_secret, fit->second.return_type))
				{
					fn_rep.uses_secret_types = true;
					continue;
				}
				for (const ParameterSymbol& ps: fit->second.parameters)
					if (type_has_secret(type_has_secret, ps.type))
					{
						fn_rep.uses_secret_types = true;
						break;
					}
				if (!fn_rep.uses_secret_types && fit->second.declaration
				    && stmt_uses_secret(stmt_uses_secret, fit->second.declaration->body.get()))
					fn_rep.uses_secret_types = true;
			}
		}
		model.diagnostics.insert(
			model.diagnostics.end(),
			std::make_move_iterator(verification_proof.diagnostics.begin()),
			std::make_move_iterator(verification_proof.diagnostics.end())
		);
		if (!verification_proof.supported && !HasErrors(model.diagnostics))
			model.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Prover,
					module.span,
					"proof analysis could not complete",
					"the verification prover reached an unsupported effect or its fixed-point "
					"resource bound",
				}
			);
		model.proof_complete = model.type_checked && verification_proof.checked
		                    && verification_proof.supported && verification_proof.complete
		                    && !HasErrors(model.diagnostics);
	}

}  // namespace Rhenium
