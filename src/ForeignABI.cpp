#include "ForeignABI.h"

#include <algorithm>
#include <array>
#include <cctype>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr std::string_view kForeignKeywords[] = {
			"_Alignas",
			"_Alignof",
			"_Atomic",
			"_BitInt",
			"_Bool",
			"_Complex",
			"_Decimal128",
			"_Decimal32",
			"_Decimal64",
			"_Generic",
			"_Imaginary",
			"_Noreturn",
			"_Pragma",
			"_Static_assert",
			"_Thread_local",
			"INT8_C",
			"INT8_MAX",
			"INT8_MIN",
			"INT16_C",
			"INT16_MAX",
			"INT16_MIN",
			"INT32_C",
			"INT32_MAX",
			"INT32_MIN",
			"INT64_C",
			"INT64_MAX",
			"INT64_MIN",
			"INTMAX_C",
			"INTMAX_MAX",
			"INTMAX_MIN",
			"INTPTR_MAX",
			"INTPTR_MIN",
			"NULL",
			"PTRDIFF_MAX",
			"PTRDIFF_MIN",
			"SIG_ATOMIC_MAX",
			"SIG_ATOMIC_MIN",
			"SIZE_MAX",
			"UINT8_C",
			"UINT8_MAX",
			"UINT16_C",
			"UINT16_MAX",
			"UINT32_C",
			"UINT32_MAX",
			"UINT64_C",
			"UINT64_MAX",
			"UINTMAX_C",
			"UINTMAX_MAX",
			"UINTPTR_MAX",
			"WCHAR_MAX",
			"WCHAR_MIN",
			"WINT_MAX",
			"WINT_MIN",
			"alignas",
			"alignof",
			"and",
			"and_eq",
			"asm",
			"auto",
			"bitand",
			"bitor",
			"bool",
			"break",
			"case",
			"catch",
			"char",
			"char8_t",
			"char16_t",
			"char32_t",
			"class",
			"compl",
			"concept",
			"const",
			"consteval",
			"constexpr",
			"constinit",
			"const_cast",
			"continue",
			"co_await",
			"co_return",
			"co_yield",
			"decltype",
			"default",
			"delete",
			"do",
			"double",
			"dynamic_cast",
			"else",
			"enum",
			"explicit",
			"export",
			"extern",
			"false",
			"float",
			"for",
			"friend",
			"goto",
			"if",
			"import",
			"inline",
			"int",
			"int8_t",
			"int16_t",
			"int32_t",
			"int64_t",
			"int_fast8_t",
			"int_fast16_t",
			"int_fast32_t",
			"int_fast64_t",
			"int_least8_t",
			"int_least16_t",
			"int_least32_t",
			"int_least64_t",
			"intmax_t",
			"intptr_t",
			"long",
			"max_align_t",
			"mutable",
			"namespace",
			"module",
			"new",
			"noexcept",
			"not",
			"not_eq",
			"nullptr",
			"offsetof",
			"operator",
			"or",
			"or_eq",
			"private",
			"protected",
			"ptrdiff_t",
			"public",
			"register",
			"reinterpret_cast",
			"requires",
			"restrict",
			"return",
			"short",
			"signed",
			"size_t",
			"sizeof",
			"static",
			"static_assert",
			"static_cast",
			"struct",
			"switch",
			"template",
			"this",
			"thread_local",
			"throw",
			"true",
			"try",
			"typedef",
			"typeid",
			"typename",
			"uint8_t",
			"uint16_t",
			"uint32_t",
			"uint64_t",
			"uint_fast8_t",
			"uint_fast16_t",
			"uint_fast32_t",
			"uint_fast64_t",
			"uint_least8_t",
			"uint_least16_t",
			"uint_least32_t",
			"uint_least64_t",
			"uintmax_t",
			"uintptr_t",
			"union",
			"unsigned",
			"using",
			"virtual",
			"void",
			"volatile",
			"wchar_t",
			"typeof",
			"typeof_unqual",
			"while",
			"xor",
			"xor_eq",
		};

		struct ModuleParts
		{
			std::array<std::string_view, 32> values{};
			std::size_t                      size = 0;
		};

		ModuleParts SplitModule(std::string_view module)
		{
			ModuleParts result;
			std::size_t begin = 0;
			while (begin < module.size() && result.size < result.values.size())
			{
				const std::size_t dot = module.find('.', begin);
				const std::size_t end = dot == std::string_view::npos ? module.size() : dot;
				if (end != begin)
					result.values[result.size++] = module.substr(begin, end - begin);
				if (dot == std::string_view::npos)
					break;
				begin = dot + 1;
			}
			return result;
		}

		void AppendLengthName(std::string& output, std::string_view name)
		{
			char       buffer[32];
			const auto converted = std::to_chars(std::begin(buffer), std::end(buffer), name.size());
			output.append(buffer, converted.ptr);
			output.append(name);
		}

		bool MatchesDarwinOsSegment(std::string_view seg)
		{
			auto has_prefix_and_ver = [](std::string_view s, std::string_view prefix)
			{
				if (s.size() < prefix.size() || s.rfind(prefix, 0) != 0)
					return false;
				for (std::size_t i = prefix.size(); i < s.size(); ++i)
				{
					const unsigned char c = static_cast<unsigned char>(s[i]);
					if (!std::isdigit(c) && c != '.')
						return false;
				}
				return true;
			};
			return has_prefix_and_ver(seg, "darwin") || has_prefix_and_ver(seg, "macos")
			    || has_prefix_and_ver(seg, "macosx") || has_prefix_and_ver(seg, "ios")
			    || has_prefix_and_ver(seg, "tvos") || has_prefix_and_ver(seg, "watchos")
			    || has_prefix_and_ver(seg, "xros") || has_prefix_and_ver(seg, "visionos");
		}

		bool IsDarwinLp64Target(std::string_view triple)
		{
			const std::size_t semi = triple.find(';');
			if (semi != std::string_view::npos)
				triple = triple.substr(0, semi);
			std::vector<std::string> parts;
			std::size_t              pos = 0;
			while (pos <= triple.size())
			{
				const std::size_t dash = triple.find('-', pos);
				std::string       seg(
                    dash == std::string_view::npos ? triple.substr(pos)
                                                   : triple.substr(pos, dash - pos)
                );
				for (char& ch: seg)
					ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
				parts.push_back(std::move(seg));
				if (dash == std::string_view::npos)
					break;
				pos = dash + 1;
			}
			// OS sits in slot 1 (ARCH-OS[-ENV]) or slot 2 (ARCH-VENDOR-OS[-ENV]); vendor
			// `"apple"` alone with non-Darwin OS (`aarch64-apple-linux-gnu`) is NOT Darwin LP64.
			return (parts.size() >= 2u && MatchesDarwinOsSegment(parts[1]))
			    || (parts.size() >= 3u && MatchesDarwinOsSegment(parts[2]));
		}

		char IntegerEncoding(const Type& type, bool darwin_lp64)
		{
			// On both Linux LP64 and Darwin LP64: size_t is unsigned long ('m') and
			// ptrdiff_t is long ('l'). However, on Darwin LP64 (arm64/x86_64-apple-darwin),
			// int64_t / uint64_t are `long long` ('x' / 'y'), distinct from `long` ('l' / 'm').
			if (type.name == "usize")
				return 'm';
			if (type.name == "isize")
				return 'l';
			if (type.bit_width == 8)
				return type.is_signed ? 'a' : 'h';
			if (type.bit_width == 16)
				return type.is_signed ? 's' : 't';
			if (type.bit_width == 32)
				return type.is_signed ? 'i' : 'j';
			if (darwin_lp64)
				return type.is_signed ? 'x' : 'y';
			return type.is_signed ? 'l' : 'm';
		}

		enum class SubstitutionKind : std::uint8_t
		{
			Namespace,
			Enum,
			Qualified,
			Pointer,
		};

		std::string UpperMacroComponent(std::string_view text)
		{
			std::string out;
			out.reserve(text.size());
			for (char ch: text)
			{
				if (ch == '.')
					out.push_back('_');
				else
					out.push_back(static_cast<char>(std::toupper(static_cast<unsigned char>(ch))));
			}
			return out;
		}

		bool IsValidModuleIdentifierPath(std::string_view path)
		{
			if (path.empty())
				return false;
			std::size_t begin = 0;
			while (begin <= path.size())
			{
				const std::size_t      dot = path.find('.', begin);
				const std::string_view seg =
					dot == std::string_view::npos ? path.substr(begin)
					                              : path.substr(begin, dot - begin);
				if (seg.empty()
				    || (std::isalpha(static_cast<unsigned char>(seg.front())) == 0
				        && seg.front() != '_'))
					return false;
				for (char ch: seg.substr(1))
					if (std::isalnum(static_cast<unsigned char>(ch)) == 0 && ch != '_')
						return false;
				if (dot == std::string_view::npos)
					break;
				begin = dot + 1;
			}
			return true;
		}

		bool ForeignTypesEqual(
			const Type&          a,
			const Type&          b,
			bool                 darwin_lp64,
			const SemanticModel* semantics,
			std::string_view     context_module
		)
		{
			if (a.kind != b.kind)
				return false;
			switch (a.kind)
			{
				case Type::Kind::Void:
				case Type::Kind::Bool: return true;
				case Type::Kind::Integer:
					return IntegerEncoding(a, darwin_lp64) == IntegerEncoding(b, darwin_lp64);
				case Type::Kind::Float: return a.bit_width == b.bit_width;
				case Type::Kind::Enum: return a.name == b.name;
				case Type::Kind::Struct:
					return ForeignStructName(a.name, semantics, context_module)
					    == ForeignStructName(b.name, semantics, context_module);
				case Type::Kind::Pointer:
					if (a.is_const != b.is_const)
						return false;
					if (!a.element || !b.element)
						return a.element == b.element;
					return ForeignTypesEqual(
						*a.element, *b.element, darwin_lp64, semantics, context_module
					);
				default: return a == b;
			}
		}

		struct Substitution
		{
			SubstitutionKind     kind            = SubstitutionKind::Namespace;
			std::size_t          namespace_depth = 0;
			const Type*          type            = nullptr;
			bool                 pointee_const   = false;
			bool                 darwin_lp64     = false;
			const SemanticModel* semantics       = nullptr;
			std::string_view     context_module  = {};

			bool operator==(const Substitution& other) const
			{
				if (kind != other.kind || namespace_depth != other.namespace_depth
				    || pointee_const != other.pointee_const)
					return false;
				if (type == nullptr || other.type == nullptr)
					return type == other.type;
				return ForeignTypesEqual(
					*type, *other.type, darwin_lp64, semantics, context_module
				);
			}
		};

		class ItaniumMangler
		{
		public:
			ItaniumMangler(
				std::string_view     module_name,
				std::string_view     function_name,
				bool                 darwin_lp64 = false,
				const SemanticModel* semantics   = nullptr
			)
				: m_module_name(module_name)
				, m_parts(SplitModule(module_name))
				, m_darwin_lp64(darwin_lp64)
				, m_semantics(semantics)
			{
				m_output.reserve(module_name.size() + function_name.size() + 48);
				m_output = "_Z";
				if (m_parts.size == 0)
					AppendLengthName(m_output, function_name);
				else
				{
					m_output += 'N';
					for (std::size_t index = 0; index < m_parts.size; ++index)
					{
						AppendLengthName(m_output, m_parts.values[index]);
						AddSubstitution(
							Substitution{
								SubstitutionKind::Namespace,
								index + 1,
								nullptr,
								false,
								m_darwin_lp64,
								m_semantics,
								m_module_name,
							}
						);
					}
					AppendLengthName(m_output, function_name);
					m_output += 'E';
				}
			}

			void Parameter(const Type& type) { EncodeType(type); }

			void PointerParameter(const Type& pointee, bool pointee_const)
			{
				EncodePointer(pointee, pointee_const);
			}

			std::string Finish(bool has_parameters)
			{
				if (!has_parameters)
					m_output += 'v';
				return std::move(m_output);
			}

		private:
			void AppendSubstitution(std::size_t index)
			{
				if (index == 0)
				{
					m_output += "S_";
					return;
				}
				m_output += 'S';
				char        digits[32];
				std::size_t count = 0;
				std::size_t value = index - 1;
				do
				{
					const std::size_t digit = value % 36;
					digits[count++]         = static_cast<char>(
                        digit < 10 ? static_cast<unsigned>('0') + digit
                                   : static_cast<unsigned>('A') + digit - 10
					);
					value /= 36;
				}
				while (value != 0);
				while (count != 0)
					m_output += digits[--count];
				m_output += '_';
			}

			bool EmitSubstitution(const Substitution& key)
			{
				for (std::size_t index = 0; index < m_substitutions.size(); ++index)
					if (m_substitutions[index] == key)
					{
						AppendSubstitution(index);
						return true;
					}
				return false;
			}

			void AddSubstitution(const Substitution& key) { m_substitutions.push_back(key); }

			void EncodeEnum(const Type& type)
			{
				const Substitution key{
					SubstitutionKind::Enum,
					0,
					&type,
					false,
					m_darwin_lp64,
					m_semantics,
					m_module_name,
				};
				if (EmitSubstitution(key))
					return;
				const std::string encoded_name =
					type.kind == Type::Kind::Struct
						? ForeignStructName(type.name, m_semantics, m_module_name)
						: type.name;
				if (m_parts.size == 0)
					AppendLengthName(m_output, encoded_name);
				else
				{
					m_output += 'N';
					if (!EmitSubstitution(
							Substitution{
								SubstitutionKind::Namespace,
								m_parts.size,
								nullptr,
								false,
								m_darwin_lp64,
								m_semantics,
								m_module_name,
							}
						))
						for (std::size_t index = 0; index < m_parts.size; ++index)
							AppendLengthName(m_output, m_parts.values[index]);
					AppendLengthName(m_output, encoded_name);
					m_output += 'E';
				}
				AddSubstitution(key);
			}

			void EncodeQualified(const Type& type)
			{
				const Substitution key{
					SubstitutionKind::Qualified,
					0,
					&type,
					false,
					m_darwin_lp64,
					m_semantics,
					m_module_name,
				};
				if (EmitSubstitution(key))
					return;
				m_output += 'K';
				EncodeType(type);
				AddSubstitution(key);
			}

			void EncodePointer(const Type& pointee, bool pointee_const)
			{
				const Substitution key{
					SubstitutionKind::Pointer,
					0,
					&pointee,
					pointee_const,
					m_darwin_lp64,
					m_semantics,
					m_module_name,
				};
				if (EmitSubstitution(key))
					return;
				m_output += 'P';
				if (pointee_const)
					EncodeQualified(pointee);
				else
					EncodeType(pointee);
				AddSubstitution(key);
			}

			void EncodeType(const Type& type)
			{
				switch (type.kind)
				{
					case Type::Kind::Void: m_output += 'v'; break;
					case Type::Kind::Bool: m_output += 'b'; break;
					case Type::Kind::Integer:
						m_output += IntegerEncoding(type, m_darwin_lp64);
						break;
					case Type::Kind::Float:
						m_output += type.bit_width == 32 ? 'f' : type.bit_width == 64 ? 'd' : 'g';
						break;
					case Type::Kind::Enum: EncodeEnum(type); break;
					case Type::Kind::Struct: EncodeEnum(type); break;
					case Type::Kind::Pointer:
						if (type.element)
							EncodePointer(*type.element, type.is_const);
						break;
					default: break;
				}
			}

			std::string               m_output;
			std::string_view          m_module_name;
			ModuleParts               m_parts;
			bool                      m_darwin_lp64 = false;
			const SemanticModel*      m_semantics   = nullptr;
			std::vector<Substitution> m_substitutions;
		};

		std::string RenderDeclarator(
			const Type&                            type,
			bool                                   qual_const,
			std::string                            declarator,
			bool                                   cxx,
			const std::unordered_set<std::string>* elaborate_structs = nullptr,
			const SemanticModel*                   semantics         = nullptr
		)
		{
			if (type.kind == Type::Kind::Pointer)
			{
				std::string next = qual_const ? "* const" : "*";
				if (!declarator.empty())
				{
					if (declarator.front() == '*')
						next += declarator;
					else
						next += " " + declarator;
				}
				if (type.element)
					return RenderDeclarator(
						*type.element,
						type.is_const,
						std::move(next),
						cxx,
						elaborate_structs,
						semantics
					);
				return std::string(type.is_const ? "const void" : "void") + next;
			}
			if (type.kind == Type::Kind::Array && type.element)
			{
				std::string next = declarator + "[" + std::to_string(type.array_length) + "]";
				return RenderDeclarator(
					*type.element,
					qual_const,
					std::move(next),
					cxx,
					elaborate_structs,
					semantics
				);
			}
			std::string base;
			switch (type.kind)
			{
				case Type::Kind::Void: base = "void"; break;
				case Type::Kind::Bool: base = "bool"; break;
				case Type::Kind::Integer:
					if (type.name == "usize")
						base = "size_t";
					else if (type.name == "isize")
						base = "ptrdiff_t";
					else if (type.bit_width == 8)
						base = type.is_signed ? "int8_t" : "uint8_t";
					else if (type.bit_width == 16)
						base = type.is_signed ? "int16_t" : "uint16_t";
					else if (type.bit_width == 32)
						base = type.is_signed ? "int32_t" : "uint32_t";
					else
						base = type.is_signed ? "int64_t" : "uint64_t";
					break;
				case Type::Kind::Float:
					if (type.bit_width == 32)
						base = "float";
					else if (type.bit_width == 64)
						base = "double";
					else
						base = "__float128";
					break;
				case Type::Kind::Enum:
					if (cxx)
						base = type.name;
					else if (type.element)
						return RenderDeclarator(
							*type.element,
							qual_const,
							std::move(declarator),
							false,
							elaborate_structs,
							semantics
						);
					else
						base = "uint32_t";
					break;
				case Type::Kind::Struct:
					{
						const std::string cname = ForeignStructName(type.name, semantics);
						if (elaborate_structs && elaborate_structs->count(cname) != 0)
							base = "struct " + cname;
						else
							base = cname;
						break;
					}
				default: base = "void"; break;
			}
			if (qual_const)
				base = "const " + base;
			if (declarator.empty())
				return base;
			if (declarator.front() == '*')
				return base + declarator;
			return base + " " + declarator;
		}

		std::string RenderType(
			const Type&          type,
			bool                 cxx,
			const SemanticModel* semantics = nullptr
		)
		{
			return RenderDeclarator(type, false, {}, cxx, nullptr, semantics);
		}

		bool NameCollidesWithType(const SemanticModel& semantics, std::string_view candidate)
		{
			const std::string key(candidate);
			if (semantics.structs.count(key) != 0 || semantics.enums.count(key) != 0)
				return true;
			for (const auto& [sname, ssym]: semantics.structs)
			{
				(void)ssym;
				if (ForeignStructName(sname, &semantics) == candidate)
					return true;
			}
			return false;
		}

		bool HasParameterName(
			const FunctionSymbol& function,
			std::string_view      candidate,
			std::size_t           except
		)
		{
			for (std::size_t index = 0; index < function.parameters.size(); ++index)
				if (index != except && IsForeignIdentifier(function.parameters[index].name)
				    && function.parameters[index].name == candidate)
					return true;
			return false;
		}

		std::string ParameterName(
			const FunctionSymbol& function,
			std::size_t           index,
			const SemanticModel&  semantics
		)
		{
			const ParameterSymbol& parameter = function.parameters[index];
			if (IsForeignIdentifier(parameter.name)
			    && !NameCollidesWithType(semantics, parameter.name))
				return parameter.name;
			std::string candidate = "argument_" + std::to_string(index);
			while (HasParameterName(function, candidate, index)
			       || NameCollidesWithType(semantics, candidate))
				candidate += "_abi";
			return candidate;
		}

		std::string SliceLengthName(
			const FunctionSymbol& function,
			std::size_t           index,
			std::string_view      parameter_name,
			const SemanticModel&  semantics
		)
		{
			std::string candidate = std::string(parameter_name) + "_len";
			bool        collision = NameCollidesWithType(semantics, candidate);
			for (std::size_t other = 0; other < function.parameters.size(); ++other)
				if (ParameterName(function, other, semantics) == candidate)
					collision = true;
			if (!collision)
				return candidate;
			candidate = std::string(parameter_name) + "_length_" + std::to_string(index);
			for (;;)
			{
				collision = NameCollidesWithType(semantics, candidate);
				for (std::size_t other = 0; other < function.parameters.size(); ++other)
					if (ParameterName(function, other, semantics) == candidate)
						collision = true;
				if (!collision)
					return candidate;
				candidate += "_abi";
			}
		}

		bool ContainsEnum(
			const Type&                      type,
			const SemanticModel&             semantics,
			std::string_view                 name,
			std::unordered_set<std::string>& seen_structs
		)
		{
			if (type.kind == Type::Kind::Enum && type.name == name)
				return true;
			if (type.kind == Type::Kind::Struct && seen_structs.insert(type.name).second)
			{
				const auto found = semantics.structs.find(type.name);
				if (found != semantics.structs.end())
					for (const StructFieldSymbol& field: found->second.fields)
						if (ContainsEnum(field.type, semantics, name, seen_structs))
							return true;
			}
			return type.element && ContainsEnum(*type.element, semantics, name, seen_structs);
		}

		void DiscoverAllReachableStructs(
			const Type&                      type,
			const SemanticModel&             semantics,
			std::vector<std::string>&        discovered,
			std::unordered_set<std::string>& seen
		)
		{
			if (type.kind == Type::Kind::Struct)
			{
				if (!seen.insert(type.name).second)
					return;
				discovered.push_back(type.name);
				const auto found = semantics.structs.find(type.name);
				if (found != semantics.structs.end())
					for (const StructFieldSymbol& field: found->second.fields)
						DiscoverAllReachableStructs(field.type, semantics, discovered, seen);
				return;
			}
			if (type.element)
				DiscoverAllReachableStructs(*type.element, semantics, discovered, seen);
		}

		void CollectByValueStructDeps(
			const Type&                      type,
			std::vector<std::string>&        deps
		)
		{
			if (type.kind == Type::Kind::Struct)
			{
				deps.push_back(type.name);
				return;
			}
			if (type.kind == Type::Kind::Array && type.element)
				CollectByValueStructDeps(*type.element, deps);
		}

		void EmitStructTopoOrder(
			const std::string&               name,
			const SemanticModel&             semantics,
			std::vector<std::string>&        order,
			std::unordered_set<std::string>& visited
		)
		{
			if (!visited.insert(name).second)
				return;
			const auto found = semantics.structs.find(name);
			if (found != semantics.structs.end())
			{
				std::vector<std::string> by_value_deps;
				for (const StructFieldSymbol& field: found->second.fields)
					CollectByValueStructDeps(field.type, by_value_deps);
				for (const std::string& dep: by_value_deps)
					EmitStructTopoOrder(dep, semantics, order, visited);
			}
			order.push_back(name);
		}

		std::string RenderFieldDeclaration(
			const StructFieldSymbol&               field,
			bool                                   cxx,
			const std::unordered_set<std::string>& elaborate_structs,
			const SemanticModel&                   semantics
		)
		{
			return RenderDeclarator(
				       field.type, false, field.name, cxx, &elaborate_structs, &semantics
			       )
			     + ";";
		}

		bool TypeReferencesStructViaPointer(
			const Type&          type,
			const std::string&   target_c_name,
			bool                 behind_pointer,
			const SemanticModel& semantics
		)
		{
			if (type.kind == Type::Kind::Struct)
				return behind_pointer && ForeignStructName(type.name, &semantics) == target_c_name;
			if (type.kind == Type::Kind::Pointer && type.element)
				return TypeReferencesStructViaPointer(
					*type.element, target_c_name, true, semantics
				);
			if (type.element)
				return TypeReferencesStructViaPointer(
					*type.element, target_c_name, behind_pointer, semantics
				);
			return false;
		}

		void AppendStructDefinitions(
			std::string&                     output,
			const SemanticModel&             semantics,
			ExportLinkage                    linkage,
			bool                             cxx,
			std::unordered_set<std::string>* already_emitted = nullptr
		)
		{
			std::vector<std::string>        discovered;
			std::unordered_set<std::string> seen;
			for (const auto& [function_name, function]: semantics.functions)
			{
				(void)function_name;
				if (function.is_imported || function.export_linkage != linkage)
					continue;
				DiscoverAllReachableStructs(function.return_type, semantics, discovered, seen);
				for (const ParameterSymbol& parameter: function.parameters)
					DiscoverAllReachableStructs(parameter.type, semantics, discovered, seen);
			}
			// Sort definitions strictly by by-value dependencies (never following pointer
			// back-edges) so `struct A { B* b; } struct B { A a; }` always defines A before B.
			std::vector<std::string>        order;
			std::unordered_set<std::string> sorted_seen;
			for (const std::string& name: discovered)
				EmitStructTopoOrder(name, semantics, order, sorted_seen);
			// Deduplicate by rendered foreign C/C++ struct name (e.g. same module imported
			// under two aliases).
			std::vector<std::string>        dedup_order;
			std::unordered_set<std::string> dedup_c_names;
			for (const std::string& name: order)
			{
				const std::string cname = ForeignStructName(name, &semantics);
				if (dedup_c_names.insert(cname).second)
					dedup_order.push_back(name);
			}
			order = std::move(dedup_order);

			// Emit forward declarations for structs that are referenced through pointers
			// before (or within) their own definition (e.g. `struct Node { Node* next; }`).
			std::unordered_set<std::string> defined_so_far;
			if (already_emitted)
				defined_so_far = *already_emitted;
			std::vector<std::pair<std::string, bool>> forward_needed;
			std::unordered_set<std::string>           forward_seen;
			for (const std::string& struct_name: order)
			{
				const std::string cname = ForeignStructName(struct_name, &semantics);
				if (already_emitted && already_emitted->count(cname) != 0)
					continue;
				const auto found = semantics.structs.find(struct_name);
				if (found == semantics.structs.end())
					continue;
				for (const StructFieldSymbol& field: found->second.fields)
				{
					for (const std::string& cand: order)
					{
						const std::string cand_cname = ForeignStructName(cand, &semantics);
						if (defined_so_far.count(cand_cname) != 0
						    || forward_seen.count(cand_cname) != 0)
							continue;
						if (TypeReferencesStructViaPointer(field.type, cand_cname, false, semantics))
						{
							const auto cand_it = semantics.structs.find(cand);
							const bool cand_imported =
								cand_it != semantics.structs.end() && cand_it->second.is_imported;
							forward_seen.insert(cand_cname);
							forward_needed.emplace_back(cand_cname, cand_imported);
						}
					}
				}
				defined_so_far.insert(cname);
			}
			for (const auto& [fwd, is_imp]: forward_needed)
			{
				if (cxx)
					output += "struct " + fwd + ";\n";
				else if (is_imp)
				{
					const std::string guard = "RHN_STRUCT_FWD_" + fwd;
					output += "#ifndef " + guard + "\n#define " + guard + "\n";
					output += "typedef struct " + fwd + " " + fwd + ";\n";
					output += "#endif\n";
				}
				else
					output += "typedef struct " + fwd + " " + fwd + ";\n";
			}
			if (!forward_needed.empty())
				output += "\n";
			std::unordered_set<std::string> all_c_struct_names;
			for (const auto& [sname, ssym]: semantics.structs)
			{
				(void)ssym;
				all_c_struct_names.insert(ForeignStructName(sname, &semantics));
			}
			for (const std::string& struct_name: order)
			{
				const std::string cname = ForeignStructName(struct_name, &semantics);
				if (already_emitted && !already_emitted->insert(cname).second)
					continue;
				const auto found = semantics.structs.find(struct_name);
				if (found == semantics.structs.end())
					continue;
				// If a field has the same name as a struct type, use elaborated `struct T`
				// in this record so earlier field names never hide a later field's type in C++.
				std::unordered_set<std::string> shadowed_structs;
				for (const StructFieldSymbol& field: found->second.fields)
					if (all_c_struct_names.count(field.name) != 0)
						shadowed_structs.insert(field.name);
				const bool already_typedefd = !cxx && forward_seen.count(cname) != 0;
				const bool guard_imported   = !cxx && found->second.is_imported;
				std::string guard_macro;
				if (guard_imported)
				{
					guard_macro = "RHN_STRUCT_DEFINED_" + cname;
					output += "#ifndef " + guard_macro + "\n#define " + guard_macro + "\n";
				}
				if (cxx || already_typedefd)
					output += "struct " + cname + " {\n";
				else
					output += "typedef struct " + cname + " {\n";
				for (const StructFieldSymbol& field: found->second.fields)
					output += "    "
					        + RenderFieldDeclaration(field, cxx, shadowed_structs, semantics)
					        + "\n";
				if (cxx || already_typedefd)
					output += "};\n";
				else
					output += "} " + cname + ";\n";
				if (guard_imported)
					output += "#endif\n";
				output += "\n";
			}
		}

		bool CxxExportUsesEnum(const SemanticModel& semantics, std::string_view name)
		{
			for (const auto& [function_name, function]: semantics.functions)
			{
				(void)function_name;
				if (function.export_linkage != ExportLinkage::Cxx)
					continue;
				std::unordered_set<std::string> seen;
				if (ContainsEnum(function.return_type, semantics, name, seen))
					return true;
				for (const ParameterSymbol& parameter: function.parameters)
					if (ContainsEnum(parameter.type, semantics, name, seen))
						return true;
			}
			return false;
		}

		void AppendDeclaration(
			std::string&          output,
			const FunctionSymbol& function,
			const SemanticModel&  semantics,
			bool                  cxx
		)
		{
			output += RenderType(function.return_type, cxx, &semantics) + " " + function.name + "(";
			bool first = true;
			for (std::size_t index = 0; index < function.parameters.size(); ++index)
			{
				const ParameterSymbol& parameter = function.parameters[index];
				const std::string      name      = ParameterName(function, index, semantics);
				auto append_decl = [&](const std::string& decl)
				{
					if (!first)
						output += ", ";
					output += decl;
					first   = false;
				};
				if (parameter.out)
				{
					Type ptr = Type::Pointer(parameter.type, false);
					append_decl(RenderDeclarator(ptr, false, name, cxx, nullptr, &semantics));
				}
				else if (parameter.is_const && parameter.type.kind == Type::Kind::Struct)
				{
					Type ptr = Type::Pointer(parameter.type, true);
					append_decl(RenderDeclarator(ptr, false, name, cxx, nullptr, &semantics));
				}
				else if (parameter.type.kind == Type::Kind::Slice && parameter.type.element)
				{
					Type ptr = Type::Pointer(*parameter.type.element, parameter.type.is_const);
					append_decl(RenderDeclarator(ptr, false, name, cxx, nullptr, &semantics));
					append_decl("size_t " + SliceLengthName(function, index, name, semantics));
				}
				else
					append_decl(
						RenderDeclarator(parameter.type, false, name, cxx, nullptr, &semantics)
					);
			}
			if (first)
				output += "void";
			output += ");\n";
		}

		std::string CheckedOutResultName(
			const FunctionSymbol& function,
			const SemanticModel&  semantics
		)
		{
			auto collides = [&](const std::string& candidate) -> bool
			{
				if (NameCollidesWithType(semantics, candidate))
					return true;
				for (std::size_t index = 0; index < function.parameters.size(); ++index)
				{
					const std::string pname = ParameterName(function, index, semantics);
					if (pname == candidate)
						return true;
					const ParameterSymbol& param = function.parameters[index];
					if (!param.out && param.type.kind == Type::Kind::Slice && param.type.element)
						if (SliceLengthName(function, index, pname, semantics) == candidate)
							return true;
				}
				return false;
			};
			if (!collides("out_result"))
				return "out_result";
			for (std::size_t suffix = 0;; ++suffix)
			{
				const std::string candidate = "out_result_" + std::to_string(suffix);
				if (!collides(candidate))
					return candidate;
			}
		}

		void AppendCheckedDeclaration(
			std::string&          output,
			const FunctionSymbol& function,
			const SemanticModel&  semantics
		)
		{
			output += "rhenium_checked_status_t " + function.name + "_checked(";
			bool first = true;
			for (std::size_t index = 0; index < function.parameters.size(); ++index)
			{
				const ParameterSymbol& parameter = function.parameters[index];
				const std::string      name      = ParameterName(function, index, semantics);
				auto                   append_decl = [&](const std::string& decl)
				{
					if (!first)
						output += ", ";
					output += decl;
					first   = false;
				};
				if (parameter.out)
				{
					Type ptr = Type::Pointer(parameter.type, false);
					append_decl(RenderDeclarator(ptr, false, name, false, nullptr, &semantics));
				}
				else if (parameter.is_const && parameter.type.kind == Type::Kind::Struct)
				{
					Type ptr = Type::Pointer(parameter.type, true);
					append_decl(RenderDeclarator(ptr, false, name, false, nullptr, &semantics));
				}
				else if (parameter.type.kind == Type::Kind::Slice && parameter.type.element)
				{
					Type ptr = Type::Pointer(*parameter.type.element, parameter.type.is_const);
					append_decl(RenderDeclarator(ptr, false, name, false, nullptr, &semantics));
					append_decl("size_t " + SliceLengthName(function, index, name, semantics));
				}
				else
					append_decl(
						RenderDeclarator(parameter.type, false, name, false, nullptr, &semantics)
					);
			}
			if (function.return_type.kind != Type::Kind::Void)
			{
				if (!first)
					output += ", ";
				Type out_ptr = Type::Pointer(function.return_type, false);
				output += RenderDeclarator(
					out_ptr,
					false,
					CheckedOutResultName(function, semantics),
					false,
					nullptr,
					&semantics
				);
				first = false;
			}
			if (first)
				output += "void";
			output += ");\n";
		}

		void OpenNamespaces(std::string& output, const ModuleParts& parts)
		{
			for (std::size_t index = 0; index < parts.size; ++index)
				output += "namespace " + std::string(parts.values[index]) + " {\n";
		}

		void CloseNamespaces(std::string& output, const ModuleParts& parts)
		{
			for (std::size_t index = parts.size; index != 0; --index)
				output += "}  // namespace " + std::string(parts.values[index - 1]) + "\n";
		}

		bool IsForeignABITypeImpl(
			const Type&                      type,
			bool                             allow_void,
			bool                             allow_slice,
			bool                             behind_pointer,
			bool                             allow_array,
			ExportLinkage                    linkage,
			const SemanticModel*             semantics,
			std::string&                     reason,
			std::size_t                      depth,
			std::unordered_set<std::string>& visited_structs
		)
		{
			if (depth > 64)
			{
				reason = "foreign pointer/type nesting exceeds 64 levels";
				return false;
			}
			switch (type.kind)
			{
				case Type::Kind::Void:
					if (allow_void)
						return true;
					reason = "void is only valid as a foreign function result";
					return false;
				case Type::Kind::Bool: return true;
				case Type::Kind::Integer:
					if (type.bit_width == 8 || type.bit_width == 16 || type.bit_width == 32
					    || type.bit_width == 64)
						return true;
					reason = "foreign ABIs support only 8-, 16-, 32-, and 64-bit integer widths";
					return false;
				case Type::Kind::Float:
					if (type.bit_width == 32 || type.bit_width == 64 || type.bit_width == 128)
						return true;
					reason = "float16 does not yet have a portable GCC C/C++ declaration ABI";
					return false;
				case Type::Kind::Vector:
				case Type::Kind::VectorMask:
					reason = "SIMD vector and mask types cannot cross C/C++ ABI boundaries "
					         "directly; pass slices or arrays instead";
					return false;
				case Type::Kind::Enum:
					if (linkage == ExportLinkage::Cxx)
					{
						if (!IsForeignIdentifier(type.name))
						{
							reason = "enum `" + type.name + "` is not a valid C++ type name";
							return false;
						}
						if (semantics != nullptr)
						{
							const auto eit = semantics->enums.find(type.name);
							if (eit == semantics->enums.end() || eit->second.is_imported
							    || !eit->second.declaration)
							{
								reason = "imported or undeclared enum `" + type.name
								       + "` cannot be exported directly in a C++ header";
								return false;
							}
							for (const EnumCase& item: eit->second.declaration->cases)
								if (!IsForeignIdentifier(item.name))
								{
									reason = "enum case `" + item.name
									       + "` is not a valid C++ enumerator name";
									return false;
								}
						}
					}
					return type.element
					    && IsForeignABITypeImpl(
							*type.element,
							false,
							false,
							true,
							false,
							linkage,
							semantics,
							reason,
							depth + 1,
							visited_structs
						);
				case Type::Kind::Array:
					if (!allow_array || !type.element)
					{
						reason = "arrays are only supported inside exported structs";
						return false;
					}
					if (type.array_length == 0)
					{
						reason = "zero-length arrays are not portable in C11/C++20 headers";
						return false;
					}
					return IsForeignABITypeImpl(
						*type.element,
						false,
						false,
						true,
						true,
						linkage,
						semantics,
						reason,
						depth + 1,
						visited_structs
					);
				case Type::Kind::Struct:
					if (!behind_pointer)
					{
						reason = "exported structs must be passed via slice, `out`, `const` "
						         "parameter, or pointer";
						return false;
					}
					if (semantics != nullptr)
					{
						const auto found = semantics->structs.find(type.name);
						if (found == semantics->structs.end() || !found->second.layout_valid)
						{
							reason = "struct `" + type.name + "` has no valid layout";
							return false;
						}
						if (found->second.is_imported)
						{
							const std::string base_name =
								found->second.declaration && !found->second.declaration->name.empty()
									? found->second.declaration->name
									: std::string{};
							if (!IsValidModuleIdentifierPath(found->second.origin_module)
							    || !IsForeignIdentifier(base_name)
							    || !IsForeignIdentifier(ForeignStructName(type.name, semantics)))
							{
								reason = "imported struct `" + type.name
								       + "` has no valid C/C++ foreign identifier";
								return false;
							}
						}
						else if (!IsForeignIdentifier(type.name))
						{
							reason = "struct `" + type.name + "` is not a valid C/C++ identifier";
							return false;
						}
						if (found->second.is_consume)
						{
							reason = "linear `consume` struct `" + type.name
							       + "` has no supported foreign ABI representation";
							return false;
						}
						if (!visited_structs.insert(type.name).second)
							return true;
						for (const StructFieldSymbol& field: found->second.fields)
						{
							if (!IsForeignIdentifier(field.name))
							{
								reason = "struct field `" + field.name
								       + "` is not a valid C/C++ identifier";
								return false;
							}
							if (!IsForeignABITypeImpl(
									field.type,
									false,
									false,
									true,
									true,
									linkage,
									semantics,
									reason,
									depth + 1,
									visited_structs
								))
								return false;
						}
					}
					else if (!IsForeignIdentifier(type.name))
					{
						reason = "struct `" + type.name + "` is not a valid C/C++ identifier";
						return false;
					}
					return true;
				case Type::Kind::Pointer:
					if (!type.element)
					{
						reason = "pointer has no element type";
						return false;
					}
					return IsForeignABITypeImpl(
						*type.element,
						true,
						false,
						true,
						false,
						linkage,
						semantics,
						reason,
						depth + 1,
						visited_structs
					);
				case Type::Kind::Slice:
					if (!allow_slice || !type.element)
					{
						reason = behind_pointer
						           ? "`out` slice parameters have no supported foreign ABI "
						             "representation"
						           : "slices are supported only as foreign function parameters";
						return false;
					}
					return IsForeignABITypeImpl(
						*type.element,
						false,
						false,
						true,
						false,
						linkage,
						semantics,
						reason,
						depth + 1,
						visited_structs
					);
				default: reason = "type has no stable C ABI representation"; return false;
			}
		}

		std::string FormatCxxEnumeratorValue(std::uint64_t raw, const Type& underlying)
		{
			if (underlying.is_signed)
			{
				std::int64_t sval = 0;
				if (underlying.bit_width == 8)
					sval = static_cast<std::int8_t>(raw & 0xffu);
				else if (underlying.bit_width == 16)
					sval = static_cast<std::int16_t>(raw & 0xffffu);
				else if (underlying.bit_width == 32)
					sval = static_cast<std::int32_t>(raw & 0xffffffffu);
				else
					sval = static_cast<std::int64_t>(raw);
				if (sval == INT64_MIN)
					return "(-9223372036854775807LL - 1)";
				return std::to_string(sval);
			}
			if (underlying.bit_width == 64 && raw > static_cast<std::uint64_t>(INT64_MAX))
				return std::to_string(raw) + "ULL";
			return std::to_string(raw);
		}

		struct EvalScalarConst
		{
			bool          known       = false;
			bool          is_bool     = false;
			bool          bool_value  = false;
			bool          is_signed   = false;
			std::int64_t  signed_val  = 0;
			std::uint64_t unsigned_val = 0;
		};

		bool TryEvalConstExpr(
			const Expr*                      expr,
			const SemanticModel&             semantics,
			std::unordered_set<const Expr*>& visiting,
			std::size_t                      depth,
			EvalScalarConst&                 out
		)
		{
			if (!expr || depth > 64 || !visiting.insert(expr).second)
				return false;
			struct EraseGuard
			{
				std::unordered_set<const Expr*>& set;
				const Expr*                      key;
				~EraseGuard() { set.erase(key); }
			} guard{visiting, expr};

			const ExpressionInfo* info = semantics.Get(expr);
			if (info)
			{
				if (info->type.kind == Type::Kind::Bool && info->comptime_bool.has_value())
				{
					out.known      = true;
					out.is_bool    = true;
					out.bool_value = *info->comptime_bool;
					return true;
				}
				if (info->signed_constant.known)
				{
					out.known      = true;
					out.is_signed  = true;
					out.signed_val = info->signed_constant.value;
					if (info->signed_constant.value >= 0)
						out.unsigned_val = static_cast<std::uint64_t>(info->signed_constant.value);
					return true;
				}
				if (info->interval.known && info->interval.lower == info->interval.upper)
				{
					out.known        = true;
					out.is_signed    = false;
					out.unsigned_val = info->interval.lower;
					if (info->interval.lower <= static_cast<std::uint64_t>(INT64_MAX))
						out.signed_val = static_cast<std::int64_t>(info->interval.lower);
					return true;
				}
			}
			switch (expr->kind)
			{
				case Expr::Kind::Bool:
					out.known      = true;
					out.is_bool    = true;
					out.bool_value = expr->bool_value;
					return true;
				case Expr::Kind::Integer:
					out.known        = true;
					out.is_signed    = false;
					out.unsigned_val = expr->integer_value;
					if (expr->integer_value <= static_cast<std::uint64_t>(INT64_MAX))
						out.signed_val = static_cast<std::int64_t>(expr->integer_value);
					return true;
				case Expr::Kind::Name:
					{
						const auto rit = semantics.resolved_globals.find(expr);
						if (rit == semantics.resolved_globals.end())
							return false;
						const auto git = semantics.globals.find(rit->second);
						if (git != semantics.globals.end() && git->second.declaration
						    && git->second.declaration->value)
							return TryEvalConstExpr(
								git->second.declaration->value.get(),
								semantics,
								visiting,
								depth + 1,
								out
							);
						return false;
					}
				case Expr::Kind::Member:
					{
						if (const auto rit = semantics.resolved_globals.find(expr);
						    rit != semantics.resolved_globals.end())
						{
							const auto git = semantics.globals.find(rit->second);
							if (git != semantics.globals.end() && git->second.declaration
							    && git->second.declaration->value)
								return TryEvalConstExpr(
									git->second.declaration->value.get(),
									semantics,
									visiting,
									depth + 1,
									out
								);
							return false;
						}
						if (expr->first && expr->first->kind == Expr::Kind::Name)
						{
							if (const auto eit = semantics.enums.find(expr->first->text);
							    eit != semantics.enums.end())
							{
								const auto cit = eit->second.cases.find(expr->text);
								if (cit != eit->second.cases.end())
								{
									out.known        = true;
									out.unsigned_val = cit->second;
									out.signed_val   = static_cast<std::int64_t>(cit->second);
									out.is_signed =
										eit->second.type.element
										&& eit->second.type.element->is_signed;
									return true;
								}
							}
						}
						return false;
					}
				case Expr::Kind::Unary:
					{
						EvalScalarConst sub;
						if (!TryEvalConstExpr(expr->first.get(), semantics, visiting, depth + 1, sub))
							return false;
						if (expr->text == "+")
						{
							out = sub;
							return true;
						}
						if (expr->text == "!" && sub.is_bool)
						{
							out.known      = true;
							out.is_bool    = true;
							out.bool_value = !sub.bool_value;
							return true;
						}
						if (expr->text == "-" && !sub.is_bool)
						{
							if (!sub.is_signed
							    && sub.unsigned_val == static_cast<std::uint64_t>(INT64_MAX) + 1u)
							{
								out.known      = true;
								out.is_signed  = true;
								out.signed_val = INT64_MIN;
								return true;
							}
							if (sub.is_signed && sub.signed_val == INT64_MIN)
								return false;
							const std::int64_t sv = sub.is_signed
							                          ? sub.signed_val
							                          : static_cast<std::int64_t>(sub.unsigned_val);
							out.known      = true;
							out.is_signed  = true;
							out.signed_val = -sv;
							if (out.signed_val >= 0)
								out.unsigned_val = static_cast<std::uint64_t>(out.signed_val);
							return true;
						}
						if (expr->text == "~" && !sub.is_bool && info && info->type.IsConcreteInteger())
						{
							const std::uint64_t mask =
								info->type.bit_width >= 64
									? ~std::uint64_t{0}
									: ((std::uint64_t{1} << info->type.bit_width) - 1u);
							const std::uint64_t raw =
								(~(sub.is_signed ? static_cast<std::uint64_t>(sub.signed_val)
							                     : sub.unsigned_val))
								& mask;
							out.known        = true;
							out.is_signed    = info->type.is_signed;
							out.unsigned_val = raw;
							if (info->type.is_signed)
							{
								if (info->type.bit_width == 8)
									out.signed_val = static_cast<std::int8_t>(raw);
								else if (info->type.bit_width == 16)
									out.signed_val = static_cast<std::int16_t>(raw);
								else if (info->type.bit_width == 32)
									out.signed_val = static_cast<std::int32_t>(raw);
								else
									out.signed_val = static_cast<std::int64_t>(raw);
							}
							return true;
						}
						return false;
					}
				case Expr::Kind::Binary:
					{
						EvalScalarConst lhs;
						EvalScalarConst rhs;
						if (!TryEvalConstExpr(expr->first.get(), semantics, visiting, depth + 1, lhs)
						    || !TryEvalConstExpr(
								expr->second.get(), semantics, visiting, depth + 1, rhs
							))
							return false;
						if (lhs.is_bool || rhs.is_bool)
							return false;
						const bool use_signed = (info && info->type.IsConcreteInteger())
						                          ? info->type.is_signed
						                          : (lhs.is_signed || rhs.is_signed);
						const std::uint64_t lu =
							lhs.is_signed ? static_cast<std::uint64_t>(lhs.signed_val)
							              : lhs.unsigned_val;
						const std::uint64_t ru =
							rhs.is_signed ? static_cast<std::uint64_t>(rhs.signed_val)
							              : rhs.unsigned_val;
						__extension__ using WideInt128 = __int128;
						const WideInt128 ls =
							lhs.is_signed ? static_cast<WideInt128>(lhs.signed_val)
							              : static_cast<WideInt128>(lhs.unsigned_val);
						const WideInt128 rs =
							rhs.is_signed ? static_cast<WideInt128>(rhs.signed_val)
							              : static_cast<WideInt128>(rhs.unsigned_val);
						if (expr->text == "|")
						{
							out.known        = true;
							out.is_signed    = use_signed;
							out.unsigned_val = lu | ru;
							out.signed_val   = static_cast<std::int64_t>(out.unsigned_val);
							return true;
						}
						if (expr->text == "&")
						{
							out.known        = true;
							out.is_signed    = use_signed;
							out.unsigned_val = lu & ru;
							out.signed_val   = static_cast<std::int64_t>(out.unsigned_val);
							return true;
						}
						if (expr->text == "^")
						{
							out.known        = true;
							out.is_signed    = use_signed;
							out.unsigned_val = lu ^ ru;
							out.signed_val   = static_cast<std::int64_t>(out.unsigned_val);
							return true;
						}
						if (expr->text == "<<")
						{
							const std::uint32_t bw =
								(info && info->type.IsConcreteInteger()
								 && info->type.bit_width >= 8 && info->type.bit_width <= 64)
									? info->type.bit_width
									: 64u;
							if (rhs.is_signed && rhs.signed_val < 0)
								return false;
							if (ru >= bw)
								return false;
							if (use_signed)
							{
								if (ls < 0)
									return false;
								const WideInt128 shifted = ls << ru;
								const WideInt128 smax =
									(WideInt128{1} << (bw - 1u)) - 1;
								if (shifted > smax)
									return false;
								out.known        = true;
								out.is_signed    = true;
								out.signed_val   = static_cast<std::int64_t>(shifted);
								out.unsigned_val = static_cast<std::uint64_t>(shifted);
								return true;
							}
							if (bw < 64u)
							{
								const WideInt128 shifted = static_cast<WideInt128>(lu) << ru;
								if (shifted >= (WideInt128{1} << bw))
									return false;
								out.known        = true;
								out.is_signed    = false;
								out.unsigned_val = static_cast<std::uint64_t>(shifted);
								if (out.unsigned_val <= static_cast<std::uint64_t>(INT64_MAX))
									out.signed_val = static_cast<std::int64_t>(out.unsigned_val);
								return true;
							}
							if (ru > 0u && lu > (UINT64_MAX >> ru))
								return false;
							out.known        = true;
							out.is_signed    = false;
							out.unsigned_val = lu << ru;
							if (out.unsigned_val <= static_cast<std::uint64_t>(INT64_MAX))
								out.signed_val = static_cast<std::int64_t>(out.unsigned_val);
							return true;
						}
						if (expr->text == ">>")
						{
							const std::uint32_t bw =
								(info && info->type.IsConcreteInteger()
								 && info->type.bit_width >= 8 && info->type.bit_width <= 64)
									? info->type.bit_width
									: 64u;
							if ((rhs.is_signed && rhs.signed_val < 0) || ru >= bw)
								return false;
							out.known     = true;
							out.is_signed = use_signed;
							if (use_signed)
							{
								out.signed_val   = lhs.signed_val >> ru;
								out.unsigned_val = static_cast<std::uint64_t>(out.signed_val);
							}
							else
							{
								out.unsigned_val = lu >> ru;
								out.signed_val   = static_cast<std::int64_t>(out.unsigned_val);
							}
							return true;
						}
						if (expr->text == "+" || expr->text == "-" || expr->text == "*"
						    || ((expr->text == "/" || expr->text == "%") && rs != 0))
						{
							WideInt128 res = 0;
							if (expr->text == "+")
								res = ls + rs;
							else if (expr->text == "-")
								res = ls - rs;
							else if (expr->text == "*")
								res = ls * rs;
							else if (expr->text == "/")
								res = ls / rs;
							else
								res = ls % rs;
							if (use_signed)
							{
								if (res < static_cast<WideInt128>(INT64_MIN)
								    || res > static_cast<WideInt128>(INT64_MAX))
									return false;
								out.known      = true;
								out.is_signed  = true;
								out.signed_val = static_cast<std::int64_t>(res);
								if (res >= 0)
									out.unsigned_val = static_cast<std::uint64_t>(res);
								return true;
							}
							if (res < 0 || res > static_cast<WideInt128>(UINT64_MAX))
								return false;
							out.known        = true;
							out.is_signed    = false;
							out.unsigned_val = static_cast<std::uint64_t>(res);
							if (out.unsigned_val <= static_cast<std::uint64_t>(INT64_MAX))
								out.signed_val = static_cast<std::int64_t>(out.unsigned_val);
							return true;
						}
						return false;
					}
				case Expr::Kind::Call:
					{
						// Only evaluate explicit scalar/enum type conversions (NEVER function calls).
						if (semantics.resolved_calls.count(expr) != 0)
							return false;
						if (expr->arguments.size() != 1 || !info)
							return false;
						const Type* target_ty = &info->type;
						if (target_ty->kind == Type::Kind::Enum && target_ty->element)
							target_ty = target_ty->element.get();
						if (!target_ty->IsConcreteInteger()
						    || (target_ty->bit_width != 8 && target_ty->bit_width != 16
						        && target_ty->bit_width != 32 && target_ty->bit_width != 64))
							return false;
						EvalScalarConst arg_val;
						if (!TryEvalConstExpr(
								expr->arguments[0].get(), semantics, visiting, depth + 1, arg_val
							)
						    || !arg_val.known || arg_val.is_bool)
							return false;
						__extension__ using WideInt128 = __int128;
						const WideInt128 v =
							arg_val.is_signed ? static_cast<WideInt128>(arg_val.signed_val)
							                  : static_cast<WideInt128>(arg_val.unsigned_val);
						if (target_ty->is_signed)
						{
							const WideInt128 smin =
								-(WideInt128{1} << (target_ty->bit_width - 1u));
							const WideInt128 smax =
								(WideInt128{1} << (target_ty->bit_width - 1u)) - 1;
							if (v < smin || v > smax)
								return false;
							out.known      = true;
							out.is_signed  = true;
							out.signed_val = static_cast<std::int64_t>(v);
							if (v >= 0)
								out.unsigned_val = static_cast<std::uint64_t>(v);
							return true;
						}
						const WideInt128 umax =
							target_ty->bit_width == 64
								? static_cast<WideInt128>(UINT64_MAX)
								: ((WideInt128{1} << target_ty->bit_width) - 1);
						if (v < 0 || v > umax)
							return false;
						out.known        = true;
						out.is_signed    = false;
						out.unsigned_val = static_cast<std::uint64_t>(v);
						if (out.unsigned_val <= static_cast<std::uint64_t>(INT64_MAX))
							out.signed_val = static_cast<std::int64_t>(out.unsigned_val);
						return true;
					}
				default: return false;
			}
		}

		std::string FormatSignedConstantMacro(std::int64_t val, std::uint32_t bit_width)
		{
			auto fmt_macro = [](const char* name, std::int64_t v) -> std::string
			{
				if (v < 0)
				{
					const std::uint64_t mag = static_cast<std::uint64_t>(-(v + 1)) + 1u;
					return "(-" + std::string(name) + "(" + std::to_string(mag) + "))";
				}
				return std::string(name) + "(" + std::to_string(v) + ")";
			};
			if (bit_width == 8)
				return val == INT8_MIN ? "(-INT8_C(127) - 1)" : fmt_macro("INT8_C", val);
			if (bit_width == 16)
				return val == INT16_MIN ? "(-INT16_C(32767) - 1)" : fmt_macro("INT16_C", val);
			if (bit_width == 32)
				return val == INT32_MIN ? "(-INT32_C(2147483647) - 1)" : fmt_macro("INT32_C", val);
			return val == INT64_MIN ? "(-INT64_C(9223372036854775807) - 1)"
			                        : fmt_macro("INT64_C", val);
		}

		std::string FormatUnsignedConstantMacro(std::uint64_t val, std::uint32_t bit_width)
		{
			if (bit_width == 8)
				return "UINT8_C(" + std::to_string(val) + ")";
			if (bit_width == 16)
				return "UINT16_C(" + std::to_string(val) + ")";
			if (bit_width == 32)
				return "UINT32_C(" + std::to_string(val) + ")";
			return "UINT64_C(" + std::to_string(val) + ")";
		}

		bool FormatScalarGlobalConstant(
			const GlobalDecl&    decl,
			const GlobalSymbol&  sym,
			const SemanticModel& semantics,
			std::string&         out_c_expr
		)
		{
			if (sym.type.is_secret)
				return false;
			const Type* eff = &sym.type;
			if (eff->kind == Type::Kind::Enum && eff->element)
				eff = eff->element.get();
			if (eff->kind != Type::Kind::Bool
			    && !(eff->kind == Type::Kind::Integer
			         && (eff->bit_width == 8 || eff->bit_width == 16 || eff->bit_width == 32
			             || eff->bit_width == 64)))
				return false;

			std::unordered_set<const Expr*> visiting;
			EvalScalarConst                 val;
			if (!TryEvalConstExpr(decl.value.get(), semantics, visiting, 0, val) || !val.known)
				return false;

			if (eff->kind == Type::Kind::Bool)
			{
				if (!val.is_bool)
					return false;
				out_c_expr = val.bool_value ? "true" : "false";
				return true;
			}
			if (eff->is_signed)
			{
				const std::int64_t sv =
					val.is_signed ? val.signed_val : static_cast<std::int64_t>(val.unsigned_val);
				const std::string base = FormatSignedConstantMacro(sv, eff->bit_width);
				if (eff->name == "isize")
					out_c_expr = "((ptrdiff_t)" + base + ")";
				else
					out_c_expr = base;
				return true;
			}
			const std::uint64_t uv =
				val.is_signed ? static_cast<std::uint64_t>(val.signed_val) : val.unsigned_val;
			const std::string base = FormatUnsignedConstantMacro(uv, eff->bit_width);
			if (eff->name == "usize")
				out_c_expr = "((size_t)" + base + ")";
			else
				out_c_expr = base;
			return true;
		}
	}  // namespace

	std::string ForeignStructName(
		const std::string&   struct_key,
		const SemanticModel* semantics,
		std::string_view     context_module
	)
	{
		if (semantics != nullptr)
		{
			const auto sit = semantics->structs.find(struct_key);
			if (sit != semantics->structs.end() && sit->second.is_imported)
			{
				std::string base_name;
				if (sit->second.declaration && !sit->second.declaration->name.empty())
					base_name = sit->second.declaration->name;
				else
				{
					const std::size_t dot = struct_key.find_last_of('.');
					base_name =
						dot == std::string::npos ? struct_key : struct_key.substr(dot + 1);
				}
				const std::string& origin = sit->second.origin_module;
				if (!context_module.empty() && origin == context_module && !base_name.empty())
					return base_name;
				if (!origin.empty() && !base_name.empty())
				{
					// Unambiguous length-prefixed encoding: every module component and struct
					// name starts with an identifier character (never a digit), so
					// `rhn_<len1><seg1>...<lenN><BaseName>` is 100% injective across all
					// module paths (e.g. `a.b_c.D` -> `rhn_1a3b_c1D` vs `a_b.c.D` ->
					// `rhn_3a_b1c1D`) and never introduces reserved `__`.
					const ModuleParts parts = SplitModule(origin);
					std::string       encoded = "rhn_";
					for (std::size_t i = 0; i < parts.size; ++i)
					{
						encoded += std::to_string(parts.values[i].size());
						encoded.append(parts.values[i].data(), parts.values[i].size());
					}
					encoded += std::to_string(base_name.size());
					encoded += base_name;
					return encoded;
				}
			}
		}
		return struct_key;
	}

	bool IsForeignIdentifier(std::string_view name)
	{
		if (name.empty() || std::isalpha(static_cast<unsigned char>(name.front())) == 0)
			return false;
		for (char character: name.substr(1))
			if (std::isalnum(static_cast<unsigned char>(character)) == 0 && character != '_')
				return false;
		return std::find(std::begin(kForeignKeywords), std::end(kForeignKeywords), name)
		    == std::end(kForeignKeywords);
	}

	bool IsForeignABIType(
		const Type&          type,
		bool                 allow_void,
		bool                 allow_slice,
		ExportLinkage        linkage,
		std::string&         reason,
		const SemanticModel* semantics,
		bool                 behind_pointer
	)
	{
		std::unordered_set<std::string> visited_structs;
		return IsForeignABITypeImpl(
			type,
			allow_void,
			allow_slice,
			behind_pointer,
			false,
			linkage,
			semantics,
			reason,
			0,
			visited_structs
		);
	}

	std::string ForeignSymbolName(
		std::string_view      module_name,
		const FunctionSymbol& function,
		std::string_view      target_triple,
		const SemanticModel*  semantics
	)
	{
		if (function.export_linkage != ExportLinkage::Cxx)
			return function.name;
		ItaniumMangler mangler(
			module_name, function.name, IsDarwinLp64Target(target_triple), semantics
		);
		bool has_parameters = false;
		for (const ParameterSymbol& parameter: function.parameters)
		{
			if (parameter.out)
			{
				mangler.PointerParameter(parameter.type, false);
				has_parameters = true;
			}
			else if (parameter.is_const && parameter.type.kind == Type::Kind::Struct)
			{
				mangler.PointerParameter(parameter.type, true);
				has_parameters = true;
			}
			else if (parameter.type.kind == Type::Kind::Slice && parameter.type.element)
			{
				mangler.PointerParameter(*parameter.type.element, parameter.type.is_const);
				mangler.Parameter(Type::Integer(64, false, "usize"));
				has_parameters = true;
			}
			else
			{
				mangler.Parameter(parameter.type);
				has_parameters = true;
			}
		}
		return mangler.Finish(has_parameters);
	}

	std::string GenerateForeignHeader(
		const Module&        module,
		const SemanticModel& semantics,
		bool                 checked_exports
	)
	{
		std::string output;
		output +=
			"#pragma once\n\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n";
		output += "/* Foreign callers must satisfy every Rhenium requires, noalias, out, "
				  "struct invariant (const Struct* parameters must be non-null aligned pointers "
				  "to initialized structs, and must not overlap mutable/output parameters in "
				  "_checked wrappers), and refinement type predicate contract (including all "
				  "readable refined elements); violations are undefined behavior. */\n\n";

		// Emit module-prefixed `#define` macros for all public non-secret scalar constants.
		{
			const std::string mod_prefix =
				module.name.empty() ? std::string("RHN_")
				                    : ("RHN_" + UpperMacroComponent(module.name) + "_");
			bool emitted_any_const = false;
			for (const auto& declaration: module.declarations)
			{
				if (declaration->kind != Decl::Kind::Global || !declaration->global
				    || !declaration->global->is_pub)
					continue;
				const GlobalDecl& gdecl = *declaration->global;
				if (!IsForeignIdentifier(gdecl.name))
					continue;
				const auto git = semantics.globals.find(gdecl.name);
				if (git == semantics.globals.end() || git->second.is_imported)
					continue;
				std::string c_expr;
				if (!FormatScalarGlobalConstant(gdecl, git->second, semantics, c_expr))
					continue;
				output += "#define " + mod_prefix + gdecl.name + " " + c_expr + "\n";
				emitted_any_const = true;
			}
			if (emitted_any_const)
				output += "\n";
		}
		bool has_c_exports = false;
		for (const auto& declaration: module.declarations)
			if (declaration->function && declaration->function->export_linkage == ExportLinkage::C)
				has_c_exports = true;
		std::unordered_set<std::string> global_emitted_structs;
		if (has_c_exports)
		{
			output += "#if defined(__cplusplus)\nextern \"C\" {\n#endif\n\n";
			if (checked_exports)
			{
				output += "#ifndef RHENIUM_CHECKED_STATUS_DEFINED\n"
				          "#define RHENIUM_CHECKED_STATUS_DEFINED\n"
				          "typedef enum rhenium_checked_status {\n"
				          "    RHENIUM_CHECKED_OK = 0,\n"
				          "    RHENIUM_CHECKED_ERR_NULL_POINTER = 1,\n"
				          "    RHENIUM_CHECKED_ERR_OVERLAP = 2,\n"
				          "    RHENIUM_CHECKED_ERR_PRECONDITION = 3,\n"
				          "    RHENIUM_CHECKED_ERR_REFINEMENT = 4,\n"
				          "    RHENIUM_CHECKED_ERR_SIZE_OVERFLOW = 5,\n"
				          "    RHENIUM_CHECKED_ERR_MISALIGNED = 6\n"
				          "} rhenium_checked_status_t;\n"
				          "#endif\n\n";
			}
			AppendStructDefinitions(
				output,
				semantics,
				ExportLinkage::C,
				false,
				&global_emitted_structs
			);
			for (const auto& declaration: module.declarations)
			{
				if (!declaration->function
				    || declaration->function->export_linkage != ExportLinkage::C)
					continue;
				const auto symbol = semantics.functions.find(declaration->function->name);
				if (symbol != semantics.functions.end())
				{
					auto render_pred_expr = [&](const auto& self, const Expr* e) -> std::string
					{
						if (!e)
							return "";
						switch (e->kind)
						{
							case Expr::Kind::Integer:
								return e->text.empty() ? std::to_string(e->integer_value) : e->text;
							case Expr::Kind::Bool:
								return e->bool_value ? "true" : "false";
							case Expr::Kind::Name:
								return e->text;
							case Expr::Kind::Unary:
								return e->text + self(self, e->first.get());
							case Expr::Kind::Binary:
								return "(" + self(self, e->first.get()) + " " + e->text + " "
								     + self(self, e->second.get()) + ")";
							case Expr::Kind::Range:
								return self(self, e->first.get()) + e->text
								     + self(self, e->second.get());
							case Expr::Kind::Member:
								return self(self, e->first.get()) + "." + e->text;
							default:
								return "...";
						}
					};
					auto describe_refinement = [&](const std::string& ref_name) -> std::string
					{
						std::string                     desc;
						std::unordered_set<std::string> visited_aliases;
						std::string                     cur = ref_name;
						while (!cur.empty() && visited_aliases.insert(cur).second)
						{
							const auto ait = semantics.type_aliases.find(cur);
							if (ait == semantics.type_aliases.end())
								break;
							if (ait->second.declaration && ait->second.declaration->predicate)
							{
								if (!desc.empty())
									desc += " && ";
								desc += render_pred_expr(
									render_pred_expr,
									ait->second.declaration->predicate.get()
								);
							}
							cur = ait->second.parent_refinement;
						}
						if (desc.empty())
							return ref_name;
						return ref_name + " (" + desc + ")";
					};
					auto collect_ref_names = [&](const auto&                      self,
					                             const Type&                      t,
					                             std::unordered_set<std::string>& seen_structs,
					                             std::unordered_set<std::string>& seen_refs,
					                             std::string&                     out) -> void
					{
						if (!t.refinement.empty() && seen_refs.insert(t.refinement).second)
						{
							if (!out.empty())
								out += ", ";
							out += describe_refinement(t.refinement);
						}
						if (t.element)
							self(self, *t.element, seen_structs, seen_refs, out);
						if (t.kind == Type::Kind::Struct && seen_structs.insert(t.name).second)
						{
							const auto sit = semantics.structs.find(t.name);
							if (sit != semantics.structs.end())
								for (const StructFieldSymbol& f: sit->second.fields)
									self(self, f.type, seen_structs, seen_refs, out);
						}
					};
					for (const ParameterSymbol& param: symbol->second.parameters)
					{
						std::unordered_set<std::string> seen_structs;
						std::unordered_set<std::string> seen_refs;
						std::string                     refs;
						collect_ref_names(
							collect_ref_names,
							param.type,
							seen_structs,
							seen_refs,
							refs
						);
						if (!refs.empty())
							output += "/* Contract: parameter `" + param.name
							        + "` must satisfy Rhenium refinement `" + refs
							        + "` throughout execution; violations are undefined behavior. */\n";
					}
					AppendDeclaration(output, symbol->second, semantics, false);
					if (checked_exports)
						AppendCheckedDeclaration(output, symbol->second, semantics);
				}
			}
			output += "\n#if defined(__cplusplus)\n}  // extern \"C\"\n#endif\n";
		}

		bool has_cxx_exports = false;
		for (const auto& declaration: module.declarations)
			if (declaration->function
			    && declaration->function->export_linkage == ExportLinkage::Cxx)
				has_cxx_exports = true;
		if (has_cxx_exports)
		{
			const ModuleParts parts  = SplitModule(module.name);
			output                  += "\n#if defined(__cplusplus)\n";
			OpenNamespaces(output, parts);
			if (parts.size != 0)
				output += '\n';
			std::unordered_set<std::string> cxx_emitted_enums;
			for (const auto& declaration: module.declarations)
			{
				if (!declaration->enumeration)
					continue;
				if (!CxxExportUsesEnum(semantics, declaration->enumeration->name))
					continue;
				const auto enumeration = semantics.enums.find(declaration->enumeration->name);
				if (enumeration == semantics.enums.end() || !enumeration->second.type.element)
					continue;
				std::string reason;
				if (!IsForeignABIType(
						*enumeration->second.type.element,
						false,
						false,
						ExportLinkage::Cxx,
						reason
					))
					continue;
				cxx_emitted_enums.insert(enumeration->second.name);
				output += "enum class " + enumeration->second.name + " : "
				        + RenderType(*enumeration->second.type.element, true, &semantics) + " {\n";
				for (const EnumCase& item: declaration->enumeration->cases)
				{
					const auto value = enumeration->second.cases.find(item.name);
					if (value != enumeration->second.cases.end())
						output += "    " + item.name + " = "
						        + FormatCxxEnumeratorValue(
									value->second,
									*enumeration->second.type.element
								)
						        + ",\n";
				}
				output += "};\n\n";
			}
			{
				bool emitted_cxx_const = false;
				for (const auto& declaration: module.declarations)
				{
					if (declaration->kind != Decl::Kind::Global || !declaration->global
					    || !declaration->global->is_pub)
						continue;
					const GlobalDecl& gdecl = *declaration->global;
					if (!IsForeignIdentifier(gdecl.name)
					    || NameCollidesWithType(semantics, gdecl.name)
					    || semantics.functions.count(gdecl.name) != 0)
						continue;
					const auto git = semantics.globals.find(gdecl.name);
					if (git == semantics.globals.end() || git->second.is_imported)
						continue;
					std::string c_expr;
					if (!FormatScalarGlobalConstant(gdecl, git->second, semantics, c_expr))
						continue;
					if (git->second.type.kind == Type::Kind::Enum)
					{
						if (cxx_emitted_enums.count(git->second.type.name) == 0)
							continue;
						output += "#ifndef " + gdecl.name + "\n";
						output += "static constexpr " + git->second.type.name + " " + gdecl.name
						        + " = static_cast<" + git->second.type.name + ">(" + c_expr
						        + ");\n";
						output += "#endif\n";
					}
					else
					{
						output += "#ifndef " + gdecl.name + "\n";
						output += "static constexpr "
						        + RenderType(git->second.type, true, &semantics) + " "
						        + gdecl.name + " = " + c_expr + ";\n";
						output += "#endif\n";
					}
					emitted_cxx_const = true;
				}
				if (emitted_cxx_const)
					output += "\n";
			}
			AppendStructDefinitions(
				output,
				semantics,
				ExportLinkage::Cxx,
				true,
				parts.size == 0 ? &global_emitted_structs : nullptr
			);
			for (const auto& declaration: module.declarations)
			{
				if (!declaration->function
				    || declaration->function->export_linkage != ExportLinkage::Cxx)
					continue;
				const auto symbol = semantics.functions.find(declaration->function->name);
				if (symbol != semantics.functions.end())
					AppendDeclaration(output, symbol->second, semantics, true);
			}
			if (parts.size != 0)
				output += '\n';
			CloseNamespaces(output, parts);
			output += "#endif  // defined(__cplusplus)\n";
		}
		return output;
	}
}  // namespace Rhenium
