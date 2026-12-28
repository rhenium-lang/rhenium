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
			"intmax_t",
			"intptr_t",
			"long",
			"mutable",
			"namespace",
			"module",
			"new",
			"noexcept",
			"not",
			"not_eq",
			"nullptr",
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

		char IntegerEncoding(const Type& type)
		{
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
			return type.is_signed ? 'l' : 'm';
		}

		enum class SubstitutionKind : std::uint8_t
		{
			Namespace,
			Enum,
			Qualified,
			Pointer,
		};

		bool ForeignTypesEqual(const Type& a, const Type& b)
		{
			if (a.kind != b.kind)
				return false;
			switch (a.kind)
			{
				case Type::Kind::Void:
				case Type::Kind::Bool: return true;
				case Type::Kind::Integer:
					return IntegerEncoding(a) == IntegerEncoding(b);
				case Type::Kind::Float: return a.bit_width == b.bit_width;
				case Type::Kind::Enum:
				case Type::Kind::Struct: return a.name == b.name;
				case Type::Kind::Pointer:
					if (a.is_const != b.is_const)
						return false;
					if (!a.element || !b.element)
						return a.element == b.element;
					return ForeignTypesEqual(*a.element, *b.element);
				default: return a == b;
			}
		}

		struct Substitution
		{
			SubstitutionKind kind            = SubstitutionKind::Namespace;
			std::size_t      namespace_depth = 0;
			const Type*      type            = nullptr;
			bool             pointee_const   = false;

			bool operator==(const Substitution& other) const
			{
				if (kind != other.kind || namespace_depth != other.namespace_depth
				    || pointee_const != other.pointee_const)
					return false;
				if (type == nullptr || other.type == nullptr)
					return type == other.type;
				return ForeignTypesEqual(*type, *other.type);
			}
		};

		class ItaniumMangler
		{
		public:
			ItaniumMangler(std::string_view module_name, std::string_view function_name)
				: m_parts(SplitModule(module_name))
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
							Substitution{SubstitutionKind::Namespace, index + 1, nullptr, false}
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
				for (std::size_t index = 0; index < m_substitution_count; ++index)
					if (m_substitutions[index] == key)
					{
						AppendSubstitution(index);
						return true;
					}
				return false;
			}

			void AddSubstitution(const Substitution& key)
			{
				if (m_substitution_count < m_substitutions.size())
					m_substitutions[m_substitution_count++] = key;
			}

			void EncodeEnum(const Type& type)
			{
				const Substitution key{SubstitutionKind::Enum, 0, &type, false};
				if (EmitSubstitution(key))
					return;
				if (m_parts.size == 0)
					AppendLengthName(m_output, type.name);
				else
				{
					m_output += 'N';
					if (!EmitSubstitution(
							Substitution{SubstitutionKind::Namespace, m_parts.size, nullptr, false}
						))
						for (std::size_t index = 0; index < m_parts.size; ++index)
							AppendLengthName(m_output, m_parts.values[index]);
					AppendLengthName(m_output, type.name);
					m_output += 'E';
				}
				AddSubstitution(key);
			}

			void EncodeQualified(const Type& type)
			{
				const Substitution key{SubstitutionKind::Qualified, 0, &type, false};
				if (EmitSubstitution(key))
					return;
				m_output += 'K';
				EncodeType(type);
				AddSubstitution(key);
			}

			void EncodePointer(const Type& pointee, bool pointee_const)
			{
				const Substitution key{SubstitutionKind::Pointer, 0, &pointee, pointee_const};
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
					case Type::Kind::Integer: m_output += IntegerEncoding(type); break;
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

			std::string                  m_output;
			ModuleParts                  m_parts;
			std::array<Substitution, 64> m_substitutions{};
			std::size_t                  m_substitution_count = 0;
		};

		std::string RenderType(const Type& type, bool cxx)
		{
			switch (type.kind)
			{
				case Type::Kind::Void: return "void";
				case Type::Kind::Bool: return "bool";
				case Type::Kind::Integer:
					if (type.name == "usize")
						return "size_t";
					if (type.name == "isize")
						return "ptrdiff_t";
					if (type.bit_width == 8)
						return type.is_signed ? "int8_t" : "uint8_t";
					if (type.bit_width == 16)
						return type.is_signed ? "int16_t" : "uint16_t";
					if (type.bit_width == 32)
						return type.is_signed ? "int32_t" : "uint32_t";
					return type.is_signed ? "int64_t" : "uint64_t";
				case Type::Kind::Float:
					if (type.bit_width == 32)
						return "float";
					if (type.bit_width == 64)
						return "double";
					return "__float128";
				case Type::Kind::Enum:
					return cxx          ? type.name
					     : type.element ? RenderType(*type.element, false)
					                    : "uint32_t";
				case Type::Kind::Struct: return type.name;
				case Type::Kind::Pointer:
					return std::string(type.is_const ? "const " : "")
					     + (type.element ? RenderType(*type.element, cxx) : "void") + "*";
				default: return "void";
			}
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

		std::string ParameterName(const FunctionSymbol& function, std::size_t index)
		{
			const ParameterSymbol& parameter = function.parameters[index];
			if (IsForeignIdentifier(parameter.name))
				return parameter.name;
			std::string candidate = "argument_" + std::to_string(index);
			while (HasParameterName(function, candidate, index))
				candidate += "_abi";
			return candidate;
		}

		std::string SliceLengthName(
			const FunctionSymbol& function,
			std::size_t           index,
			std::string_view      parameter_name
		)
		{
			std::string candidate = std::string(parameter_name) + "_len";
			bool        collision = false;
			for (std::size_t other = 0; other < function.parameters.size(); ++other)
				if (ParameterName(function, other) == candidate)
					collision = true;
			if (!collision)
				return candidate;
			candidate = std::string(parameter_name) + "_length_" + std::to_string(index);
			for (;;)
			{
				collision = false;
				for (std::size_t other = 0; other < function.parameters.size(); ++other)
					if (ParameterName(function, other) == candidate)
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

		void CollectUsedStructs(
			const Type&                  type,
			const SemanticModel&         semantics,
			std::vector<std::string>&    order,
			std::unordered_set<std::string>& visited
		)
		{
			if (type.kind == Type::Kind::Struct)
			{
				if (!visited.insert(type.name).second)
					return;
				const auto found = semantics.structs.find(type.name);
				if (found != semantics.structs.end())
					for (const StructFieldSymbol& field: found->second.fields)
						CollectUsedStructs(field.type, semantics, order, visited);
				order.push_back(type.name);
				return;
			}
			if (type.element)
				CollectUsedStructs(*type.element, semantics, order, visited);
		}

		std::string RenderFieldDeclaration(const StructFieldSymbol& field, bool cxx)
		{
			std::vector<std::uint64_t> dimensions;
			const Type*                base = &field.type;
			while (base->kind == Type::Kind::Array && base->element)
			{
				dimensions.push_back(base->array_length);
				base = base->element.get();
			}
			std::string result = RenderType(*base, cxx) + " " + field.name;
			for (std::uint64_t length: dimensions)
				result += "[" + std::to_string(length) + "]";
			return result + ";";
		}

		bool TypeReferencesStructViaPointer(
			const Type&                  type,
			const std::string&           target_name,
			bool                         behind_pointer
		)
		{
			if (type.kind == Type::Kind::Struct)
				return behind_pointer && type.name == target_name;
			if (type.kind == Type::Kind::Pointer && type.element)
				return TypeReferencesStructViaPointer(*type.element, target_name, true);
			if (type.element)
				return TypeReferencesStructViaPointer(*type.element, target_name, behind_pointer);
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
			std::vector<std::string>        order;
			std::unordered_set<std::string> visited;
			for (const auto& [function_name, function]: semantics.functions)
			{
				(void)function_name;
				if (function.export_linkage != linkage)
					continue;
				CollectUsedStructs(function.return_type, semantics, order, visited);
				for (const ParameterSymbol& parameter: function.parameters)
					CollectUsedStructs(parameter.type, semantics, order, visited);
			}
			// Emit forward declarations for structs that are referenced through pointers
			// before (or within) their own definition (e.g. `struct Node { Node* next; }`).
			std::unordered_set<std::string> defined_so_far;
			if (already_emitted)
				defined_so_far = *already_emitted;
			std::vector<std::string> forward_needed;
			std::unordered_set<std::string> forward_seen;
			for (const std::string& struct_name: order)
			{
				if (already_emitted && already_emitted->count(struct_name) != 0)
					continue;
				const auto found = semantics.structs.find(struct_name);
				if (found == semantics.structs.end())
					continue;
				for (const StructFieldSymbol& field: found->second.fields)
				{
					for (const std::string& cand: order)
					{
						if (defined_so_far.count(cand) != 0 || forward_seen.count(cand) != 0)
							continue;
						if (TypeReferencesStructViaPointer(field.type, cand, false))
						{
							forward_seen.insert(cand);
							forward_needed.push_back(cand);
						}
					}
				}
				defined_so_far.insert(struct_name);
			}
			for (const std::string& fwd: forward_needed)
			{
				if (cxx)
					output += "struct " + fwd + ";\n";
				else
					output += "typedef struct " + fwd + " " + fwd + ";\n";
			}
			if (!forward_needed.empty())
				output += "\n";
			for (const std::string& struct_name: order)
			{
				if (already_emitted && !already_emitted->insert(struct_name).second)
					continue;
				const auto found = semantics.structs.find(struct_name);
				if (found == semantics.structs.end())
					continue;
				const bool already_typedefd = !cxx && forward_seen.count(struct_name) != 0;
				if (cxx || already_typedefd)
					output += "struct " + struct_name + " {\n";
				else
					output += "typedef struct " + struct_name + " {\n";
				for (const StructFieldSymbol& field: found->second.fields)
					output += "    " + RenderFieldDeclaration(field, cxx) + "\n";
				if (cxx || already_typedefd)
					output += "};\n\n";
				else
					output += "} " + struct_name + ";\n\n";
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

		void AppendDeclaration(std::string& output, const FunctionSymbol& function, bool cxx)
		{
			output     += RenderType(function.return_type, cxx) + " " + function.name + "(";
			bool first  = true;
			for (std::size_t index = 0; index < function.parameters.size(); ++index)
			{
				const ParameterSymbol& parameter = function.parameters[index];
				const std::string      name      = ParameterName(function, index);
				auto append = [&](const std::string& type, const std::string& parameter_name)
				{
					if (!first)
						output += ", ";
					output += type + " " + parameter_name;
					first   = false;
				};
				if (parameter.out)
					append(RenderType(parameter.type, cxx) + "*", name);
				else if (parameter.type.kind == Type::Kind::Slice && parameter.type.element)
				{
					append(
						std::string(parameter.type.is_const ? "const " : "")
							+ RenderType(*parameter.type.element, cxx) + "*",
						name
					);
					append("size_t", SliceLengthName(function, index, name));
				}
				else
					append(RenderType(parameter.type, cxx), name);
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
					return type.element
					    && IsForeignABITypeImpl(
							*type.element,
							false,
							false,
							true,
							false,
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
					return IsForeignABITypeImpl(
						*type.element,
						false,
						false,
						true,
						true,
						semantics,
						reason,
						depth + 1,
						visited_structs
					);
				case Type::Kind::Struct:
					if (!behind_pointer)
					{
						reason = "exported structs must be passed via slice, `out`, or pointer";
						return false;
					}
					if (!IsForeignIdentifier(type.name))
					{
						reason = "struct `" + type.name + "` is not a valid C/C++ identifier";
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
									semantics,
									reason,
									depth + 1,
									visited_structs
								))
								return false;
						}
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
						semantics,
						reason,
						depth + 1,
						visited_structs
					);
				default: reason = "type has no stable C ABI representation"; return false;
			}
		}
	}  // namespace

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
		ExportLinkage,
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
			semantics,
			reason,
			0,
			visited_structs
		);
	}

	std::string ForeignSymbolName(std::string_view module_name, const FunctionSymbol& function)
	{
		if (function.export_linkage != ExportLinkage::Cxx)
			return function.name;
		ItaniumMangler mangler(module_name, function.name);
		bool           has_parameters = false;
		for (const ParameterSymbol& parameter: function.parameters)
		{
			if (parameter.out)
			{
				mangler.PointerParameter(parameter.type, false);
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

	std::string GenerateForeignHeader(const Module& module, const SemanticModel& semantics)
	{
		std::string output;
		output +=
			"#pragma once\n\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n";
		output += "/* Foreign callers must satisfy every Rhenium requires, noalias, and out "
				  "contract. */\n\n";
		bool has_c_exports = false;
		for (const auto& declaration: module.declarations)
			if (declaration->function && declaration->function->export_linkage == ExportLinkage::C)
				has_c_exports = true;
		std::unordered_set<std::string> global_emitted_structs;
		if (has_c_exports)
		{
			output += "#if defined(__cplusplus)\nextern \"C\" {\n#endif\n\n";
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
					AppendDeclaration(output, symbol->second, false);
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
				output += "enum class " + enumeration->second.name + " : "
				        + RenderType(*enumeration->second.type.element, true) + " {\n";
				for (const EnumCase& item: declaration->enumeration->cases)
				{
					const auto value = enumeration->second.cases.find(item.name);
					if (value != enumeration->second.cases.end())
						output +=
							"    " + item.name + " = " + std::to_string(value->second) + ",\n";
				}
				output += "};\n\n";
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
					AppendDeclaration(output, symbol->second, true);
			}
			if (parts.size != 0)
				output += '\n';
			CloseNamespaces(output, parts);
			output += "#endif  // defined(__cplusplus)\n";
		}
		return output;
	}
}  // namespace Rhenium
