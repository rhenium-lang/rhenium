#include "CImporter.h"

#include "Lexer.h"

#include <clang-c/Index.h>
#include <dlfcn.h>
#include <unistd.h>

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <mutex>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#define RHENIUM_LIBCLANG_C_API_FUNCTIONS(X)                                                       \
	X(clang_createIndex)                                                                           \
	X(clang_disposeIndex)                                                                          \
	X(clang_parseTranslationUnit2)                                                                 \
	X(clang_disposeTranslationUnit)                                                                \
	X(clang_getTranslationUnitCursor)                                                              \
	X(clang_visitChildren)                                                                         \
	X(clang_getCursorKind)                                                                         \
	X(clang_getCursorSpelling)                                                                     \
	X(clang_getCursorType)                                                                         \
	X(clang_getTypedefDeclUnderlyingType)                                                          \
	X(clang_getEnumDeclIntegerType)                                                                \
	X(clang_getEnumConstantDeclValue)                                                              \
	X(clang_getEnumConstantDeclUnsignedValue)                                                      \
	X(clang_Cursor_getNumArguments)                                                                \
	X(clang_Cursor_getArgument)                                                                    \
	X(clang_Cursor_getStorageClass)                                                                \
	X(clang_Cursor_isFunctionInlined)                                                              \
	X(clang_Cursor_isMacroFunctionLike)                                                            \
	X(clang_Cursor_Evaluate)                                                                       \
	X(clang_EvalResult_getKind)                                                                    \
	X(clang_EvalResult_getAsLongLong)                                                              \
	X(clang_EvalResult_isUnsignedInt)                                                              \
	X(clang_EvalResult_getAsUnsigned)                                                              \
	X(clang_EvalResult_dispose)                                                                    \
	X(clang_getCanonicalType)                                                                      \
	X(clang_isConstQualifiedType)                                                                  \
	X(clang_isVolatileQualifiedType)                                                               \
	X(clang_isRestrictQualifiedType)                                                               \
	X(clang_getPointeeType)                                                                        \
	X(clang_getTypeDeclaration)                                                                    \
	X(clang_getResultType)                                                                         \
	X(clang_getNumArgTypes)                                                                        \
	X(clang_getArgType)                                                                            \
	X(clang_getFunctionTypeCallingConv)                                                            \
	X(clang_isFunctionTypeVariadic)                                                                \
	X(clang_Type_getSizeOf)                                                                        \
	X(clang_getCString)                                                                            \
	X(clang_disposeString)                                                                         \
	X(clang_getNumDiagnostics)                                                                     \
	X(clang_getDiagnostic)                                                                         \
	X(clang_disposeDiagnostic)                                                                     \
	X(clang_getDiagnosticSeverity)                                                                 \
	X(clang_formatDiagnostic)                                                                      \
	X(clang_defaultDiagnosticDisplayOptions)

namespace Rhenium
{
	namespace
	{
		template<typename Function>
		bool ResolveSymbol(void* library, const char* name, Function& fn, std::string& error)
		{
			dlerror();
			void*       address       = dlsym(library, name);
			const char* dynamic_error = dlerror();
			if (dynamic_error != nullptr || address == nullptr)
			{
				error = std::string("missing libclang symbol `") + name + "`";
				if (dynamic_error != nullptr)
					error += ": " + std::string(dynamic_error);
				return false;
			}
			fn = reinterpret_cast<Function>(address);
			return true;
		}

		class DynamicLibClangApi
		{
		public:
			bool EnsureLoaded(std::string& error)
			{
				std::call_once(m_once, [this]() { Load(); });
				error = m_error;
				return m_library != nullptr;
			}

#define RHENIUM_DECLARE_CLANG_FN(name) decltype(&::name) name = nullptr;
			RHENIUM_LIBCLANG_C_API_FUNCTIONS(RHENIUM_DECLARE_CLANG_FN)
#undef RHENIUM_DECLARE_CLANG_FN

		private:
			void Load()
			{
				std::vector<std::string> candidates;
				if (const char* override_lib = std::getenv("RHENIUM_LIBCLANG");
				    override_lib && override_lib[0] != '\0')
				{
					candidates.emplace_back(override_lib);
				}
				else
				{
#if defined(RHENIUM_SYSTEM_LIB_DIR)
					candidates.emplace_back(std::string(RHENIUM_SYSTEM_LIB_DIR) + "/libclang.so");
#endif
					candidates.emplace_back("libclang.so");
					candidates.emplace_back("libclang.so.22.1");
					candidates.emplace_back("libclang.so.22");
					candidates.emplace_back("libclang.so.21");
				}
				std::ostringstream failures;
				for (const std::string& candidate: candidates)
				{
					void* lib = dlopen(candidate.c_str(), RTLD_NOW | RTLD_LOCAL);
					if (!lib)
					{
						const char* err = dlerror();
						failures << candidate << ": " << (err ? err : "unable to load") << '\n';
						continue;
					}
					bool        complete = true;
					std::string sym_err;
#define RHENIUM_LOAD_CLANG_FN(name)                                                               \
	if (complete && !ResolveSymbol(lib, #name, name, sym_err))                                     \
		complete = false;
					RHENIUM_LIBCLANG_C_API_FUNCTIONS(RHENIUM_LOAD_CLANG_FN)
#undef RHENIUM_LOAD_CLANG_FN
					if (complete)
					{
						m_library = lib;
						return;
					}
					failures << candidate << ": " << sym_err << '\n';
					dlclose(lib);
				}
				m_error = "unable to load libclang\n" + failures.str();
			}

			void*          m_library = nullptr;
			std::once_flag m_once;
			std::string    m_error;
		};

		DynamicLibClangApi& LibClang()
		{
			static DynamicLibClangApi api;
			return api;
		}

		std::string ToStdString(CXString cx)
		{
			const char* raw = LibClang().clang_getCString(cx);
			std::string out = raw ? raw : "";
			LibClang().clang_disposeString(cx);
			return out;
		}

		std::string DefaultTargetTriple()
		{
#if defined(__aarch64__)
			return "aarch64-unknown-linux-gnu";
#elif defined(__x86_64__)
			return "x86_64-unknown-linux-gnu";
#else
			return "unknown-unknown-linux-gnu";
#endif
		}

		std::string FindClangBuiltinIncludeDir()
		{
			namespace fs = std::filesystem;
			std::vector<std::string> roots;
#if defined(RHENIUM_SYSTEM_LIB_DIR)
			roots.emplace_back(std::string(RHENIUM_SYSTEM_LIB_DIR) + "/clang");
#endif
			roots.emplace_back("/usr/lib/clang");
			roots.emplace_back("/usr/lib64/clang");
			for (const std::string& root: roots)
			{
				std::error_code ec;
				if (!fs::is_directory(root, ec))
					continue;
				std::vector<std::string> dirs;
				for (const auto& entry: fs::directory_iterator(root, ec))
				{
					if (!entry.is_directory(ec))
						continue;
					const fs::path inc = entry.path() / "include";
					if (fs::is_directory(inc, ec))
						dirs.push_back(inc.string());
				}
				if (!dirs.empty())
				{
					std::sort(dirs.begin(), dirs.end());
					return dirs.back();
				}
			}
			return {};
		}

		void AddImportError(
			std::vector<Diagnostic>& diagnostics,
			std::string              message,
			std::string              detail = {},
			SourceSpan               span   = {}
		)
		{
			diagnostics.push_back(Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Driver,
				span,
				std::move(message),
				std::move(detail),
			});
		}

		bool IsRheniumReservedParamName(std::string_view name)
		{
			if (name.empty())
				return true;
			return Lexer::ClassifyIdentifier(name) != TokenKind::Identifier;
		}

		std::string FormatTypeSyntax(const TypeSyntax& type)
		{
			switch (type.kind)
			{
				case TypeSyntax::Kind::Named: return type.name;
				case TypeSyntax::Kind::Array:
					return (type.element ? FormatTypeSyntax(*type.element) : "<err>") + "["
					     + std::to_string(type.array_length) + "]";
				case TypeSyntax::Kind::Slice:
					return std::string(type.is_const ? "const " : "")
					     + (type.element ? FormatTypeSyntax(*type.element) : "<err>") + "[]";
				case TypeSyntax::Kind::Pointer:
					return std::string(type.is_const ? "const " : "")
					     + (type.element ? FormatTypeSyntax(*type.element) : "<err>") + "*";
			}
			return "<err>";
		}

		std::string FormatModuleSummary(
			const Module&            module,
			const std::string&       target_triple,
			const InterfaceMetadata& metadata
		)
		{
			std::ostringstream out;
			out << "// Generated by rhenium-c-import for target " << target_triple << "\n";
			for (const std::string& lib: metadata.link_libraries)
				out << "// link: -l" << lib << "\n";
			for (const std::string& obj: metadata.link_objects)
				out << "// shim: " << obj << "\n";
			out << "module " << module.name << ";\n\n";
			for (const auto& decl: module.declarations)
			{
				if (!decl)
					continue;
				switch (decl->kind)
				{
					case Decl::Kind::Struct:
						if (decl->structure && decl->structure->is_opaque)
							out << "pub extern struct " << decl->structure->name << ";\n";
						break;
					case Decl::Kind::TypeAlias:
						if (decl->type_alias)
							out << "pub type " << decl->type_alias->name << " = "
							    << FormatTypeSyntax(decl->type_alias->base_type) << ";\n";
						break;
					case Decl::Kind::Enum:
						if (decl->enumeration)
						{
							out << "pub enum " << decl->enumeration->name << " : "
							    << FormatTypeSyntax(decl->enumeration->underlying_type) << " {";
							for (std::size_t i = 0; i < decl->enumeration->cases.size(); ++i)
							{
								const EnumCase& c = decl->enumeration->cases[i];
								out << (i == 0 ? " " : ", ") << c.name;
								if (c.value)
								{
									out << " = ";
									if (c.value->kind == Expr::Kind::Unary && c.value->first)
										out << c.value->text << c.value->first->text;
									else
										out << c.value->text;
								}
							}
							out << " }\n";
						}
						break;
					case Decl::Kind::Global:
						if (decl->global)
						{
							out << "pub const " << FormatTypeSyntax(decl->global->type) << " "
							    << decl->global->name;
							if (decl->global->value)
							{
								out << " = ";
								if (decl->global->value->kind == Expr::Kind::Unary
								    && decl->global->value->first)
									out << decl->global->value->text
									    << decl->global->value->first->text;
								else
									out << decl->global->value->text;
							}
							out << ";\n";
						}
						break;
					case Decl::Kind::Function:
						if (decl->function)
						{
							const FunctionDecl& fn = *decl->function;
							out << "pub extern unsafe " << FormatTypeSyntax(fn.return_type) << " "
							    << fn.name << "(";
							for (std::size_t i = 0; i < fn.parameters.size(); ++i)
							{
								const Parameter& p = fn.parameters[i];
								if (i != 0)
									out << ", ";
								if (p.noalias)
									out << "noalias ";
								out << FormatTypeSyntax(p.type) << " " << p.name;
							}
							out << ");\n";
						}
						break;
					default: break;
				}
			}
			return out.str();
		}

		class SpecParser
		{
		public:
			explicit SpecParser(std::string_view text, std::vector<Diagnostic>& diagnostics)
				: m_text(text)
				, m_diagnostics(diagnostics)
			{}

			bool Parse(CApiSpec& out)
			{
				SkipWhitespaceAndComments();
				if (!ConsumeWord("c_api"))
				{
					AddImportError(
						m_diagnostics,
						"expected `c_api <module.name> { ... }` at start of C API specification"
					);
					return false;
				}
				SkipWhitespaceAndComments();
				out.module_name = ParseDottedName();
				if (out.module_name.empty())
				{
					AddImportError(m_diagnostics, "expected module name after `c_api`");
					return false;
				}
				SkipWhitespaceAndComments();
				if (!ConsumeChar('{'))
				{
					AddImportError(m_diagnostics, "expected `{` after `c_api` module name");
					return false;
				}
				for (;;)
				{
					SkipWhitespaceAndComments();
					if (AtEnd())
					{
						AddImportError(m_diagnostics, "unterminated `c_api` block (missing `}`)");
						return false;
					}
					if (ConsumeChar('}'))
					{
						SkipWhitespaceAndComments();
						ConsumeChar(';');
						break;
					}
					const std::string directive = ParseIdent();
					if (directive.empty())
					{
						AddImportError(
							m_diagnostics,
							"expected directive (`header`, `import`, `link`, `shim`, `define`, or "
							"`include_dir`) inside `c_api` block"
						);
						return false;
					}
					if (directive == "header")
					{
						auto val = ParseStringLiteral();
						if (!val || !ExpectSemicolon("`header`"))
							return false;
						out.headers.push_back(std::move(*val));
					}
					else if (directive == "link")
					{
						auto val = ParseStringLiteral();
						if (!val || !ExpectSemicolon("`link`"))
							return false;
						out.link_libraries.push_back(std::move(*val));
					}
					else if (directive == "shim")
					{
						auto val = ParseStringLiteral();
						if (!val || !ExpectSemicolon("`shim`"))
							return false;
						out.link_objects.push_back(std::move(*val));
					}
					else if (directive == "define")
					{
						auto val = ParseStringLiteral();
						if (!val || !ExpectSemicolon("`define`"))
							return false;
						out.defines.push_back(std::move(*val));
					}
					else if (directive == "include_dir")
					{
						auto val = ParseStringLiteral();
						if (!val || !ExpectSemicolon("`include_dir`"))
							return false;
						out.include_dirs.push_back(std::move(*val));
					}
					else if (directive == "import")
					{
						bool any = false;
						for (;;)
						{
							SkipWhitespaceAndComments();
							const std::string sym = ParseIdent();
							if (sym.empty())
							{
								AddImportError(
									m_diagnostics,
									"expected symbol identifier in `import` allowlist"
								);
								return false;
							}
							out.imports.push_back(sym);
							any = true;
							SkipWhitespaceAndComments();
							if (!ConsumeChar(','))
								break;
						}
						if (!any || !ExpectSemicolon("`import`"))
							return false;
					}
					else
					{
						AddImportError(
							m_diagnostics,
							"unknown `c_api` directive `" + directive + "`"
						);
						return false;
					}
				}
				SkipWhitespaceAndComments();
				if (!AtEnd())
				{
					AddImportError(m_diagnostics, "unexpected trailing content after `c_api` block");
					return false;
				}
				if (out.headers.empty())
				{
					AddImportError(
						m_diagnostics,
						"`c_api` specification must declare at least one `header`"
					);
					return false;
				}
				if (out.imports.empty())
				{
					AddImportError(
						m_diagnostics,
						"`c_api` specification requires an explicit `import` symbol allowlist"
					);
					return false;
				}
				return true;
			}

		private:
			bool AtEnd() const { return m_pos >= m_text.size(); }

			void SkipWhitespaceAndComments()
			{
				while (!AtEnd())
				{
					const char c = m_text[m_pos];
					if (std::isspace(static_cast<unsigned char>(c)) != 0)
					{
						++m_pos;
						continue;
					}
					if (c == '/' && m_pos + 1 < m_text.size() && m_text[m_pos + 1] == '/')
					{
						m_pos += 2;
						while (!AtEnd() && m_text[m_pos] != '\n')
							++m_pos;
						continue;
					}
					if (c == '/' && m_pos + 1 < m_text.size() && m_text[m_pos + 1] == '*')
					{
						m_pos += 2;
						while (m_pos + 1 < m_text.size()
						       && !(m_text[m_pos] == '*' && m_text[m_pos + 1] == '/'))
							++m_pos;
						if (m_pos + 1 < m_text.size())
							m_pos += 2;
						continue;
					}
					break;
				}
			}

			bool ConsumeChar(char expected)
			{
				if (!AtEnd() && m_text[m_pos] == expected)
				{
					++m_pos;
					return true;
				}
				return false;
			}

			bool ExpectSemicolon(const char* ctx)
			{
				SkipWhitespaceAndComments();
				if (!ConsumeChar(';'))
				{
					AddImportError(m_diagnostics, std::string("expected `;` after ") + ctx);
					return false;
				}
				return true;
			}

			std::string ParseIdent()
			{
				SkipWhitespaceAndComments();
				const std::size_t start = m_pos;
				if (AtEnd()
				    || (m_text[m_pos] != '_'
				        && std::isalpha(static_cast<unsigned char>(m_text[m_pos])) == 0))
					return {};
				++m_pos;
				while (!AtEnd()
				       && (m_text[m_pos] == '_'
				           || std::isalnum(static_cast<unsigned char>(m_text[m_pos])) != 0))
					++m_pos;
				return std::string(m_text.substr(start, m_pos - start));
			}

			bool ConsumeWord(std::string_view word)
			{
				const std::size_t saved = m_pos;
				if (ParseIdent() == word)
					return true;
				m_pos = saved;
				return false;
			}

			std::string ParseDottedName()
			{
				std::string name = ParseIdent();
				if (name.empty())
					return {};
				while (ConsumeChar('.'))
				{
					const std::string part = ParseIdent();
					if (part.empty())
						return {};
					name += '.';
					name += part;
				}
				return name;
			}

			std::optional<std::string> ParseStringLiteral()
			{
				SkipWhitespaceAndComments();
				if (!ConsumeChar('"'))
				{
					AddImportError(m_diagnostics, "expected quoted string literal");
					return std::nullopt;
				}
				std::string value;
				while (!AtEnd() && m_text[m_pos] != '"')
				{
					if (m_text[m_pos] == '\\' && m_pos + 1 < m_text.size())
					{
						++m_pos;
						value.push_back(m_text[m_pos++]);
					}
					else
					{
						value.push_back(m_text[m_pos++]);
					}
				}
				if (!ConsumeChar('"'))
				{
					AddImportError(m_diagnostics, "unterminated string literal in `c_api` spec");
					return std::nullopt;
				}
				return value;
			}

			std::string_view         m_text;
			std::size_t              m_pos = 0;
			std::vector<Diagnostic>& m_diagnostics;
		};

		struct CollectedDecls
		{
			std::unordered_map<std::string, CXCursor> records;
			std::unordered_map<std::string, CXCursor> typedefs;
			std::unordered_map<std::string, CXCursor> enums;
			std::unordered_map<std::string, CXCursor> functions;
			std::unordered_set<std::string>           static_inline_functions;
			std::unordered_set<std::string>           object_macros;
		};

		CXChildVisitResult CollectTopLevelVisitor(
			CXCursor     cursor,
			CXCursor     parent,
			CXClientData client_data
		)
		{
			(void)parent;
			auto*              collected = static_cast<CollectedDecls*>(client_data);
			const CXCursorKind kind      = LibClang().clang_getCursorKind(cursor);
			const std::string  spelling  = ToStdString(LibClang().clang_getCursorSpelling(cursor));
			if (spelling.empty())
				return CXChildVisit_Continue;
			if (kind == CXCursor_StructDecl || kind == CXCursor_UnionDecl)
			{
				collected->records[spelling] = cursor;
			}
			else if (kind == CXCursor_TypedefDecl)
			{
				collected->typedefs[spelling] = cursor;
			}
			else if (kind == CXCursor_EnumDecl)
			{
				collected->enums[spelling] = cursor;
			}
			else if (kind == CXCursor_MacroDefinition)
			{
				if (LibClang().clang_Cursor_isMacroFunctionLike(cursor) == 0)
					collected->object_macros.insert(spelling);
			}
			else if (kind == CXCursor_FunctionDecl)
			{
				const bool is_static_or_inline =
					LibClang().clang_Cursor_getStorageClass(cursor) == CX_SC_Static
					|| LibClang().clang_Cursor_isFunctionInlined(cursor) != 0;
				if (is_static_or_inline)
				{
					collected->static_inline_functions.insert(spelling);
				}
				else
				{
					collected->static_inline_functions.erase(spelling);
					// Prefer a prototype with named arguments over an earlier forward decl if seen.
					auto it = collected->functions.find(spelling);
					if (it == collected->functions.end()
					    || LibClang().clang_Cursor_getNumArguments(cursor) > 0)
						collected->functions[spelling] = cursor;
				}
			}
			return CXChildVisit_Continue;
		}

		struct EnumCollector
		{
			std::vector<std::pair<std::string, std::int64_t>> signed_cases;
			std::vector<std::pair<std::string, std::uint64_t>> unsigned_cases;
			bool                                              is_unsigned = false;
		};

		CXChildVisitResult CollectEnumCasesVisitor(
			CXCursor     cursor,
			CXCursor     parent,
			CXClientData client_data
		)
		{
			(void)parent;
			if (LibClang().clang_getCursorKind(cursor) != CXCursor_EnumConstantDecl)
				return CXChildVisit_Continue;
			auto*             out  = static_cast<EnumCollector*>(client_data);
			const std::string name = ToStdString(LibClang().clang_getCursorSpelling(cursor));
			if (out->is_unsigned)
				out->unsigned_cases.emplace_back(
					name,
					static_cast<std::uint64_t>(
						LibClang().clang_getEnumConstantDeclUnsignedValue(cursor)
					)
				);
			else
				out->signed_cases.emplace_back(
					name,
					static_cast<std::int64_t>(LibClang().clang_getEnumConstantDeclValue(cursor))
				);
			return CXChildVisit_Continue;
		}

		std::optional<std::string> ScalarRheniumTypeName(CXType canonical, bool& is_signed_out)
		{
			is_signed_out = false;
			switch (canonical.kind)
			{
				case CXType_Bool: return "bool";
				case CXType_Char_S:
				case CXType_SChar: is_signed_out = true; return "i8";
				case CXType_Char_U:
				case CXType_UChar: return "u8";
				case CXType_Short:
				case CXType_Int:
				case CXType_Long:
				case CXType_LongLong:
					{
						is_signed_out = true;
						const long long sz = LibClang().clang_Type_getSizeOf(canonical);
						if (sz == 1)
							return "i8";
						if (sz == 2)
							return "i16";
						if (sz == 4)
							return "i32";
						if (sz == 8)
							return "i64";
						return std::nullopt;
					}
				case CXType_UShort:
				case CXType_UInt:
				case CXType_ULong:
				case CXType_ULongLong:
					{
						const long long sz = LibClang().clang_Type_getSizeOf(canonical);
						if (sz == 1)
							return "u8";
						if (sz == 2)
							return "u16";
						if (sz == 4)
							return "u32";
						if (sz == 8)
							return "u64";
						return std::nullopt;
					}
				case CXType_Float: return "float32";
				case CXType_Double: return "float64";
				default: return std::nullopt;
			}
		}

		std::optional<TypeSyntax> LowerCType(
			CXType                                             type,
			bool                                               allow_void,
			const std::unordered_map<std::string, std::string>& opaque_record_map,
			const std::unordered_set<std::string>&             imported_enums,
			const std::unordered_set<std::string>&             imported_aliases,
			std::string&                                       error_out
		)
		{
			const CXType canonical = LibClang().clang_getCanonicalType(type);
			if (LibClang().clang_isVolatileQualifiedType(type) != 0
			    || LibClang().clang_isVolatileQualifiedType(canonical) != 0)
			{
				error_out = "`volatile`-qualified C type is not supported in the narrow ABI "
				            "subset; wrap hardware/MMIO accesses in a C shim";
				return std::nullopt;
			}
			if (type.kind == CXType_Atomic || canonical.kind == CXType_Atomic)
			{
				error_out = "`_Atomic` C type is not supported in the narrow ABI subset; wrap "
				            "atomic operations in a C shim";
				return std::nullopt;
			}

			// Preserve allowlisted typedef names (e.g., `DIR` -> `DIR`, `size_t` -> `u64`).
			if (type.kind == CXType_Typedef)
			{
				const std::string td_name =
					ToStdString(LibClang().clang_getCursorSpelling(
						LibClang().clang_getTypeDeclaration(type)
					));
				if (opaque_record_map.count(td_name) != 0)
				{
					error_out = "by-value C struct/union `" + td_name
					          + "` is not in the narrow ABI subset; pass/return a pointer or wrap "
					            "in a C shim";
					return std::nullopt;
				}
				if (imported_aliases.count(td_name) != 0 || imported_enums.count(td_name) != 0)
					return TypeSyntax::Named(td_name, SourceSpan{});
			}

			if (canonical.kind == CXType_Void)
			{
				if (allow_void)
					return TypeSyntax::Named("void", SourceSpan{});
				error_out = "unexpected `void` parameter type";
				return std::nullopt;
			}
			bool is_signed = false;
			if (auto scalar = ScalarRheniumTypeName(canonical, is_signed))
				return TypeSyntax::Named(*scalar, SourceSpan{});

			if (canonical.kind == CXType_Enum)
			{
				const std::string ename =
					ToStdString(LibClang().clang_getCursorSpelling(
						LibClang().clang_getTypeDeclaration(canonical)
					));
				if (!ename.empty() && imported_enums.count(ename) != 0)
					return TypeSyntax::Named(ename, SourceSpan{});
				// Otherwise decay to exact underlying integer type.
				const CXType int_ty = LibClang().clang_getEnumDeclIntegerType(
					LibClang().clang_getTypeDeclaration(canonical)
				);
				if (auto underlying =
				        ScalarRheniumTypeName(LibClang().clang_getCanonicalType(int_ty), is_signed))
					return TypeSyntax::Named(*underlying, SourceSpan{});
				error_out = "unsupported C enum underlying type";
				return std::nullopt;
			}

			if (canonical.kind == CXType_Record)
			{
				const std::string rname =
					ToStdString(LibClang().clang_getCursorSpelling(
						LibClang().clang_getTypeDeclaration(canonical)
					));
				error_out = "by-value C struct/union `" + (rname.empty() ? "<anonymous>" : rname)
				          + "` is not in the narrow ABI subset; wrap aggregate signatures in a C "
				            "shim";
				return std::nullopt;
			}

			if (canonical.kind == CXType_Pointer)
			{
				// Inspect un-canonicalized pointee first so `DIR*` maps to `DIR*` even when
				// `typedef struct __dirstream DIR;`!
				const CXType raw_pointee =
					type.kind == CXType_Pointer ? LibClang().clang_getPointeeType(type)
					                            : LibClang().clang_getPointeeType(canonical);
				const CXType canon_pointee = LibClang().clang_getCanonicalType(raw_pointee);
				if (LibClang().clang_isVolatileQualifiedType(raw_pointee) != 0
				    || LibClang().clang_isVolatileQualifiedType(canon_pointee) != 0)
				{
					error_out = "pointer to `volatile`-qualified C type is not supported in the "
					            "narrow ABI subset; wrap accesses in a C shim";
					return std::nullopt;
				}
				if (raw_pointee.kind == CXType_Atomic || canon_pointee.kind == CXType_Atomic)
				{
					error_out = "pointer to `_Atomic` C type is not supported in the narrow ABI "
					            "subset; wrap atomic operations in a C shim";
					return std::nullopt;
				}
				const bool   is_const      = LibClang().clang_isConstQualifiedType(raw_pointee) != 0
				                        || LibClang().clang_isConstQualifiedType(canon_pointee) != 0;

				if (canon_pointee.kind == CXType_FunctionProto
				    || canon_pointee.kind == CXType_FunctionNoProto)
				{
					error_out =
						"function-pointer callback type is not in the narrow ABI subset";
					return std::nullopt;
				}
				if (canon_pointee.kind == CXType_Void)
				{
					TypeSyntax ptr;
					ptr.kind     = TypeSyntax::Kind::Pointer;
					ptr.is_const = is_const;
					ptr.element  = std::make_unique<TypeSyntax>(
                        TypeSyntax::Named("c_void", SourceSpan{})
                    );
					return ptr;
				}
				if (canon_pointee.kind == CXType_Record)
				{
					std::string chosen_name;
					if (raw_pointee.kind == CXType_Typedef)
					{
						const std::string td =
							ToStdString(LibClang().clang_getCursorSpelling(
								LibClang().clang_getTypeDeclaration(raw_pointee)
							));
						if (const auto it = opaque_record_map.find(td);
						    it != opaque_record_map.end())
							chosen_name = it->second;
					}
					if (chosen_name.empty())
					{
						const std::string rec =
							ToStdString(LibClang().clang_getCursorSpelling(
								LibClang().clang_getTypeDeclaration(canon_pointee)
							));
						if (const auto it = opaque_record_map.find(rec);
						    it != opaque_record_map.end())
							chosen_name = it->second;
						else
						{
							error_out = "pointer references C record `"
							          + (rec.empty() ? "<anonymous>" : rec)
							          + "` which is not listed in the `import` allowlist";
							return std::nullopt;
						}
					}
					TypeSyntax ptr;
					ptr.kind     = TypeSyntax::Kind::Pointer;
					ptr.is_const = is_const;
					ptr.element  = std::make_unique<TypeSyntax>(
                        TypeSyntax::Named(chosen_name, SourceSpan{})
                    );
					return ptr;
				}
				auto inner = LowerCType(
					raw_pointee,
					false,
					opaque_record_map,
					imported_enums,
					imported_aliases,
					error_out
				);
				if (!inner)
					return std::nullopt;
				TypeSyntax ptr;
				ptr.kind     = TypeSyntax::Kind::Pointer;
				ptr.is_const = is_const;
				ptr.element  = std::make_unique<TypeSyntax>(std::move(*inner));
				return ptr;
			}

			error_out = "unsupported C type in narrow ABI subset (kind "
			          + std::to_string(static_cast<int>(canonical.kind)) + ")";
			return std::nullopt;
		}
	}  // namespace

	bool ParseCApiSpec(
		std::string_view         text,
		CApiSpec&                out,
		std::vector<Diagnostic>& diagnostics
	)
	{
		SpecParser parser(text, diagnostics);
		return parser.Parse(out);
	}

	CImportResult ImportCApi(const CApiSpec& spec, const CImportOptions& options)
	{
		CImportResult result;
		std::string   load_err;
		if (!LibClang().EnsureLoaded(load_err))
		{
			AddImportError(result.diagnostics, "failed to load libclang", load_err);
			return result;
		}

		const std::string target =
			options.target_triple.empty() ? DefaultTargetTriple() : options.target_triple;
		result.target_triple = target;

		std::ostringstream umbrella;
		for (const std::string& header: spec.headers)
		{
			if (!header.empty() && (header.front() == '<' || header.front() == '"'))
				umbrella << "#include " << header << "\n";
			else
				umbrella << "#include <" << header << ">\n";
		}
		const std::string umbrella_src = umbrella.str();
		const std::string virtual_name = "__rhenium_c_import.c";

		std::vector<std::string> clang_args = {
			"-x",
			"c",
			"-std=c11",
			"--target=" + target,
		};
		if (!options.sysroot.empty())
			clang_args.push_back("--sysroot=" + options.sysroot);
		if (const std::string builtin_inc = FindClangBuiltinIncludeDir(); !builtin_inc.empty())
		{
			clang_args.push_back("-isystem");
			clang_args.push_back(builtin_inc);
		}
		for (const std::string& inc: spec.include_dirs)
		{
			clang_args.push_back("-I");
			clang_args.push_back(inc);
		}
		for (const std::string& inc: options.extra_include_dirs)
		{
			clang_args.push_back("-I");
			clang_args.push_back(inc);
		}
		for (const std::string& def: spec.defines)
			clang_args.push_back("-D" + def);
		for (const std::string& def: options.extra_defines)
			clang_args.push_back("-D" + def);

		std::vector<const char*> c_argv;
		c_argv.reserve(clang_args.size());
		for (const std::string& arg: clang_args)
			c_argv.push_back(arg.c_str());

		CXUnsavedFile unsaved{};
		unsaved.Filename = virtual_name.c_str();
		unsaved.Contents = umbrella_src.c_str();
		unsaved.Length   = static_cast<unsigned long>(umbrella_src.size());

		CXIndex           index = LibClang().clang_createIndex(0, 0);
		CXTranslationUnit tu    = nullptr;
		const CXErrorCode parse_rc = LibClang().clang_parseTranslationUnit2(
			index,
			virtual_name.c_str(),
			c_argv.data(),
			static_cast<int>(c_argv.size()),
			&unsaved,
			1,
			CXTranslationUnit_DetailedPreprocessingRecord,
			&tu
		);
		if (parse_rc != CXError_Success || tu == nullptr)
		{
			AddImportError(
				result.diagnostics,
				"libclang failed to parse C headers for `" + spec.module_name + "`",
				"CXErrorCode = " + std::to_string(static_cast<int>(parse_rc))
			);
			LibClang().clang_disposeIndex(index);
			return result;
		}

		const unsigned num_diags = LibClang().clang_getNumDiagnostics(tu);
		for (unsigned i = 0; i < num_diags; ++i)
		{
			CXDiagnostic           diag = LibClang().clang_getDiagnostic(tu, i);
			const CXDiagnosticSeverity sev = LibClang().clang_getDiagnosticSeverity(diag);
			if (sev == CXDiagnostic_Error || sev == CXDiagnostic_Fatal)
			{
				const std::string formatted = ToStdString(LibClang().clang_formatDiagnostic(
					diag,
					LibClang().clang_defaultDiagnosticDisplayOptions()
				));
				AddImportError(result.diagnostics, "C header parse error", formatted);
			}
			LibClang().clang_disposeDiagnostic(diag);
		}
		if (HasErrors(result.diagnostics))
		{
			LibClang().clang_disposeTranslationUnit(tu);
			LibClang().clang_disposeIndex(index);
			return result;
		}

		CollectedDecls collected;
		LibClang().clang_visitChildren(
			LibClang().clang_getTranslationUnitCursor(tu),
			CollectTopLevelVisitor,
			&collected
		);

		// First pass over allowlist: register opaque records, enums, and scalar typedef aliases
		// so functions in the second pass can reference them cleanly.
		auto module  = std::make_unique<Module>();
		module->name = spec.module_name;

		std::unordered_map<std::string, std::string> opaque_record_map;
		std::unordered_set<std::string>              imported_enums;
		std::unordered_set<std::string>              imported_aliases;
		std::vector<std::string>                     function_imports;
		std::vector<std::string>                     macro_imports;
		std::unordered_set<std::string>              seen_imports;

		for (const std::string& sym: spec.imports)
		{
			if (!seen_imports.insert(sym).second)
				continue;

			// 1. Typedef (may alias a record like `typedef struct __dirstream DIR;`, an enum, or a scalar).
			if (const auto td_it = collected.typedefs.find(sym); td_it != collected.typedefs.end())
			{
				const CXType under =
					LibClang().clang_getTypedefDeclUnderlyingType(td_it->second);
				const CXType canon = LibClang().clang_getCanonicalType(under);
				if (canon.kind == CXType_Record)
				{
					opaque_record_map[sym] = sym;
					const std::string rec_name = ToStdString(
						LibClang().clang_getCursorSpelling(LibClang().clang_getTypeDeclaration(canon))
					);
					if (!rec_name.empty())
						opaque_record_map[rec_name] = sym;
					auto s       = std::make_unique<StructDecl>();
					s->name      = sym;
					s->is_pub    = true;
					s->is_opaque = true;
					auto d       = std::make_unique<Decl>();
					d->kind      = Decl::Kind::Struct;
					d->structure = std::move(s);
					module->declarations.push_back(std::move(d));
					continue;
				}
				if (canon.kind == CXType_Enum)
				{
					CXCursor   enum_cur = LibClang().clang_getTypeDeclaration(canon);
					CXType     int_ty   = LibClang().clang_getEnumDeclIntegerType(enum_cur);
					bool       is_signed = false;
					const auto underlying =
						ScalarRheniumTypeName(LibClang().clang_getCanonicalType(int_ty), is_signed);
					if (!underlying)
					{
						AddImportError(
							result.diagnostics,
							"unsupported enum underlying type for `" + sym + "`"
						);
						continue;
					}
					EnumCollector ec;
					ec.is_unsigned = !is_signed;
					LibClang().clang_visitChildren(enum_cur, CollectEnumCasesVisitor, &ec);
					auto e             = std::make_unique<EnumDecl>();
					e->name            = sym;
					e->is_pub          = true;
					e->underlying_type = TypeSyntax::Named(*underlying, SourceSpan{});
					if (ec.is_unsigned)
					{
						for (const auto& [cname, cval]: ec.unsigned_cases)
						{
							EnumCase item;
							item.name = cname;
							auto expr = std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
							expr->integer_value         = cval;
							expr->integer_literal_valid = true;
							expr->text                  = std::to_string(cval);
							expr->integer_suffix_offset =
								static_cast<std::uint32_t>(expr->text.size());
							item.value = std::move(expr);
							e->cases.push_back(std::move(item));
						}
					}
					else
					{
						for (const auto& [cname, cval]: ec.signed_cases)
						{
							EnumCase item;
							item.name = cname;
							if (cval < 0)
							{
								const std::uint64_t mag =
									std::uint64_t{0} - static_cast<std::uint64_t>(cval);
								auto lit =
									std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
								lit->integer_value         = mag;
								lit->integer_literal_valid = true;
								lit->text                  = std::to_string(mag);
								lit->integer_suffix_offset =
									static_cast<std::uint32_t>(lit->text.size());
								auto neg   = std::make_unique<Expr>(Expr::Kind::Unary, SourceSpan{});
								neg->text  = "-";
								neg->first = std::move(lit);
								item.value = std::move(neg);
							}
							else
							{
								auto expr =
									std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
								expr->integer_value         = static_cast<std::uint64_t>(cval);
								expr->integer_literal_valid = true;
								expr->text                  = std::to_string(cval);
								expr->integer_suffix_offset =
									static_cast<std::uint32_t>(expr->text.size());
								item.value = std::move(expr);
							}
							e->cases.push_back(std::move(item));
						}
					}
					imported_enums.insert(sym);
					auto d         = std::make_unique<Decl>();
					d->kind        = Decl::Kind::Enum;
					d->enumeration = std::move(e);
					module->declarations.push_back(std::move(d));
					continue;
				}
				bool       is_signed = false;
				const auto scalar    = ScalarRheniumTypeName(canon, is_signed);
				if (scalar)
				{
					auto a       = std::make_unique<TypeAliasDecl>();
					a->name      = sym;
					a->is_pub    = true;
					a->base_type = TypeSyntax::Named(*scalar, SourceSpan{});
					imported_aliases.insert(sym);
					auto d        = std::make_unique<Decl>();
					d->kind       = Decl::Kind::TypeAlias;
					d->type_alias = std::move(a);
					module->declarations.push_back(std::move(d));
					continue;
				}
				AddImportError(
					result.diagnostics,
					"unsupported C typedef `" + sym + "` in narrow ABI subset"
				);
				continue;
			}

			// 2. Named C struct/union tag (e.g. `dirent`).
			if (const auto rec_it = collected.records.find(sym); rec_it != collected.records.end())
			{
				opaque_record_map[sym] = sym;
				auto s                 = std::make_unique<StructDecl>();
				s->name                = sym;
				s->is_pub              = true;
				s->is_opaque           = true;
				auto d                 = std::make_unique<Decl>();
				d->kind                = Decl::Kind::Struct;
				d->structure           = std::move(s);
				module->declarations.push_back(std::move(d));
				continue;
			}

			// 3. Named C enum tag.
			if (const auto en_it = collected.enums.find(sym); en_it != collected.enums.end())
			{
				CXType     int_ty    = LibClang().clang_getEnumDeclIntegerType(en_it->second);
				bool       is_signed = false;
				const auto underlying =
					ScalarRheniumTypeName(LibClang().clang_getCanonicalType(int_ty), is_signed);
				if (!underlying)
				{
					AddImportError(
						result.diagnostics,
						"unsupported enum underlying type for `" + sym + "`"
					);
					continue;
				}
				EnumCollector ec;
				ec.is_unsigned = !is_signed;
				LibClang().clang_visitChildren(en_it->second, CollectEnumCasesVisitor, &ec);
				auto e             = std::make_unique<EnumDecl>();
				e->name            = sym;
				e->is_pub          = true;
				e->underlying_type = TypeSyntax::Named(*underlying, SourceSpan{});
				if (ec.is_unsigned)
				{
					for (const auto& [cname, cval]: ec.unsigned_cases)
					{
						EnumCase item;
						item.name = cname;
						auto expr = std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
						expr->integer_value         = cval;
						expr->integer_literal_valid = true;
						expr->text                  = std::to_string(cval);
						expr->integer_suffix_offset = static_cast<std::uint32_t>(expr->text.size());
						item.value                  = std::move(expr);
						e->cases.push_back(std::move(item));
					}
				}
				else
				{
					for (const auto& [cname, cval]: ec.signed_cases)
					{
						EnumCase item;
						item.name = cname;
						if (cval < 0)
						{
							const std::uint64_t mag =
								std::uint64_t{0} - static_cast<std::uint64_t>(cval);
							auto lit = std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
							lit->integer_value         = mag;
							lit->integer_literal_valid = true;
							lit->text                  = std::to_string(mag);
							lit->integer_suffix_offset =
								static_cast<std::uint32_t>(lit->text.size());
							auto neg   = std::make_unique<Expr>(Expr::Kind::Unary, SourceSpan{});
							neg->text  = "-";
							neg->first = std::move(lit);
							item.value = std::move(neg);
						}
						else
						{
							auto expr = std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
							expr->integer_value         = static_cast<std::uint64_t>(cval);
							expr->integer_literal_valid = true;
							expr->text                  = std::to_string(cval);
							expr->integer_suffix_offset =
								static_cast<std::uint32_t>(expr->text.size());
							item.value = std::move(expr);
						}
						e->cases.push_back(std::move(item));
					}
				}
				imported_enums.insert(sym);
				auto d         = std::make_unique<Decl>();
				d->kind        = Decl::Kind::Enum;
				d->enumeration = std::move(e);
				module->declarations.push_back(std::move(d));
				continue;
			}

			// 4. Function declaration (deferred to second pass after types are registered).
			if (collected.functions.count(sym) != 0)
			{
				function_imports.push_back(sym);
				continue;
			}

			if (collected.static_inline_functions.count(sym) != 0)
			{
				AddImportError(
					result.diagnostics,
					"cannot directly import `static inline` C function `" + sym + "`",
					"inline/static C functions have no external link symbol; wrap `" + sym
						+ "` in a non-static C shim function"
				);
				continue;
			}

			// 5. Object-like C preprocessor integer macro constant (e.g. `#define Z_OK 0`).
			if (collected.object_macros.count(sym) != 0)
			{
				macro_imports.push_back(sym);
				continue;
			}

			AddImportError(
				result.diagnostics,
				"requested C symbol `" + sym + "` was not found in the specified headers"
			);
		}

		// Evaluate requested object-like integer macros via a clean libclang probe so
		// arbitrary C constant expressions (`(1 << 4) | 2`, `((int)-1)`, nested macros)
		// resolve with exact target ABI semantics.
		if (!macro_imports.empty())
		{
			std::ostringstream macro_src;
			macro_src << umbrella_src << "\n";
			for (std::size_t mi = 0; mi < macro_imports.size(); ++mi)
				macro_src << "static const __auto_type __rhn_macro_val_" << mi << " = ("
				          << macro_imports[mi] << ");\n";
			const std::string macro_text = macro_src.str();
			CXUnsavedFile     macro_unsaved{};
			macro_unsaved.Filename = virtual_name.c_str();
			macro_unsaved.Contents = macro_text.c_str();
			macro_unsaved.Length   = static_cast<unsigned long>(macro_text.size());
			CXTranslationUnit macro_tu = nullptr;
			const CXErrorCode mrc      = LibClang().clang_parseTranslationUnit2(
                index,
                virtual_name.c_str(),
                c_argv.data(),
                static_cast<int>(c_argv.size()),
                &macro_unsaved,
                1,
                CXTranslationUnit_None,
                &macro_tu
            );
			struct MacroEvalCollector
			{
				std::unordered_map<std::string, std::pair<bool, std::uint64_t>> values;
				std::unordered_set<std::string>                                 too_wide;
			};
			MacroEvalCollector mec;
			if (mrc == CXError_Success && macro_tu != nullptr)
			{
				LibClang().clang_visitChildren(
					LibClang().clang_getTranslationUnitCursor(macro_tu),
					[](CXCursor c, CXCursor, CXClientData data) -> CXChildVisitResult
					{
						if (LibClang().clang_getCursorKind(c) != CXCursor_VarDecl)
							return CXChildVisit_Continue;
						const std::string name =
							ToStdString(LibClang().clang_getCursorSpelling(c));
						if (name.rfind("__rhn_macro_val_", 0) != 0)
							return CXChildVisit_Continue;
						auto*        out = static_cast<MacroEvalCollector*>(data);
						const CXType vty = LibClang().clang_getCanonicalType(
							LibClang().clang_getCursorType(c)
						);
						const long long vsz = LibClang().clang_Type_getSizeOf(vty);
						if (vty.kind == CXType_Int128 || vty.kind == CXType_UInt128 || vsz > 8)
						{
							out->too_wide.insert(name);
							return CXChildVisit_Continue;
						}
						CXEvalResult ev = LibClang().clang_Cursor_Evaluate(c);
						if (!ev)
							return CXChildVisit_Continue;
						if (LibClang().clang_EvalResult_getKind(ev) == CXEval_Int)
						{
							if (LibClang().clang_EvalResult_isUnsignedInt(ev) != 0)
							{
								out->values[name] = {
									true,
									static_cast<std::uint64_t>(
										LibClang().clang_EvalResult_getAsUnsigned(ev)
									),
								};
							}
							else
							{
								out->values[name] = {
									false,
									static_cast<std::uint64_t>(
										LibClang().clang_EvalResult_getAsLongLong(ev)
									),
								};
							}
						}
						LibClang().clang_EvalResult_dispose(ev);
						return CXChildVisit_Continue;
					},
					&mec
				);
				LibClang().clang_disposeTranslationUnit(macro_tu);
			}
			for (std::size_t mi = 0; mi < macro_imports.size(); ++mi)
			{
				const std::string key = "__rhn_macro_val_" + std::to_string(mi);
				if (mec.too_wide.count(key) != 0)
				{
					AddImportError(
						result.diagnostics,
						"C macro `" + macro_imports[mi] + "` exceeds 64-bit integer width",
						"narrow C API integer macros must fit within 64 bits"
					);
					continue;
				}
				const auto        it  = mec.values.find(key);
				if (it == mec.values.end())
				{
					AddImportError(
						result.diagnostics,
						"cannot import C macro `" + macro_imports[mi]
							+ "` as an integer constant",
						"only compile-time integer object-like macros are supported"
					);
					continue;
				}
				const bool          is_unsigned = it->second.first;
				const std::uint64_t raw         = it->second.second;
				auto                g           = std::make_unique<GlobalDecl>();
				g->is_pub                       = true;
				g->name                         = macro_imports[mi];
				if (is_unsigned)
				{
					g->type = TypeSyntax::Named("u64", SourceSpan{});
					auto e  = std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
					e->integer_value         = raw;
					e->integer_literal_valid = true;
					e->text                  = std::to_string(raw);
					e->integer_suffix_offset = static_cast<std::uint32_t>(e->text.size());
					g->value                 = std::move(e);
				}
				else
				{
					const std::int64_t sval = static_cast<std::int64_t>(raw);
					g->type                 = TypeSyntax::Named("i64", SourceSpan{});
					if (sval < 0)
					{
						const std::uint64_t mag =
							std::uint64_t{0} - static_cast<std::uint64_t>(sval);
						auto lit = std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
						lit->integer_value         = mag;
						lit->integer_literal_valid = true;
						lit->text                  = std::to_string(mag);
						lit->integer_suffix_offset = static_cast<std::uint32_t>(lit->text.size());
						auto neg                   = std::make_unique<Expr>(Expr::Kind::Unary, SourceSpan{});
						neg->text                  = "-";
						neg->first                 = std::move(lit);
						g->value                   = std::move(neg);
					}
					else
					{
						auto e = std::make_unique<Expr>(Expr::Kind::Integer, SourceSpan{});
						e->integer_value         = static_cast<std::uint64_t>(sval);
						e->integer_literal_valid = true;
						e->text                  = std::to_string(sval);
						e->integer_suffix_offset = static_cast<std::uint32_t>(e->text.size());
						g->value                 = std::move(e);
					}
				}
				auto d    = std::make_unique<Decl>();
				d->kind   = Decl::Kind::Global;
				d->global = std::move(g);
				module->declarations.push_back(std::move(d));
			}
		}

		// Second pass: lower imported function declarations.
		for (const std::string& sym: function_imports)
		{
			const CXCursor cursor  = collected.functions.at(sym);
			const CXType   fn_type = LibClang().clang_getCursorType(cursor);
			if (fn_type.kind == CXType_FunctionNoProto)
			{
				AddImportError(
					result.diagnostics,
					"cannot import unprototyped C function `" + sym + "`"
				);
				continue;
			}
			if (LibClang().clang_isFunctionTypeVariadic(fn_type) != 0)
			{
				AddImportError(
					result.diagnostics,
					"cannot import variadic C function `" + sym + "`",
					"variadic calls are outside the narrow C ABI subset; wrap in a fixed-arity C "
					"shim"
				);
				continue;
			}
			const CXCallingConv cc = LibClang().clang_getFunctionTypeCallingConv(fn_type);
			if (cc != CXCallingConv_Default && cc != CXCallingConv_C)
			{
				AddImportError(
					result.diagnostics,
					"cannot import C function `" + sym + "` with non-default calling convention",
					"only the default target C calling convention is supported; wrap in a plain C "
					"shim"
				);
				continue;
			}
			bool has_asm_label = false;
			LibClang().clang_visitChildren(
				cursor,
				[](CXCursor child, CXCursor, CXClientData data) -> CXChildVisitResult
				{
					if (LibClang().clang_getCursorKind(child) == CXCursor_AsmLabelAttr)
					{
						*static_cast<bool*>(data) = true;
						return CXChildVisit_Break;
					}
					return CXChildVisit_Continue;
				},
				&has_asm_label
			);
			if (has_asm_label)
			{
				AddImportError(
					result.diagnostics,
					"cannot import C function `" + sym
						+ "` with a custom assembly symbol label (`__asm__`)",
					"custom linker symbol redirects are outside the narrow C ABI subset; wrap in a "
					"plain C shim"
				);
				continue;
			}

			std::string type_err;
			auto        ret_type = LowerCType(
                LibClang().clang_getResultType(fn_type),
                true,
                opaque_record_map,
                imported_enums,
                imported_aliases,
                type_err
            );
			if (!ret_type)
			{
				AddImportError(
					result.diagnostics,
					"unsupported return type for C function `" + sym + "`",
					type_err
				);
				continue;
			}

			auto fn         = std::make_unique<FunctionDecl>();
			fn->name        = sym;
			fn->return_type = std::move(*ret_type);
			fn->is_pub      = true;
			fn->is_extern   = true;
			fn->is_unsafe   = true;

			const int num_args = LibClang().clang_getNumArgTypes(fn_type);
			bool      args_ok  = true;
			std::unordered_set<std::string> used_param_names;
			for (int i = 0; i < num_args; ++i)
			{
				const CXType arg_ty = LibClang().clang_getArgType(fn_type, static_cast<unsigned>(i));
				std::string  arg_err;
				auto         lowered = LowerCType(
                    arg_ty,
                    false,
                    opaque_record_map,
                    imported_enums,
                    imported_aliases,
                    arg_err
                );
				if (!lowered)
				{
					AddImportError(
						result.diagnostics,
						"unsupported parameter " + std::to_string(i + 1) + " for C function `"
							+ sym + "`",
						arg_err
					);
					args_ok = false;
					break;
				}
				Parameter param;
				param.type    = std::move(*lowered);
				param.noalias = param.type.kind == TypeSyntax::Kind::Pointer
				             && LibClang().clang_isRestrictQualifiedType(arg_ty) != 0;
				std::string pname;
				if (i < LibClang().clang_Cursor_getNumArguments(cursor))
				{
					CXCursor pcur =
						LibClang().clang_Cursor_getArgument(cursor, static_cast<unsigned>(i));
					pname = ToStdString(LibClang().clang_getCursorSpelling(pcur));
				}
				if (pname.empty() || IsRheniumReservedParamName(pname)
				    || !used_param_names.insert(pname).second)
				{
					pname = "arg" + std::to_string(i);
					while (!used_param_names.insert(pname).second)
						pname += "_";
				}
				param.name = std::move(pname);
				fn->parameters.push_back(std::move(param));
			}
			if (!args_ok)
				continue;

			auto d      = std::make_unique<Decl>();
			d->kind     = Decl::Kind::Function;
			d->function = std::move(fn);
			module->declarations.push_back(std::move(d));
		}

		LibClang().clang_disposeTranslationUnit(tu);
		LibClang().clang_disposeIndex(index);

		if (HasErrors(result.diagnostics))
			return result;

		InterfaceMetadata metadata;
		metadata.target_triple  = target;
		metadata.link_libraries = spec.link_libraries;
		metadata.link_objects   = spec.link_objects;
		metadata.link_objects.insert(
			metadata.link_objects.end(),
			options.extra_link_objects.begin(),
			options.extra_link_objects.end()
		);

		result.interface = SerializeModuleInterface(*module, {}, metadata);
		if (!result.interface.error.empty())
		{
			AddImportError(
				result.diagnostics,
				"failed to serialize module interface for `" + spec.module_name + "`",
				result.interface.error
			);
			return result;
		}
		result.summary   = FormatModuleSummary(*module, target, metadata);
		result.module    = std::move(module);
		return result;
	}

	int RunCImporterCLI(
		const std::vector<std::string>& arguments,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error
	)
	{
		CImportOptions options;
		std::string    spec_path;
		std::string    output_path;
		bool           emit_summary = false;

		for (std::size_t i = 0; i < arguments.size(); ++i)
		{
			const std::string& arg = arguments[i];
			if (arg == "-h" || arg == "--help")
			{
				standard_output
					<< "Usage: rhenium-c-import [OPTIONS] SPEC.capi\n\n"
					<< "Generate a target-stamped `.rhi` module interface from a `c_api` spec "
					   "using libclang.\n\n"
					<< "Options:\n"
					<< "  -o PATH, --emit-interface=PATH  Write `.rhi` interface to PATH\n"
					<< "  --target=TRIPLE                 Set Clang target triple\n"
					<< "  --sysroot=DIR                   Set Clang sysroot directory\n"
					<< "  -I DIR                          Add C header search directory\n"
					<< "  -D MACRO[=VAL]                  Define C preprocessor macro\n"
					<< "  --shim-obj=PATH                 Record companion C shim object in `.rhi`\n"
					<< "  --emit-summary                  Print generated Rhenium interface summary\n";
				return 0;
			}
			if (arg == "-o")
			{
				if (++i == arguments.size() || arguments[i].empty())
				{
					standard_error << "rhenium-c-import: -o requires a path\n";
					return 2;
				}
				output_path = arguments[i];
				continue;
			}
			if (arg.compare(0, 17, "--emit-interface=") == 0)
			{
				output_path = arg.substr(17);
				continue;
			}
			if (arg.compare(0, 9, "--target=") == 0)
			{
				options.target_triple = arg.substr(9);
				continue;
			}
			if (arg.compare(0, 10, "--sysroot=") == 0)
			{
				options.sysroot = arg.substr(10);
				continue;
			}
			if (arg.compare(0, 11, "--shim-obj=") == 0)
			{
				options.extra_link_objects.push_back(arg.substr(11));
				continue;
			}
			if (arg == "-I")
			{
				if (++i == arguments.size() || arguments[i].empty())
				{
					standard_error << "rhenium-c-import: -I requires a directory\n";
					return 2;
				}
				options.extra_include_dirs.push_back(arguments[i]);
				continue;
			}
			if (arg.size() > 2 && arg.compare(0, 2, "-I") == 0)
			{
				options.extra_include_dirs.push_back(arg.substr(2));
				continue;
			}
			if (arg == "-D")
			{
				if (++i == arguments.size() || arguments[i].empty())
				{
					standard_error << "rhenium-c-import: -D requires a macro\n";
					return 2;
				}
				options.extra_defines.push_back(arguments[i]);
				continue;
			}
			if (arg.size() > 2 && arg.compare(0, 2, "-D") == 0)
			{
				options.extra_defines.push_back(arg.substr(2));
				continue;
			}
			if (arg == "--emit-summary")
			{
				emit_summary = true;
				continue;
			}
			if (!arg.empty() && arg.front() == '-')
			{
				standard_error << "rhenium-c-import: unknown option `" << arg << "`\n";
				return 2;
			}
			if (!spec_path.empty())
			{
				standard_error << "rhenium-c-import: multiple spec files provided\n";
				return 2;
			}
			spec_path = arg;
		}

		if (spec_path.empty())
		{
			standard_error << "rhenium-c-import: missing `c_api` specification file\n";
			return 2;
		}
		const auto text = ReadSourceFile(spec_path);
		if (!text)
		{
			standard_error << "rhenium-c-import: cannot read `" << spec_path
			               << "`: " << std::strerror(errno) << '\n';
			return 1;
		}
		CApiSpec                spec;
		std::vector<Diagnostic> parse_diags;
		if (!ParseCApiSpec(*text, spec, parse_diags))
		{
			for (const Diagnostic& d: parse_diags)
				standard_error << FormatDiagnostic(d, spec_path) << '\n';
			return 1;
		}
		CImportResult imported = ImportCApi(spec, options);
		if (HasErrors(imported.diagnostics))
		{
			for (const Diagnostic& d: imported.diagnostics)
				standard_error << FormatDiagnostic(d, spec_path) << '\n';
			return 1;
		}
		if (output_path.empty())
			output_path = spec.module_name + ".rhi";
		std::string write_err;
		if (!WriteModuleInterfaceFile(output_path, imported.interface.bytes, write_err))
		{
			standard_error << "rhenium-c-import: " << write_err << '\n';
			return 1;
		}
		if (emit_summary)
			standard_output << imported.summary;
		return 0;
	}
}  // namespace Rhenium
