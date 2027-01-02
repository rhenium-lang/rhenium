#include "CImporter.h"

#include "Lexer.h"

#include <clang-c/Index.h>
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
#else
#include <dlfcn.h>
#include <unistd.h>
#endif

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
	X(clang_getCursorUSR)                                                                          \
	X(clang_getCursorDefinition)                                                                   \
	X(clang_getCanonicalCursor)                                                                    \
	X(clang_isCursorDefinition)                                                                    \
	X(clang_Cursor_isNull)                                                                         \
	X(clang_getCursorLinkage)                                                                      \
	X(clang_Cursor_getMangling)                                                                    \
	X(clang_getCursorExtent)                                                                       \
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
	X(clang_getArrayElementType)                                                                   \
	X(clang_getAddressSpace)                                                                       \
	X(clang_getTypeDeclaration)                                                                    \
	X(clang_getResultType)                                                                         \
	X(clang_getNumArgTypes)                                                                        \
	X(clang_getArgType)                                                                            \
	X(clang_getFunctionTypeCallingConv)                                                            \
	X(clang_isFunctionTypeVariadic)                                                                \
	X(clang_Type_getSizeOf)                                                                        \
	X(clang_tokenize)                                                                              \
	X(clang_getTokenSpelling)                                                                      \
	X(clang_disposeTokens)                                                                         \
	X(clang_getCString)                                                                            \
	X(clang_disposeString)                                                                         \
	X(clang_getClangVersion)                                                                       \
	X(clang_getNumDiagnostics)                                                                     \
	X(clang_getDiagnostic)                                                                         \
	X(clang_disposeDiagnostic)                                                                     \
	X(clang_getDiagnosticSeverity)                                                                 \
	X(clang_getDiagnosticLocation)                                                                 \
	X(clang_getSpellingLocation)                                                                   \
	X(clang_formatDiagnostic)                                                                      \
	X(clang_defaultDiagnosticDisplayOptions)

namespace Rhenium
{
	namespace
	{
		template<typename Function>
		bool ResolveSymbol(void* library, const char* name, Function& fn, std::string& error)
		{
#if defined(_WIN32)
			FARPROC address = GetProcAddress(static_cast<HMODULE>(library), name);
			if (address == nullptr)
			{
				error = std::string("missing libclang symbol `") + name + "`";
				return false;
			}
			static_assert(sizeof(fn) == sizeof(address));
			std::memcpy(&fn, &address, sizeof(fn));
			return true;
#else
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
#endif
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

			unsigned           MajorVersion() const noexcept { return m_major_version; }
			const std::string& LoadedLibDir() const noexcept { return m_loaded_lib_dir; }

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
#if defined(__APPLE__)
					candidates.emplace_back("libclang.dylib");
					candidates.emplace_back("/opt/homebrew/opt/llvm/lib/libclang.dylib");
					candidates.emplace_back("/usr/local/opt/llvm/lib/libclang.dylib");
					candidates.emplace_back("/Library/Developer/CommandLineTools/usr/lib/libclang.dylib");
					candidates.emplace_back(
						"/Applications/Xcode.app/Contents/Developer/Toolchains/"
						"XcodeDefault.xctoolchain/usr/lib/libclang.dylib"
					);
					candidates.emplace_back("/opt/homebrew/opt/llvm@22/lib/libclang.dylib");
					candidates.emplace_back("/opt/homebrew/opt/llvm@21/lib/libclang.dylib");
					candidates.emplace_back("/opt/homebrew/opt/llvm@20/lib/libclang.dylib");
					candidates.emplace_back("/opt/homebrew/opt/llvm@19/lib/libclang.dylib");
#elif defined(_WIN32)
					candidates.emplace_back("libclang.dll");
					if (const char* pf = std::getenv("ProgramFiles"); pf && pf[0] != '\0')
						candidates.emplace_back(std::string(pf) + "\\LLVM\\bin\\libclang.dll");
					else
						candidates.emplace_back("C:\\Program Files\\LLVM\\bin\\libclang.dll");
#else
#if defined(RHENIUM_SYSTEM_LIB_DIR)
					candidates.emplace_back(std::string(RHENIUM_SYSTEM_LIB_DIR) + "/libclang.so");
#endif
					candidates.emplace_back("libclang-22.so");
					candidates.emplace_back("libclang-22.so.1");
					candidates.emplace_back("libclang.so.22.1");
					candidates.emplace_back("libclang.so.22");
					candidates.emplace_back("libclang-21.so");
					candidates.emplace_back("libclang-21.so.1");
					candidates.emplace_back("libclang.so.21.1");
					candidates.emplace_back("libclang.so.21");
					candidates.emplace_back("libclang-20.so");
					candidates.emplace_back("libclang-20.so.1");
					candidates.emplace_back("libclang.so.20.1");
					candidates.emplace_back("libclang.so.20");
					candidates.emplace_back("libclang-19.so");
					candidates.emplace_back("libclang-19.so.1");
					candidates.emplace_back("libclang.so.19.1");
					candidates.emplace_back("libclang.so.19");
					candidates.emplace_back("libclang.so");
#endif
				}
				std::ostringstream failures;
				for (const std::string& candidate: candidates)
				{
#if defined(_WIN32)
					HMODULE hlib = nullptr;
					if (candidate.find_first_of("\\/") != std::string::npos)
					{
						// Win32 LoadLibraryExA requires backslashes for LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR
						// and LOAD_WITH_ALTERED_SEARCH_PATH to search sibling DLLs in the target directory.
						std::string win_path = candidate;
						for (char& ch: win_path)
						{
							if (ch == '/')
								ch = '\\';
						}
						hlib = LoadLibraryExA(
							win_path.c_str(),
							nullptr,
							LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_DEFAULT_DIRS
						);
						if (!hlib)
							hlib = LoadLibraryExA(
								win_path.c_str(), nullptr, LOAD_WITH_ALTERED_SEARCH_PATH
							);
					}
					else
					{
						hlib = LoadLibraryA(candidate.c_str());
					}
					void* lib = static_cast<void*>(hlib);
					if (!lib)
					{
						failures << candidate << ": LoadLibrary failed (error "
						         << GetLastError() << ")\n";
						continue;
					}
#else
					void* lib = dlopen(candidate.c_str(), RTLD_NOW | RTLD_LOCAL);
					if (!lib)
					{
						const char* err = dlerror();
						failures << candidate << ": " << (err ? err : "unable to load") << '\n';
						continue;
					}
#endif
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
						const CXString ver_cx = clang_getClangVersion();
						const char*    ver_s  = clang_getCString(ver_cx);
						if (ver_s != nullptr)
						{
							const std::string_view sv(ver_s);
							const std::size_t      pos = sv.find("version ");
							if (pos != std::string_view::npos)
							{
								std::size_t idx = pos + 8;
								while (idx < sv.size() && sv[idx] == ' ')
									++idx;
								unsigned major = 0;
								bool     any   = false;
								while (idx < sv.size() && sv[idx] >= '0' && sv[idx] <= '9')
								{
									major = major * 10u + static_cast<unsigned>(sv[idx] - '0');
									any   = true;
									++idx;
								}
								if (any)
									m_major_version = major;
							}
						}
						clang_disposeString(ver_cx);

#if defined(_WIN32)
						std::vector<char> mod_path(MAX_PATH, '\0');
						for (;;)
						{
							const DWORD got = GetModuleFileNameA(
								hlib, mod_path.data(), static_cast<DWORD>(mod_path.size())
							);
							if (got == 0)
								break;
							if (got < mod_path.size())
							{
								const std::string mod_str(mod_path.data(), got);
								std::error_code   ec;
								const std::filesystem::path p =
									std::filesystem::weakly_canonical(mod_str, ec);
								const std::filesystem::path dir =
									ec ? std::filesystem::path(mod_str).parent_path()
									   : p.parent_path();
								m_loaded_lib_dir = dir.string();
								break;
							}
							if (mod_path.size() >= 32768u)
								break;
							mod_path.resize(mod_path.size() * 2u, '\0');
						}
#else
						Dl_info dl_info{};
						if (dladdr(reinterpret_cast<const void*>(clang_createIndex), &dl_info) != 0
						    && dl_info.dli_fname != nullptr && dl_info.dli_fname[0] != '\0')
						{
							std::error_code ec;
							const std::filesystem::path p =
								std::filesystem::weakly_canonical(dl_info.dli_fname, ec);
							const std::filesystem::path dir =
								ec ? std::filesystem::path(dl_info.dli_fname).parent_path()
								   : p.parent_path();
							m_loaded_lib_dir = dir.string();
						}
#endif
						return;
					}
					failures << candidate << ": " << sym_err << '\n';
#if defined(_WIN32)
					FreeLibrary(hlib);
#else
					dlclose(lib);
#endif
				}
				m_error = "unable to load libclang\n" + failures.str();
			}

			void*          m_library       = nullptr;
			unsigned       m_major_version = 0;
			std::string    m_loaded_lib_dir;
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
#if defined(__APPLE__)
#if defined(__aarch64__) || defined(__arm64__)
			return "arm64-apple-darwin";
#elif defined(__x86_64__)
			return "x86_64-apple-darwin";
#else
			return "unknown-apple-darwin";
#endif
#elif defined(_WIN32)
#if defined(__aarch64__) || defined(_M_ARM64)
#if defined(_MSC_VER)
			return "aarch64-pc-windows-msvc";
#else
			return "aarch64-w64-windows-gnu";
#endif
#elif defined(__x86_64__) || defined(_M_X64)
#if defined(_MSC_VER)
			return "x86_64-pc-windows-msvc";
#else
			return "x86_64-w64-windows-gnu";
#endif
#else
			return "unknown-w64-windows-gnu";
#endif
#elif defined(__aarch64__)
			return "aarch64-unknown-linux-gnu";
#elif defined(__x86_64__)
			return "x86_64-unknown-linux-gnu";
#else
			return "unknown-unknown-linux-gnu";
#endif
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

		std::vector<std::string> SplitLowerTripleSegments(std::string_view triple)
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
			return parts;
		}

		bool IsDarwinTargetTriple(std::string_view triple)
		{
			const std::vector<std::string> parts = SplitLowerTripleSegments(triple);
			return (parts.size() >= 2u && MatchesDarwinOsSegment(parts[1]))
			    || (parts.size() >= 3u && MatchesDarwinOsSegment(parts[2]));
		}

		bool IsMachOTargetTriple(std::string_view triple)
		{
			const std::vector<std::string> parts = SplitLowerTripleSegments(triple);
			for (std::size_t i = 1; i < parts.size(); ++i)
			{
				if (parts[i] == "macho")
					return true;
				if (parts[i] == "elf" || parts[i] == "coff")
					return false;
			}
			return IsDarwinTargetTriple(triple);
		}

#if defined(__APPLE__)
		std::string FindDarwinSdkSysroot()
		{
			namespace fs = std::filesystem;
			auto valid_sdk = [](const fs::path& p)
			{
				std::error_code ec;
				return !p.empty() && fs::is_directory(p / "usr" / "include", ec);
			};

			if (const char* env_sdk = std::getenv("SDKROOT"); env_sdk && *env_sdk)
			{
				const fs::path p(env_sdk);
				if (valid_sdk(p))
					return p.string();
			}

			static constexpr const char* kDirectSdks[] = {
				"/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk",
				"/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk",
			};
			for (const char* cand: kDirectSdks)
			{
				if (valid_sdk(cand))
					return cand;
			}

			static constexpr const char* kSdkDirs[] = {
				"/Library/Developer/CommandLineTools/SDKs",
				"/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs",
			};
			for (const char* dir: kSdkDirs)
			{
				std::error_code ec;
				if (!fs::is_directory(dir, ec))
					continue;
				std::vector<std::string> found;
				for (const auto& entry: fs::directory_iterator(dir, ec))
				{
					if (!entry.is_directory(ec))
						continue;
					const std::string name = entry.path().filename().string();
					if (name.rfind("MacOSX", 0) == 0 && valid_sdk(entry.path()))
						found.push_back(entry.path().string());
				}
				if (!found.empty())
				{
					std::sort(found.begin(), found.end());
					return found.back();
				}
			}
			return {};
		}
#endif

		std::string FindClangBuiltinIncludeDir(
			unsigned           libclang_major,
			const std::string& loaded_lib_dir
		)
		{
			namespace fs = std::filesystem;
			std::vector<std::string> roots;
			auto add_root = [&](const fs::path& p)
			{
				const std::string s = p.string();
				if (!s.empty() && std::find(roots.begin(), roots.end(), s) == roots.end())
					roots.push_back(s);
			};

			if (!loaded_lib_dir.empty())
			{
				const fs::path lib_dir(loaded_lib_dir);
				add_root(lib_dir / "clang");
				if (lib_dir.has_parent_path())
					add_root(lib_dir.parent_path() / "lib" / "clang");
			}
			add_root("/usr/lib/clang");
			add_root("/usr/lib64/clang");
#if defined(RHENIUM_SYSTEM_LIB_DIR)
			add_root(fs::path(RHENIUM_SYSTEM_LIB_DIR) / "clang");
#endif
#if defined(__APPLE__)
			add_root("/opt/homebrew/opt/llvm/lib/clang");
			add_root("/usr/local/opt/llvm/lib/clang");
			add_root("/Library/Developer/CommandLineTools/usr/lib/clang");
#elif defined(_WIN32)
			if (const char* pf = std::getenv("ProgramFiles"); pf && pf[0] != '\0')
				add_root(fs::path(pf) / "LLVM" / "lib" / "clang");
			else
				add_root("C:\\Program Files\\LLVM\\lib\\clang");
#endif

			// Pass 1: prefer builtin headers whose major version matches the loaded `libclang`.
			if (libclang_major > 0)
			{
				const std::string exact  = std::to_string(libclang_major);
				const std::string prefix = exact + ".";
				for (const std::string& root: roots)
				{
					std::error_code ec;
					if (!fs::is_directory(root, ec))
						continue;
					std::vector<std::string> matched;
					for (const auto& entry: fs::directory_iterator(root, ec))
					{
						if (!entry.is_directory(ec))
							continue;
						const std::string name = entry.path().filename().string();
						if (name != exact && name.rfind(prefix, 0) != 0)
							continue;
						const fs::path inc = entry.path() / "include";
						if (fs::is_directory(inc, ec))
							matched.push_back(inc.string());
					}
					if (!matched.empty())
					{
						std::sort(matched.begin(), matched.end());
						return matched.back();
					}
				}
			}

			// Pass 2: only fall back to the newest available Clang builtin directory when
			// `libclang` did not report a major version. Never inject mismatched major headers.
			if (libclang_major > 0)
				return {};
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

		bool IsRheniumReservedTypeName(std::string_view name)
		{
			static constexpr std::string_view kReservedTypes[] = {
				"void",    "bool",     "u8",       "u16",      "u32",      "u64",
				"i8",      "i16",      "i32",      "i64",      "usize",    "isize",
				"float16", "float32",  "float64",  "float128", "c_void",   "c_char",
				"u8x16",   "u8x32",    "i8x16",    "i8x32",    "u16x8",    "u16x16",
				"i16x8",   "i16x16",   "u32x4",    "u32x8",    "i32x4",    "i32x8",
				"u64x2",   "u64x4",    "i64x2",    "i64x4",    "f32x4",    "f32x8",
				"f64x2",   "f64x4",    "mask8x16", "mask8x32", "mask16x8", "mask16x16",
				"mask32x4","mask32x8", "mask64x2", "mask64x4",
			};
			return std::find(std::begin(kReservedTypes), std::end(kReservedTypes), name)
			    != std::end(kReservedTypes);
		}

		bool IsRheniumValidPublicIdentifier(std::string_view name, bool check_reserved_type = true)
		{
			if (name.empty())
				return false;
			if (name.front() != '_' && std::isalpha(static_cast<unsigned char>(name.front())) == 0)
				return false;
			for (char ch: name.substr(1))
				if (ch != '_' && std::isalnum(static_cast<unsigned char>(ch)) == 0)
					return false;
			if (Lexer::ClassifyIdentifier(name) != TokenKind::Identifier)
				return false;
			if (check_reserved_type && IsRheniumReservedTypeName(name))
				return false;
			return true;
		}

		std::string CanonicalDeclKey(CXCursor cur)
		{
			CXCursor canon = LibClang().clang_getCanonicalCursor(cur);
			if (!LibClang().clang_Cursor_isNull(canon))
				cur = canon;
			return ToStdString(LibClang().clang_getCursorUSR(cur));
		}

		CXCursor ResolveDefinitionOrCanonical(CXCursor cur)
		{
			CXCursor def = LibClang().clang_getCursorDefinition(cur);
			if (!LibClang().clang_Cursor_isNull(def))
				return def;
			CXCursor canon = LibClang().clang_getCanonicalCursor(cur);
			return !LibClang().clang_Cursor_isNull(canon) ? canon : cur;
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
				if (m_has_error)
					return false;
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
						{
							m_pos += 2;
							continue;
						}
						AddImportError(m_diagnostics, "unterminated block comment in `c_api` spec");
						m_has_error = true;
						m_pos       = m_text.size();
						return;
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
			std::size_t              m_pos       = 0;
			bool                     m_has_error = false;
			std::vector<Diagnostic>& m_diagnostics;
		};

		struct CollectedDecls
		{
			std::unordered_map<std::string, CXCursor>              records;
			std::unordered_map<std::string, CXCursor>              typedefs;
			std::unordered_map<std::string, CXCursor>              enums;
			std::unordered_map<std::string, std::vector<CXCursor>> function_decls;
			std::unordered_set<std::string>                        object_macros;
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
				auto it = collected->records.find(spelling);
				if (it == collected->records.end()
				    || LibClang().clang_isCursorDefinition(cursor) != 0)
					collected->records[spelling] = cursor;
			}
			else if (kind == CXCursor_TypedefDecl)
			{
				collected->typedefs[spelling] = cursor;
			}
			else if (kind == CXCursor_EnumDecl)
			{
				auto it = collected->enums.find(spelling);
				if (it == collected->enums.end()
				    || LibClang().clang_isCursorDefinition(cursor) != 0)
					collected->enums[spelling] = cursor;
			}
			else if (kind == CXCursor_MacroDefinition)
			{
				if (LibClang().clang_Cursor_isMacroFunctionLike(cursor) == 0)
					collected->object_macros.insert(spelling);
			}
			else if (kind == CXCursor_FunctionDecl)
			{
				collected->function_decls[spelling].push_back(cursor);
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
			const std::unordered_map<std::string, std::string>& record_usr_to_name,
			const std::unordered_map<std::string, std::string>& enum_usr_to_name,
			const std::unordered_set<std::string>&             imported_aliases,
			std::string&                                       error_out,
			bool                                               is_param = false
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
			if (LibClang().clang_getAddressSpace(type) != 0
			    || LibClang().clang_getAddressSpace(canonical) != 0)
			{
				error_out = "non-default C address-space qualifier is not supported in the narrow "
				            "ABI subset; wrap accesses in a C shim";
				return std::nullopt;
			}

			// C parameter adjustment: outermost 1D array parameter adjusts to a pointer to element.
			if (is_param
			    && (canonical.kind == CXType_ConstantArray
			        || canonical.kind == CXType_IncompleteArray
			        || canonical.kind == CXType_VariableArray))
			{
				const CXType raw_elem =
					(type.kind == CXType_ConstantArray || type.kind == CXType_IncompleteArray
					 || type.kind == CXType_VariableArray)
						? LibClang().clang_getArrayElementType(type)
						: LibClang().clang_getArrayElementType(canonical);
				const CXType canon_elem = LibClang().clang_getCanonicalType(raw_elem);
				if (canon_elem.kind == CXType_ConstantArray
				    || canon_elem.kind == CXType_IncompleteArray
				    || canon_elem.kind == CXType_VariableArray)
				{
					error_out =
						"multidimensional C array parameter is not in the narrow ABI subset";
					return std::nullopt;
				}
				if (LibClang().clang_isVolatileQualifiedType(raw_elem) != 0
				    || LibClang().clang_isVolatileQualifiedType(canon_elem) != 0)
				{
					error_out = "pointer to `volatile`-qualified C type is not supported in the "
					            "narrow ABI subset; wrap accesses in a C shim";
					return std::nullopt;
				}
				if (raw_elem.kind == CXType_Atomic || canon_elem.kind == CXType_Atomic)
				{
					error_out = "pointer to `_Atomic` C type is not supported in the narrow ABI "
					            "subset; wrap atomic operations in a C shim";
					return std::nullopt;
				}
				if (LibClang().clang_getAddressSpace(raw_elem) != 0
				    || LibClang().clang_getAddressSpace(canon_elem) != 0)
				{
					error_out = "pointer to non-default C address space is not supported in the "
					            "narrow ABI subset; wrap accesses in a C shim";
					return std::nullopt;
				}
				const bool is_const = LibClang().clang_isConstQualifiedType(raw_elem) != 0
				                   || LibClang().clang_isConstQualifiedType(canon_elem) != 0;
				if (canon_elem.kind == CXType_Record)
				{
					const CXCursor    rdecl = LibClang().clang_getTypeDeclaration(canon_elem);
					const std::string rusr  = CanonicalDeclKey(rdecl);
					const auto        rit   = record_usr_to_name.find(rusr);
					if (rit == record_usr_to_name.end())
					{
						const std::string rec = ToStdString(LibClang().clang_getCursorSpelling(rdecl));
						error_out = "pointer references C record `"
						          + (rec.empty() ? "<anonymous>" : rec)
						          + "` which is not listed in the `import` allowlist";
						return std::nullopt;
					}
					TypeSyntax ptr;
					ptr.kind     = TypeSyntax::Kind::Pointer;
					ptr.is_const = is_const;
					ptr.element  = std::make_unique<TypeSyntax>(
                        TypeSyntax::Named(rit->second, SourceSpan{})
                    );
					return ptr;
				}
				auto inner = LowerCType(
					raw_elem,
					false,
					record_usr_to_name,
					enum_usr_to_name,
					imported_aliases,
					error_out,
					false
				);
				if (!inner)
					return std::nullopt;
				TypeSyntax ptr;
				ptr.kind     = TypeSyntax::Kind::Pointer;
				ptr.is_const = is_const;
				ptr.element  = std::make_unique<TypeSyntax>(std::move(*inner));
				return ptr;
			}

			// Preserve allowlisted typedef names (keyed by canonical declaration identity
			// for records and enums so tag/typedef namespace collisions never alias).
			if (type.kind == CXType_Typedef)
			{
				const std::string td_name =
					ToStdString(LibClang().clang_getCursorSpelling(
						LibClang().clang_getTypeDeclaration(type)
					));
				if (canonical.kind == CXType_Record)
				{
					error_out = "by-value C struct/union `" + td_name
					          + "` is not in the narrow ABI subset; pass/return a pointer or wrap "
					            "in a C shim";
					return std::nullopt;
				}
				if (canonical.kind == CXType_Enum)
				{
					const CXCursor    edecl = LibClang().clang_getTypeDeclaration(canonical);
					const std::string eusr  = CanonicalDeclKey(edecl);
					if (const auto eit = enum_usr_to_name.find(eusr); eit != enum_usr_to_name.end())
						return TypeSyntax::Named(eit->second, SourceSpan{});
				}
				else if (imported_aliases.count(td_name) != 0)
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
				const CXCursor    edecl = ResolveDefinitionOrCanonical(
                    LibClang().clang_getTypeDeclaration(canonical)
                );
				const std::string eusr = CanonicalDeclKey(edecl);
				if (const auto eit = enum_usr_to_name.find(eusr); eit != enum_usr_to_name.end())
					return TypeSyntax::Named(eit->second, SourceSpan{});
				// Otherwise decay to exact underlying integer type.
				const CXType int_ty = LibClang().clang_getEnumDeclIntegerType(edecl);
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
				if (LibClang().clang_getAddressSpace(raw_pointee) != 0
				    || LibClang().clang_getAddressSpace(canon_pointee) != 0)
				{
					error_out = "pointer to non-default C address space is not supported in the "
					            "narrow ABI subset; wrap accesses in a C shim";
					return std::nullopt;
				}
				const bool is_const = LibClang().clang_isConstQualifiedType(raw_pointee) != 0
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
					const CXCursor    rdecl = LibClang().clang_getTypeDeclaration(canon_pointee);
					const std::string rusr  = CanonicalDeclKey(rdecl);
					const auto        rit   = record_usr_to_name.find(rusr);
					if (rit == record_usr_to_name.end())
					{
						const std::string rec =
							ToStdString(LibClang().clang_getCursorSpelling(rdecl));
						error_out = "pointer references C record `"
						          + (rec.empty() ? "<anonymous>" : rec)
						          + "` which is not listed in the `import` allowlist";
						return std::nullopt;
					}
					TypeSyntax ptr;
					ptr.kind     = TypeSyntax::Kind::Pointer;
					ptr.is_const = is_const;
					ptr.element  = std::make_unique<TypeSyntax>(
                        TypeSyntax::Named(rit->second, SourceSpan{})
                    );
					return ptr;
				}
				auto inner = LowerCType(
					raw_pointee,
					false,
					record_usr_to_name,
					enum_usr_to_name,
					imported_aliases,
					error_out,
					false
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
		if (target.find(';') != std::string::npos)
		{
			AddImportError(
				result.diagnostics,
				"target triple `" + target + "` contains invalid metadata delimiter `;`",
				"ABI metadata tags are reserved for `.rhi` interface records"
			);
			return result;
		}

		std::ostringstream umbrella;
		for (const std::string& header: spec.headers)
		{
			if (!header.empty() && (header.front() == '<' || header.front() == '"'))
				umbrella << "#include " << header << "\n";
			else
				umbrella << "#include <" << header << ">\n";
		}
		std::string target_lower;
		target_lower.reserve(target.size());
		for (char ch: target)
			target_lower.push_back(
				static_cast<char>(std::tolower(static_cast<unsigned char>(ch)))
			);
		const bool is_riscv64_target = target_lower.rfind("riscv64", 0) == 0;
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
#if defined(__APPLE__)
		else if (IsDarwinTargetTriple(target))
		{
			if (const std::string sdk = FindDarwinSdkSysroot(); !sdk.empty())
			{
				clang_args.push_back("-isysroot");
				clang_args.push_back(sdk);
			}
		}
#endif
		if (const std::string builtin_inc = FindClangBuiltinIncludeDir(
				LibClang().MajorVersion(),
				LibClang().LoadedLibDir()
			);
		    !builtin_inc.empty())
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

		// Validate module name segments against Rhenium keywords and reserved type names (I14).
		{
			std::size_t pos = 0;
			while (pos <= spec.module_name.size())
			{
				const std::size_t      dot = spec.module_name.find('.', pos);
				const std::size_t      end = dot == std::string::npos ? spec.module_name.size() : dot;
				const std::string_view seg = std::string_view(spec.module_name).substr(pos, end - pos);
				if (!IsRheniumValidPublicIdentifier(seg, false))
				{
					AddImportError(
						result.diagnostics,
						"module name segment `" + std::string(seg)
							+ "` is not a valid Rhenium identifier",
						"choose a non-keyword module name in the `c_api` specification"
					);
				}
				if (dot == std::string::npos)
					break;
				pos = dot + 1;
			}
		}

		// First pass over allowlist: register opaque records, enums, and scalar typedef aliases
		// keyed by canonical Clang declaration USR so tag/typedef collisions never alias.
		auto module  = std::make_unique<Module>();
		module->name = spec.module_name;

		std::unordered_map<std::string, std::string> record_usr_to_name;
		std::unordered_map<std::string, std::string> enum_usr_to_name;
		std::unordered_set<std::string>              imported_aliases;
		std::vector<std::string>                     function_imports;
		std::vector<std::string>                     macro_imports;
		std::vector<std::string>                     macro_shadow_checks;
		std::unordered_set<std::string>              seen_imports;

		auto emit_enum_decl = [&](const std::string& sym, CXCursor raw_cur)
		{
			CXCursor          enum_cur = ResolveDefinitionOrCanonical(raw_cur);
			const std::string eusr     = CanonicalDeclKey(enum_cur);
			if (const auto existing = enum_usr_to_name.find(eusr);
			    existing != enum_usr_to_name.end())
			{
				auto a        = std::make_unique<TypeAliasDecl>();
				a->name       = sym;
				a->is_pub     = true;
				a->base_type  = TypeSyntax::Named(existing->second, SourceSpan{});
				auto d        = std::make_unique<Decl>();
				d->kind       = Decl::Kind::TypeAlias;
				d->type_alias = std::move(a);
				module->declarations.push_back(std::move(d));
				return;
			}
			CXType     int_ty    = LibClang().clang_getEnumDeclIntegerType(enum_cur);
			bool       is_signed = false;
			const auto underlying =
				ScalarRheniumTypeName(LibClang().clang_getCanonicalType(int_ty), is_signed);
			if (!underlying)
			{
				AddImportError(
					result.diagnostics,
					"unsupported enum underlying type for `" + sym + "`"
				);
				return;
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
					if (!IsRheniumValidPublicIdentifier(cname, false))
					{
						AddImportError(
							result.diagnostics,
							"C enum case `" + cname + "` in `" + sym
								+ "` is a reserved Rhenium keyword",
							"wrap or rename conflicting C enum cases in a C shim"
						);
						return;
					}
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
					if (!IsRheniumValidPublicIdentifier(cname, false))
					{
						AddImportError(
							result.diagnostics,
							"C enum case `" + cname + "` in `" + sym
								+ "` is a reserved Rhenium keyword",
							"wrap or rename conflicting C enum cases in a C shim"
						);
						return;
					}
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
						lit->integer_suffix_offset = static_cast<std::uint32_t>(lit->text.size());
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
						expr->integer_suffix_offset = static_cast<std::uint32_t>(expr->text.size());
						item.value                  = std::move(expr);
					}
					e->cases.push_back(std::move(item));
				}
			}
			enum_usr_to_name.emplace(eusr, sym);
			auto d         = std::make_unique<Decl>();
			d->kind        = Decl::Kind::Enum;
			d->enumeration = std::move(e);
			module->declarations.push_back(std::move(d));
		};

		auto emit_opaque_record = [&](const std::string& sym, CXCursor rec_cur)
		{
			const std::string rusr = CanonicalDeclKey(rec_cur);
			if (const auto existing = record_usr_to_name.find(rusr);
			    existing != record_usr_to_name.end())
			{
				auto a        = std::make_unique<TypeAliasDecl>();
				a->name       = sym;
				a->is_pub     = true;
				a->base_type  = TypeSyntax::Named(existing->second, SourceSpan{});
				auto d        = std::make_unique<Decl>();
				d->kind       = Decl::Kind::TypeAlias;
				d->type_alias = std::move(a);
				module->declarations.push_back(std::move(d));
				return;
			}
			record_usr_to_name.emplace(rusr, sym);
			auto s       = std::make_unique<StructDecl>();
			s->name      = sym;
			s->is_pub    = true;
			s->is_opaque = true;
			auto d       = std::make_unique<Decl>();
			d->kind      = Decl::Kind::Struct;
			d->structure = std::move(s);
			module->declarations.push_back(std::move(d));
		};

		for (const std::string& sym: spec.imports)
		{
			if (!seen_imports.insert(sym).second)
				continue;

			const bool has_td  = collected.typedefs.count(sym) != 0;
			const bool has_rec = collected.records.count(sym) != 0;
			const bool has_en  = collected.enums.count(sym) != 0;
			const bool has_fn  = collected.function_decls.count(sym) != 0;
			const bool has_mac = collected.object_macros.count(sym) != 0;

			if (!IsRheniumValidPublicIdentifier(sym, has_td || has_rec || has_en))
			{
				AddImportError(
					result.diagnostics,
					"requested C symbol `" + sym + "` is a reserved Rhenium name",
					"wrap `" + sym + "` under a non-reserved name in a C shim"
				);
				continue;
			}

			if (has_mac && (has_td || has_rec || has_en || has_fn))
				macro_shadow_checks.push_back(sym);

			// I15: Reject ambiguous allowlist entry naming both a C tag and a C function.
			if (!has_td && (has_rec || has_en) && has_fn)
			{
				AddImportError(
					result.diagnostics,
					"ambiguous C allowlist symbol `" + sym
						+ "` matches both a tag declaration and a function",
					"disambiguate with a typedef or C wrapper function"
				);
				continue;
			}

			// 1. Typedef (may alias a record like `typedef struct __dirstream DIR;`, an enum, or a scalar).
			if (const auto td_it = collected.typedefs.find(sym); td_it != collected.typedefs.end())
			{
				const CXType under =
					LibClang().clang_getTypedefDeclUnderlyingType(td_it->second);
				const CXType canon = LibClang().clang_getCanonicalType(under);
				if (LibClang().clang_isVolatileQualifiedType(under) != 0
				    || LibClang().clang_isVolatileQualifiedType(canon) != 0)
				{
					AddImportError(
						result.diagnostics,
						"unsupported `volatile`-qualified C typedef `" + sym
							+ "` in narrow ABI subset",
						"wrap hardware/MMIO typedefs in a C shim"
					);
					continue;
				}
				if (under.kind == CXType_Atomic || canon.kind == CXType_Atomic)
				{
					AddImportError(
						result.diagnostics,
						"unsupported `_Atomic` C typedef `" + sym + "` in narrow ABI subset"
					);
					continue;
				}
				if (canon.kind == CXType_Record)
				{
					emit_opaque_record(sym, LibClang().clang_getTypeDeclaration(canon));
					continue;
				}
				if (canon.kind == CXType_Enum)
				{
					emit_enum_decl(sym, LibClang().clang_getTypeDeclaration(canon));
					continue;
				}
				if (LibClang().clang_isConstQualifiedType(under) != 0
				    || LibClang().clang_isConstQualifiedType(canon) != 0)
				{
					AddImportError(
						result.diagnostics,
						"unsupported top-level `const` scalar C typedef `" + sym
							+ "` in narrow ABI subset",
						"Rhenium scalar type aliases cannot carry top-level `const`; omit `" + sym
							+ "` from the allowlist or use an unqualified typedef"
					);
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
				emit_opaque_record(sym, rec_it->second);
				continue;
			}

			// 3. Named C enum tag.
			if (const auto en_it = collected.enums.find(sym); en_it != collected.enums.end())
			{
				emit_enum_decl(sym, en_it->second);
				continue;
			}

			// 4. Function declaration (deferred to second pass after types are registered).
			if (has_fn)
			{
				function_imports.push_back(sym);
				continue;
			}

			// 5. Object-like C preprocessor integer macro constant (e.g. `#define Z_OK 0`).
			if (has_mac)
			{
				macro_imports.push_back(sym);
				continue;
			}

			AddImportError(
				result.diagnostics,
				"requested C symbol `" + sym + "` was not found in the specified headers"
			);
		}

		// I18: Check if any imported non-macro symbol is redirected/shadowed by an active
		// object-like preprocessor macro at the end of the umbrella header.
		if (!macro_shadow_checks.empty())
		{
			std::ostringstream probe_src;
			probe_src << umbrella_src << "\n";
			for (std::size_t si = 0; si < macro_shadow_checks.size(); ++si)
			{
				probe_src << "#ifdef " << macro_shadow_checks[si] << "\n"
				          << "static const int __rhn_macro_active_" << si << " = 1;\n"
				          << "#endif\n";
			}
			const std::string probe_text = probe_src.str();
			CXUnsavedFile     probe_unsaved{};
			probe_unsaved.Filename = virtual_name.c_str();
			probe_unsaved.Contents = probe_text.c_str();
			probe_unsaved.Length   = static_cast<unsigned long>(probe_text.size());
			CXTranslationUnit probe_tu = nullptr;
			const CXErrorCode prc      = LibClang().clang_parseTranslationUnit2(
                index,
                virtual_name.c_str(),
                c_argv.data(),
                static_cast<int>(c_argv.size()),
                &probe_unsaved,
                1,
                CXTranslationUnit_None,
                &probe_tu
            );
			std::unordered_set<std::string> active_vars;
			if (prc == CXError_Success && probe_tu != nullptr)
			{
				LibClang().clang_visitChildren(
					LibClang().clang_getTranslationUnitCursor(probe_tu),
					[](CXCursor c, CXCursor, CXClientData data) -> CXChildVisitResult
					{
						if (LibClang().clang_getCursorKind(c) == CXCursor_VarDecl)
						{
							const std::string name =
								ToStdString(LibClang().clang_getCursorSpelling(c));
							if (name.rfind("__rhn_macro_active_", 0) == 0)
								static_cast<std::unordered_set<std::string>*>(data)->insert(name);
						}
						return CXChildVisit_Continue;
					},
					&active_vars
				);
				LibClang().clang_disposeTranslationUnit(probe_tu);
			}
			for (std::size_t si = 0; si < macro_shadow_checks.size(); ++si)
			{
				if (active_vars.count("__rhn_macro_active_" + std::to_string(si)) != 0)
				{
					AddImportError(
						result.diagnostics,
						"requested C symbol `" + macro_shadow_checks[si]
							+ "` is shadowed by an active object-like macro",
						"wrap `" + macro_shadow_checks[si]
							+ "` in a C shim so the macro expansion is preserved"
					);
				}
			}
		}

		// Evaluate requested object-like integer macros via a clean libclang probe so
		// arbitrary C constant expressions (`(1 << 4) | 2`, `((int)-1)`, nested macros)
		// resolve with exact target ABI semantics.
		if (!macro_imports.empty())
		{
			std::ostringstream macro_src;
			macro_src << umbrella_src << "\n";
			unsigned base_line = 1;
			for (char ch: umbrella_src)
				if (ch == '\n')
					++base_line;
			++base_line;  // newline after umbrella_src
			std::unordered_map<unsigned, std::size_t> line_to_macro;
			for (std::size_t mi = 0; mi < macro_imports.size(); ++mi)
			{
				line_to_macro[base_line + static_cast<unsigned>(mi)] = mi;
				macro_src << "static const __auto_type __rhn_macro_val_" << mi << " = ("
				          << macro_imports[mi] << ");\n";
			}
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
			MacroEvalCollector               mec;
			std::unordered_set<std::size_t>  diag_failed_macros;
			bool                             unmapped_macro_error = false;
			if (mrc == CXError_Success && macro_tu != nullptr)
			{
				// I06: Check error/fatal diagnostics on the macro-evaluation TU before
				// accepting evaluated results so overflowed/invalid expressions are never
				// recovered as 0.
				const unsigned num_diags = LibClang().clang_getNumDiagnostics(macro_tu);
				for (unsigned di = 0; di < num_diags; ++di)
				{
					CXDiagnostic diag = LibClang().clang_getDiagnostic(macro_tu, di);
					const CXDiagnosticSeverity sev = LibClang().clang_getDiagnosticSeverity(diag);
					if (sev == CXDiagnostic_Error || sev == CXDiagnostic_Fatal)
					{
						CXSourceLocation loc = LibClang().clang_getDiagnosticLocation(diag);
						unsigned         line = 0;
						LibClang().clang_getSpellingLocation(loc, nullptr, &line, nullptr, nullptr);
						if (const auto lit = line_to_macro.find(line); lit != line_to_macro.end())
							diag_failed_macros.insert(lit->second);
						else
							unmapped_macro_error = true;
					}
					LibClang().clang_disposeDiagnostic(diag);
				}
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
				if (unmapped_macro_error || diag_failed_macros.count(mi) != 0)
				{
					AddImportError(
						result.diagnostics,
						"C macro `" + macro_imports[mi]
							+ "` failed to evaluate as a valid 64-bit integer constant",
						"only valid compile-time integer macros fitting within 64 bits are supported"
					);
					continue;
				}
				if (mec.too_wide.count(key) != 0)
				{
					AddImportError(
						result.diagnostics,
						"C macro `" + macro_imports[mi] + "` exceeds 64-bit integer width",
						"narrow C API integer macros must fit within 64 bits"
					);
					continue;
				}
				const auto it = mec.values.find(key);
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

		// Second pass: lower imported function declarations, inspecting ALL redeclarations
		// for effective linkage (I13), asm labels (I12), overloadable/mangling (I17),
		// pass_object_size parameter attrs (I20), and complete prototype ranking (I11).
		auto cursor_has_token = [&](CXCursor cur, std::initializer_list<std::string_view> needles)
		{
			CXSourceRange range = LibClang().clang_getCursorExtent(cur);
			CXToken*      toks  = nullptr;
			unsigned      ntoks = 0;
			LibClang().clang_tokenize(tu, range, &toks, &ntoks);
			bool hit = false;
			for (unsigned ti = 0; ti < ntoks && !hit; ++ti)
			{
				const std::string sp = ToStdString(LibClang().clang_getTokenSpelling(tu, toks[ti]));
				for (std::string_view needle: needles)
					if (sp == needle)
					{
						hit = true;
						break;
					}
			}
			if (toks)
				LibClang().clang_disposeTokens(tu, toks, ntoks);
			return hit;
		};

		const bool is_macho_target = IsMachOTargetTriple(target);

		for (const std::string& sym: function_imports)
		{
			const auto&       decls = collected.function_decls.at(sym);
			const std::string expected_plain_sym =
				is_macho_target ? ("_" + sym) : sym;
			bool     non_external_linkage = false;
			bool     has_asm_label        = false;
			bool     has_non_plain_mangle = false;
			bool     has_pass_obj_size    = false;
			CXCursor best_cursor          = decls.front();
			int      best_rank            = -1;

			for (const CXCursor& cur: decls)
			{
				const CXLinkageKind linkage = LibClang().clang_getCursorLinkage(cur);
				if (linkage != CXLinkage_External
				    || LibClang().clang_Cursor_getStorageClass(cur) == CX_SC_Static
				    || LibClang().clang_Cursor_isFunctionInlined(cur) != 0)
					non_external_linkage = true;

				// Reject custom `__asm__` symbol redirects while permitting exact identity
				// labels emitted by platform headers (e.g., Apple SDK `__DARWIN_ALIAS_I(opendir)`
				// expanding to `__asm("_opendir")` on arm64-apple-darwin).
				struct AsmLabelCheckCtx
				{
					const std::string* expected_sym;
					bool*              found_redirect;
				} asm_ctx{&expected_plain_sym, &has_asm_label};
				LibClang().clang_visitChildren(
					cur,
					[](CXCursor child, CXCursor, CXClientData data) -> CXChildVisitResult
					{
						if (LibClang().clang_getCursorKind(child) == CXCursor_AsmLabelAttr)
						{
							auto*             ctx = static_cast<AsmLabelCheckCtx*>(data);
							const std::string label =
								ToStdString(LibClang().clang_getCursorSpelling(child));
							if (label != *ctx->expected_sym)
							{
								*ctx->found_redirect = true;
								return CXChildVisit_Break;
							}
						}
						return CXChildVisit_Continue;
					},
					&asm_ctx
				);

				const std::string mangled = ToStdString(LibClang().clang_Cursor_getMangling(cur));
				if (!mangled.empty() && mangled != expected_plain_sym)
					has_non_plain_mangle = true;

				const int n_p = LibClang().clang_Cursor_getNumArguments(cur);
				for (int pi = 0; pi < n_p && !has_pass_obj_size; ++pi)
				{
					CXCursor pcur = LibClang().clang_Cursor_getArgument(cur, static_cast<unsigned>(pi));
					struct AttrCheckCtx
					{
						decltype(cursor_has_token)* check_fn;
						bool*                       found;
					} attr_ctx{&cursor_has_token, &has_pass_obj_size};
					LibClang().clang_visitChildren(
						pcur,
						[](CXCursor child, CXCursor, CXClientData data) -> CXChildVisitResult
						{
							auto* ctx = static_cast<AttrCheckCtx*>(data);
							const CXCursorKind ck = LibClang().clang_getCursorKind(child);
							if (ck >= CXCursor_FirstAttr && ck <= CXCursor_LastAttr)
							{
								if ((*ctx->check_fn)(
										child,
										{"pass_object_size",
										 "__pass_object_size__",
										 "pass_dynamic_object_size",
										 "__pass_dynamic_object_size__"}
									))
								{
									*ctx->found = true;
									return CXChildVisit_Break;
								}
							}
							return CXChildVisit_Continue;
						},
						&attr_ctx
					);
				}

				const CXType ft       = LibClang().clang_getCursorType(cur);
				const CXType canon_ft = LibClang().clang_getCanonicalType(ft);
				int          rank     = 0;
				if (canon_ft.kind == CXType_FunctionProto)
				{
					rank = 100;
					for (int pi = 0; pi < n_p; ++pi)
					{
						CXCursor pcur =
							LibClang().clang_Cursor_getArgument(cur, static_cast<unsigned>(pi));
						if (!ToStdString(LibClang().clang_getCursorSpelling(pcur)).empty())
							++rank;
					}
				}
				if (rank > best_rank)
				{
					best_rank   = rank;
					best_cursor = cur;
				}
			}

			if (non_external_linkage)
			{
				AddImportError(
					result.diagnostics,
					"cannot directly import `static inline` or internal-linkage C function `" + sym
						+ "`",
					"internal/inline C functions have no external link symbol; wrap `" + sym
						+ "` in a non-static C shim function"
				);
				continue;
			}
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
			if (has_non_plain_mangle)
			{
				AddImportError(
					result.diagnostics,
					"cannot import C function `" + sym
						+ "` with non-plain C mangling (e.g. `overloadable`)",
					"mangled C declarations are outside the narrow C ABI subset; wrap in a plain C "
					"shim"
				);
				continue;
			}
			if (has_pass_obj_size)
			{
				AddImportError(
					result.diagnostics,
					"cannot import C function `" + sym
						+ "` with `pass_object_size` parameter attribute",
					"implicit size-argument ABI extensions are outside the narrow C ABI subset; "
					"wrap in a plain C shim"
				);
				continue;
			}

			const CXCursor cursor   = best_cursor;
			const CXType   fn_type  = LibClang().clang_getCursorType(cursor);
			const CXType   canon_ft = LibClang().clang_getCanonicalType(fn_type);
			if (canon_ft.kind == CXType_FunctionNoProto)
			{
				AddImportError(
					result.diagnostics,
					"cannot import unprototyped C function `" + sym + "`"
				);
				continue;
			}
			if (LibClang().clang_isFunctionTypeVariadic(canon_ft) != 0)
			{
				AddImportError(
					result.diagnostics,
					"cannot import variadic C function `" + sym + "`",
					"variadic calls are outside the narrow C ABI subset; wrap in a fixed-arity C "
					"shim"
				);
				continue;
			}
			const CXCallingConv cc = LibClang().clang_getFunctionTypeCallingConv(canon_ft);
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

			std::string type_err;
			auto        ret_type = LowerCType(
                LibClang().clang_getResultType(fn_type),
                true,
                record_usr_to_name,
                enum_usr_to_name,
                imported_aliases,
                type_err,
                false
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
				const CXType arg_ty =
					LibClang().clang_getArgType(fn_type, static_cast<unsigned>(i));
				const CXType canon_arg = LibClang().clang_getCanonicalType(arg_ty);
				std::string  arg_err;
				auto         lowered = LowerCType(
                    arg_ty,
                    false,
                    record_usr_to_name,
                    enum_usr_to_name,
                    imported_aliases,
                    arg_err,
                    true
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
				param.type = std::move(*lowered);
				bool is_restrict =
					LibClang().clang_isRestrictQualifiedType(arg_ty) != 0
					|| LibClang().clang_isRestrictQualifiedType(canon_arg) != 0;
				// Also inspect parameter cursors across redeclarations for `restrict` on
				// typedef/adjusted pointer parameters.
				if (!is_restrict)
				{
					for (const CXCursor& cur: decls)
					{
						if (i < LibClang().clang_Cursor_getNumArguments(cur))
						{
							CXCursor pcur =
								LibClang().clang_Cursor_getArgument(cur, static_cast<unsigned>(i));
							CXType pt  = LibClang().clang_getCursorType(pcur);
							CXType cpt = LibClang().clang_getCanonicalType(pt);
							if (LibClang().clang_isRestrictQualifiedType(pt) != 0
							    || LibClang().clang_isRestrictQualifiedType(cpt) != 0)
							{
								is_restrict = true;
								break;
							}
						}
					}
				}
				param.noalias =
					param.type.kind == TypeSyntax::Kind::Pointer && is_restrict;
				std::string pname;
				for (const CXCursor& cur: decls)
				{
					if (i < LibClang().clang_Cursor_getNumArguments(cur))
					{
						CXCursor pcur =
							LibClang().clang_Cursor_getArgument(cur, static_cast<unsigned>(i));
						const std::string cand =
							ToStdString(LibClang().clang_getCursorSpelling(pcur));
						if (!cand.empty())
						{
							pname = cand;
							break;
						}
					}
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

		std::string probed_rv64_abi;
		if (is_riscv64_target)
		{
			// Probe libclang's authoritative builtin RV64 ABI macros in an isolated TU with
			// NO user headers or `-D` defines so user macros (e.g. `-D__riscv_float_abi_double=1`)
			// can never spoof the target ABI.
			static constexpr const char kRvAbiProbeSrc[] =
				"#if defined(__riscv_abi_rve)\n"
				"enum __rhenium_internal_rv_abi_probe_e { __rhenium_internal_rv_abi_probe = 4 };\n"
				"#elif defined(__riscv_float_abi_quad)\n"
				"enum __rhenium_internal_rv_abi_probe_e { __rhenium_internal_rv_abi_probe = 5 };\n"
				"#elif defined(__riscv_float_abi_double)\n"
				"enum __rhenium_internal_rv_abi_probe_e { __rhenium_internal_rv_abi_probe = 3 };\n"
				"#elif defined(__riscv_float_abi_single)\n"
				"enum __rhenium_internal_rv_abi_probe_e { __rhenium_internal_rv_abi_probe = 2 };\n"
				"#elif defined(__riscv_float_abi_soft)\n"
				"enum __rhenium_internal_rv_abi_probe_e { __rhenium_internal_rv_abi_probe = 1 };\n"
				"#endif\n";
			const std::string        probe_target_arg = "--target=" + target;
			const char*              probe_argv[]     = {"-x", "c", "-std=c11", probe_target_arg.c_str()};
			CXUnsavedFile            probe_unsaved{};
			probe_unsaved.Filename                    = "__rhenium_rv_abi_probe.c";
			probe_unsaved.Contents                    = kRvAbiProbeSrc;
			probe_unsaved.Length                      = sizeof(kRvAbiProbeSrc) - 1u;
			CXTranslationUnit probe_tu                = nullptr;
			if (LibClang().clang_parseTranslationUnit2(
					index,
					probe_unsaved.Filename,
					probe_argv,
					4,
					&probe_unsaved,
					1,
					CXTranslationUnit_None,
					&probe_tu
				)
			        == CXError_Success
			    && probe_tu != nullptr)
			{
				struct ProbeCtx
				{
					std::string* abi;
				} pctx{&probed_rv64_abi};
				LibClang().clang_visitChildren(
					LibClang().clang_getTranslationUnitCursor(probe_tu),
					[](CXCursor cur, CXCursor, CXClientData data) -> CXChildVisitResult
					{
						if (LibClang().clang_getCursorKind(cur) == CXCursor_EnumDecl
						    && ToStdString(LibClang().clang_getCursorSpelling(cur))
						           == "__rhenium_internal_rv_abi_probe_e")
						{
							EnumCollector ec;
							ec.is_unsigned = false;
							LibClang().clang_visitChildren(cur, CollectEnumCasesVisitor, &ec);
							auto* ctx = static_cast<ProbeCtx*>(data);
							for (const auto& [ename, eval]: ec.signed_cases)
							{
								if (ename != "__rhenium_internal_rv_abi_probe")
									continue;
								if (eval == 5)
									*ctx->abi = "lp64q";
								else if (eval == 4)
									*ctx->abi = "lp64e";
								else if (eval == 3)
									*ctx->abi = "lp64d";
								else if (eval == 2)
									*ctx->abi = "lp64f";
								else if (eval == 1)
									*ctx->abi = "lp64";
							}
							return CXChildVisit_Break;
						}
						return CXChildVisit_Continue;
					},
					&pctx
				);
				LibClang().clang_disposeTranslationUnit(probe_tu);
			}
		}

		LibClang().clang_disposeTranslationUnit(tu);
		LibClang().clang_disposeIndex(index);

		if (HasErrors(result.diagnostics))
			return result;

		if (is_riscv64_target && probed_rv64_abi.empty())
		{
			AddImportError(
				result.diagnostics,
				"cannot determine authoritative RV64 floating-point ABI from libclang for target `"
					+ target + "`",
				"refusing to emit an untagged RV64 C-import interface"
			);
			return result;
		}

		InterfaceMetadata metadata;
		metadata.target_triple =
			probed_rv64_abi.empty() ? target : (target + ";abi=" + probed_rv64_abi);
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
