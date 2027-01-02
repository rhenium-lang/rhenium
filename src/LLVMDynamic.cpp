#include "LLVMDynamic.h"

#ifndef RHENIUM_STATIC_LLVM
#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <dlfcn.h>
#endif

#include <cstdlib>
#include <cstring>
#include <sstream>
#include <string>
#include <vector>
#endif

namespace Rhenium
{
#ifdef RHENIUM_STATIC_LLVM
	bool DynamicLLVMApi::EnsureLoaded(std::string& error)
	{
		error.clear();
		std::lock_guard<std::mutex> lock(m_fatal_mutex);
		if (m_pending_fatal_handler != nullptr && !m_fatal_installed)
		{
			LLVMInstallFatalErrorHandler(m_pending_fatal_handler);
			m_fatal_installed = true;
		}
		return true;
	}

	bool DynamicLLVMApi::IsLoaded() const
	{
		return true;
	}
#else
	namespace
	{
#if defined(_WIN32)
		void* OpenDynamicLibrary(const std::string& path, std::string& error)
		{
			HMODULE library = nullptr;
			if (path.find_first_of("\\/") != std::string::npos)
			{
				// Win32 LoadLibraryExA requires backslashes for LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR
				// and LOAD_WITH_ALTERED_SEARCH_PATH to resolve sibling DLL dependencies.
				std::string win_path = path;
				for (char& ch: win_path)
				{
					if (ch == '/')
						ch = '\\';
				}
				library = LoadLibraryExA(
					win_path.c_str(),
					nullptr,
					LOAD_LIBRARY_SEARCH_DLL_LOAD_DIR | LOAD_LIBRARY_SEARCH_DEFAULT_DIRS
				);
				if (library == nullptr)
					library = LoadLibraryExA(
						win_path.c_str(), nullptr, LOAD_WITH_ALTERED_SEARCH_PATH
					);
			}
			else
			{
				library = LoadLibraryA(path.c_str());
			}
			if (library == nullptr)
			{
				error = "LoadLibrary failed (error " + std::to_string(GetLastError()) + ")";
				return nullptr;
			}
			return static_cast<void*>(library);
		}

		void CloseDynamicLibrary(void* library)
		{
			if (library != nullptr)
				FreeLibrary(static_cast<HMODULE>(library));
		}

		template<typename Function>
		bool
		ResolveFunction(void* library, const char* name, Function& function, std::string& error)
		{
			FARPROC address = GetProcAddress(static_cast<HMODULE>(library), name);
			if (address == nullptr)
			{
				error = std::string("missing LLVM C API symbol `") + name + "`";
				return false;
			}
			static_assert(sizeof(function) == sizeof(address));
			std::memcpy(&function, &address, sizeof(function));
			return true;
		}
#else
		void* OpenDynamicLibrary(const std::string& path, std::string& error)
		{
			dlerror();
			void* library = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
			if (library == nullptr)
			{
				const char* msg = dlerror();
				error           = msg == nullptr ? "unable to load" : msg;
				return nullptr;
			}
			return library;
		}

		void CloseDynamicLibrary(void* library)
		{
			if (library != nullptr)
				dlclose(library);
		}

		template<typename Function>
		bool
		ResolveFunction(void* library, const char* name, Function& function, std::string& error)
		{
			dlerror();
			void*       address       = dlsym(library, name);
			const char* dynamic_error = dlerror();
			if (dynamic_error != nullptr || address == nullptr)
			{
				error = std::string("missing LLVM C API symbol `") + name + "`";
				if (dynamic_error != nullptr)
					error += ": " + std::string(dynamic_error);
				return false;
			}
			function = reinterpret_cast<Function>(address);
			return true;
		}
#endif
	}  // namespace

	bool DynamicLLVMApi::EnsureLoaded(std::string& error)
	{
		std::call_once(m_load_once, [this]() { Load(); });
		error = m_load_error;
		if (m_library == nullptr)
			return false;
		std::lock_guard<std::mutex> lock(m_fatal_mutex);
		if (m_pending_fatal_handler != nullptr && !m_fatal_installed
		    && LLVMInstallFatalErrorHandler != nullptr)
		{
			LLVMInstallFatalErrorHandler(m_pending_fatal_handler);
			m_fatal_installed = true;
		}
		return true;
	}

	bool DynamicLLVMApi::IsLoaded() const
	{
		return m_library != nullptr;
	}

	void DynamicLLVMApi::Load()
	{
		std::vector<std::string> candidates;
		if (const char* override_library = std::getenv("RHENIUM_LLVM_LIBRARY");
		    override_library != nullptr && override_library[0] != '\0')
		{
			candidates.emplace_back(override_library);
		}
		else
		{
#if defined(__APPLE__)
			candidates = {
				"libLLVM.dylib",
				"/opt/homebrew/opt/llvm/lib/libLLVM.dylib",
				"/usr/local/opt/llvm/lib/libLLVM.dylib",
				"/opt/homebrew/opt/llvm@22/lib/libLLVM.dylib",
				"/opt/homebrew/opt/llvm@21/lib/libLLVM.dylib",
				"/opt/homebrew/opt/llvm@20/lib/libLLVM.dylib",
				"/opt/homebrew/opt/llvm@19/lib/libLLVM.dylib",
			};
#elif defined(_WIN32)
			candidates = {
				"LLVM-C.dll",
				"libLLVM-23.dll",
				"libLLVM-22.dll",
				"libLLVM-21.dll",
				"libLLVM-20.dll",
				"libLLVM-19.dll",
				"libLLVM.dll",
			};
#else
			candidates = {
				"libLLVM-22.so",
				"libLLVM-22.so.1",
				"libLLVM.so.22.1",
				"libLLVM.so.22",
				"libLLVM-21.so",
				"libLLVM-21.so.1",
				"libLLVM.so.21.1",
				"libLLVM.so.21",
				"libLLVM-20.so",
				"libLLVM-20.so.1",
				"libLLVM.so.20.1",
				"libLLVM.so.20",
				"libLLVM-19.so",
				"libLLVM-19.so.1",
				"libLLVM.so.19.1",
				"libLLVM.so.19",
				"libLLVM.so",
			};
#endif
		}

		std::ostringstream failures;
		for (const std::string& candidate: candidates)
		{
			std::string open_error;
			void*       library = OpenDynamicLibrary(candidate, open_error);
			if (library == nullptr)
			{
				failures << candidate << ": " << open_error << '\n';
				continue;
			}

			bool        complete = true;
			std::string symbol_error;
#define RHENIUM_LOAD_LLVM_FUNCTION(name)                                                          \
	if (complete && !ResolveFunction(library, #name, name, symbol_error))                          \
		complete = false;
			RHENIUM_LLVM_C_API_FUNCTIONS(RHENIUM_LOAD_LLVM_FUNCTION)
#undef RHENIUM_LOAD_LLVM_FUNCTION

			if (complete)
			{
				std::string optional_error;
#define RHENIUM_LOAD_OPTIONAL_RISCV_FUNCTION(name)                                                \
	if (!ResolveFunction(library, #name, name, optional_error))                                   \
		name = nullptr;
				RHENIUM_LLVM_OPTIONAL_RISCV_FUNCTIONS(RHENIUM_LOAD_OPTIONAL_RISCV_FUNCTION)
#undef RHENIUM_LOAD_OPTIONAL_RISCV_FUNCTION
#define RHENIUM_LOAD_OPTIONAL_WEBASSEMBLY_FUNCTION(name)                                          \
	if (!ResolveFunction(library, #name, name, optional_error))                                   \
		name = nullptr;
				RHENIUM_LLVM_OPTIONAL_WEBASSEMBLY_FUNCTIONS(                                      \
					RHENIUM_LOAD_OPTIONAL_WEBASSEMBLY_FUNCTION                                    \
				)
#undef RHENIUM_LOAD_OPTIONAL_WEBASSEMBLY_FUNCTION
#define RHENIUM_LOAD_OPTIONAL_GEP_NOWRAP_FUNCTION(name)                                           \
	if (!ResolveFunction(library, #name, name, optional_error))                                   \
		name = nullptr;
				RHENIUM_LLVM_OPTIONAL_GEP_NOWRAP_FUNCTIONS(                                       \
					RHENIUM_LOAD_OPTIONAL_GEP_NOWRAP_FUNCTION                                     \
				)
#undef RHENIUM_LOAD_OPTIONAL_GEP_NOWRAP_FUNCTION
				m_library = library;
				return;
			}

			failures << candidate << ": " << symbol_error << '\n';
			CloseDynamicLibrary(library);
		}

		m_load_error = "unable to load a complete LLVM C API\n" + failures.str();
	}
#endif

	void DynamicLLVMApi::RegisterFatalErrorHandler(LLVMFatalErrorHandler handler)
	{
		std::lock_guard<std::mutex> lock(m_fatal_mutex);
		m_pending_fatal_handler = handler;
		if (IsLoaded() && handler != nullptr && LLVMInstallFatalErrorHandler != nullptr)
		{
			LLVMInstallFatalErrorHandler(handler);
			m_fatal_installed = true;
		}
	}

	void DynamicLLVMApi::ClearFatalErrorHandler()
	{
		std::lock_guard<std::mutex> lock(m_fatal_mutex);
		m_pending_fatal_handler = nullptr;
		if (m_fatal_installed && IsLoaded() && LLVMResetFatalErrorHandler != nullptr)
			LLVMResetFatalErrorHandler();
		m_fatal_installed = false;
	}

	bool DynamicLLVMApi::HasRISCVTarget() const
	{
		return LLVMInitializeRISCVTargetInfo != nullptr && LLVMInitializeRISCVTarget != nullptr
		    && LLVMInitializeRISCVTargetMC != nullptr && LLVMInitializeRISCVAsmPrinter != nullptr
		    && LLVMInitializeRISCVAsmParser != nullptr;
	}

	bool DynamicLLVMApi::HasWebAssemblyTarget() const
	{
		return LLVMInitializeWebAssemblyTargetInfo != nullptr
		    && LLVMInitializeWebAssemblyTarget != nullptr
		    && LLVMInitializeWebAssemblyTargetMC != nullptr
		    && LLVMInitializeWebAssemblyAsmPrinter != nullptr
		    && LLVMInitializeWebAssemblyAsmParser != nullptr;
	}

	void DynamicLLVMApi::InitializeTargets()
	{
		std::call_once(
			m_target_once,
			[this]()
			{
				LLVMInitializeX86TargetInfo();
				LLVMInitializeX86Target();
				LLVMInitializeX86TargetMC();
				LLVMInitializeX86AsmPrinter();
				LLVMInitializeX86AsmParser();
				LLVMInitializeAArch64TargetInfo();
				LLVMInitializeAArch64Target();
				LLVMInitializeAArch64TargetMC();
				LLVMInitializeAArch64AsmPrinter();
				LLVMInitializeAArch64AsmParser();
				if (HasRISCVTarget())
				{
					LLVMInitializeRISCVTargetInfo();
					LLVMInitializeRISCVTarget();
					LLVMInitializeRISCVTargetMC();
					LLVMInitializeRISCVAsmPrinter();
					LLVMInitializeRISCVAsmParser();
				}
				if (HasWebAssemblyTarget())
				{
					LLVMInitializeWebAssemblyTargetInfo();
					LLVMInitializeWebAssemblyTarget();
					LLVMInitializeWebAssemblyTargetMC();
					LLVMInitializeWebAssemblyAsmPrinter();
					LLVMInitializeWebAssemblyAsmParser();
				}
			}
		);
	}

	DynamicLLVMApi& LLVM()
	{
		static DynamicLLVMApi api;
		return api;
	}
}  // namespace Rhenium
