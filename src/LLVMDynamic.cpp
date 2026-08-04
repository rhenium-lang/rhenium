#include "LLVMDynamic.h"

#include <dlfcn.h>

#include <array>
#include <cstdlib>
#include <sstream>
#include <string>
#include <vector>

namespace Rhenium::Native
{
	namespace
	{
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
	}  // namespace

	bool DynamicLLVMApi::EnsureLoaded(std::string& error)
	{
		std::call_once(m_load_once, [this]() { Load(); });
		error = m_load_error;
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
			candidates = {
				"libLLVM.so",
				"libLLVM.so.22.1",
				"libLLVM.so.22",
				"libLLVM.so.21.1",
			};
		}

		std::ostringstream failures;
		for (const std::string& candidate: candidates)
		{
			void* library = dlopen(candidate.c_str(), RTLD_NOW | RTLD_LOCAL);
			if (library == nullptr)
			{
				const char* error = dlerror();
				failures << candidate << ": " << (error == nullptr ? "unable to load" : error)
						 << '\n';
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
				m_library = library;
				return;
			}

			failures << candidate << ": " << symbol_error << '\n';
			dlclose(library);
		}

		m_load_error = "unable to load a complete LLVM C API\n" + failures.str();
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
			}
		);
	}

	DynamicLLVMApi& LLVM()
	{
		static DynamicLLVMApi api;
		return api;
	}
}  // namespace Rhenium::Native
