#include "Compiler.h"

#include <gtest/gtest.h>

#include <cstdio>
#include <cstdlib>
#include <string>

namespace
{
	using namespace Rhenium;

	TEST(RheniumLLVMLoader, ReportsAnUnavailableConfiguredLibrary)
	{
		ASSERT_EQ(setenv("RHENIUM_LLVM_LIBRARY", "/definitely/missing/libLLVM.so", 1), 0);
		CompileOptions options;
		options.input_name   = "loader_error.rhn";
		options.object_path  = "loader-error-must-not-exist.o";
		options.link         = false;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 main() {
    return 0i32;
}
)rhn",
			options
		);

#ifdef RHENIUM_STATIC_LLVM
		if (options.object_path)
			std::remove(options.object_path->c_str());
		EXPECT_FALSE(HasErrors(result.diagnostics));
		EXPECT_TRUE(result.object_emitted);
		EXPECT_FALSE(result.llvm_ir.empty());
#else
		ASSERT_TRUE(HasErrors(result.diagnostics));
		ASSERT_FALSE(result.diagnostics.empty());
		EXPECT_EQ(result.diagnostics.back().phase, DiagnosticPhase::CodeGenerator);
		EXPECT_EQ(result.diagnostics.back().message, "failed to load LLVM");
		EXPECT_NE(
			result.diagnostics.back().detail.find("/definitely/missing/libLLVM.so"),
			std::string::npos
		);
		EXPECT_FALSE(result.object_emitted);
		EXPECT_TRUE(result.llvm_ir.empty());
#endif
	}
}  // namespace
