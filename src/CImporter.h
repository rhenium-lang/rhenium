#pragma once

#include "AST.h"
#include "ModuleInterface.h"
#include "Source.h"

#include <memory>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	struct CApiSpec
	{
		std::string              module_name;
		std::vector<std::string> headers;
		std::vector<std::string> imports;
		std::vector<std::string> link_libraries;
		std::vector<std::string> link_objects;
		std::vector<std::string> defines;
		std::vector<std::string> include_dirs;
	};

	struct CImportOptions
	{
		std::string              target_triple;
		std::string              sysroot;
		std::vector<std::string> extra_include_dirs;
		std::vector<std::string> extra_defines;
		std::vector<std::string> extra_link_objects;
	};

	struct CImportResult
	{
		std::unique_ptr<Module> module;
		InterfaceEmitResult     interface;
		std::string             target_triple;
		std::string             summary;
		std::vector<Diagnostic> diagnostics;
	};

	bool ParseCApiSpec(
		std::string_view         text,
		CApiSpec&                out,
		std::vector<Diagnostic>& diagnostics
	);

	CImportResult ImportCApi(const CApiSpec& spec, const CImportOptions& options = {});

	int RunCImporterCLI(
		const std::vector<std::string>& arguments,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error
	);
}  // namespace Rhenium
