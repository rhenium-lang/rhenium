#pragma once

#include "AST.h"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace Rhenium
{
	struct InterfaceDependency
	{
		std::string   module_name;
		std::uint64_t interface_hash = 0;
	};

	struct InterfaceMetadata
	{
		std::string              target_triple;
		std::vector<std::string> link_libraries;
		std::vector<std::string> link_objects;
	};

	struct LoadedModuleInterface
	{
		std::string                      module_name;
		std::string                      alias;
		std::string                      source_path;
		std::string                      target_triple;
		std::vector<std::string>         link_libraries;
		std::vector<std::string>         link_objects;
		std::uint64_t                    interface_hash = 0;
		std::vector<InterfaceDependency> dependencies;
		std::unique_ptr<Module>          module;
	};

	struct InterfaceEmitResult
	{
		std::vector<std::uint8_t> bytes;
		std::uint64_t             interface_hash = 0;
		std::string               error;
	};

	std::string MangleModuleSymbol(std::string_view module_name, std::string_view symbol_name);

	using FunctionOutFieldMaskMap =
		std::unordered_map<std::string, std::vector<std::pair<bool, std::uint64_t>>>;

	InterfaceEmitResult SerializeModuleInterface(
		const Module&                                         module,
		const std::vector<InterfaceDependency>&               dependencies       = {},
		const InterfaceMetadata&                              metadata           = {},
		const std::unordered_map<std::string, std::uint64_t>& fn_stack_bytes     = {},
		const FunctionOutFieldMaskMap&                        fn_out_field_masks = {},
		const std::unordered_map<std::string, bool>&          cfg_flags          = {}
	);

	std::optional<LoadedModuleInterface> DeserializeModuleInterface(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	);

	std::optional<std::string> ResolveModuleInterfacePath(
		std::string_view                module_name,
		const std::vector<std::string>& search_paths
	);

	bool WriteModuleInterfaceFile(
		const std::string&               path,
		const std::vector<std::uint8_t>& bytes,
		std::string&                     error_out
	);

	std::optional<LoadedModuleInterface> ReadModuleInterfaceFile(
		const std::string& path,
		std::string&       error_out
	);

	// Optional `.rhidoc` companion artifact bound to a `.rhi` interface hash so
	// documentation changes never perturb `.rhi` binary hashes or proof caches.
	struct ModuleDocCompanion
	{
		std::uint64_t                                interface_hash = 0;
		std::string                                  module_name;
		std::string                                  module_documentation;
		std::unordered_map<std::string, std::string> item_documentation;
	};

	std::string CompanionDocPathForInterface(std::string_view rhi_path);

	std::vector<std::uint8_t> SerializeModuleDocCompanion(
		const Module&    module,
		std::string_view source,
		std::uint64_t    interface_hash
	);

	std::optional<ModuleDocCompanion> DeserializeModuleDocCompanion(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	);

	std::optional<ModuleDocCompanion> ReadModuleDocCompanionFile(
		const std::string& path,
		std::string&       error_out
	);
}  // namespace Rhenium
