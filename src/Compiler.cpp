#include "Compiler.h"

#include "ForeignABI.h"
#include "ModuleInterface.h"
#include "Parser.h"
#include "Semantics.h"

#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

extern char** environ;

namespace Rhenium
{
	namespace
	{
		void Append(std::vector<Diagnostic>& destination, std::vector<Diagnostic> source)
		{
			destination.insert(
				destination.end(),
				std::make_move_iterator(source.begin()),
				std::make_move_iterator(source.end())
			);
		}

		void DriverError(
			std::vector<Diagnostic>& diagnostics,
			const std::string&       message,
			const std::string&       detail = {}
		)
		{
			diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Driver,
					SourceSpan{},
					message,
					detail,
				}
			);
		}

		bool WriteText(
			const std::string&       path,
			const std::string&       contents,
			std::vector<Diagnostic>& diagnostics
		)
		{
			std::ofstream output(path, std::ios::binary | std::ios::trunc);
			if (!output)
			{
				DriverError(diagnostics, "cannot open output file `" + path + "`");
				return false;
			}
			output.write(contents.data(), static_cast<std::streamsize>(contents.size()));
			if (!output)
			{
				DriverError(diagnostics, "failed while writing output file `" + path + "`");
				return false;
			}
			return true;
		}

		std::string TemporaryObject(std::vector<Diagnostic>& diagnostics)
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			const int         descriptor = mkstemp(pattern.data());
			if (descriptor < 0)
			{
				DriverError(
					diagnostics,
					"cannot create a temporary object file",
					std::strerror(errno)
				);
				return {};
			}
			close(descriptor);
			return pattern.data();
		}

		std::string PinnedTool(std::string_view tool)
		{
#if defined(RHENIUM_SYSTEM_BIN_DIR)
			std::string path = std::string(RHENIUM_SYSTEM_BIN_DIR) + "/" + std::string(tool);
			if (access(path.c_str(), X_OK) == 0)
				return path;
#else
			(void)tool;
#endif
			return {};
		}

		std::string LinkerDriver()
		{
			const char* configured = std::getenv("RHENIUM_CC");
			if (configured && *configured)
				return configured;
			if (std::string pinned = PinnedTool("clang"); !pinned.empty())
				return pinned;
			if (access("/usr/bin/clang", X_OK) == 0)
				return "/usr/bin/clang";
			return "clang";
		}

		std::string ArchiveDriver()
		{
			const char* configured = std::getenv("RHENIUM_AR");
			if (configured && *configured)
				return configured;
			if (std::string pinned = PinnedTool("llvm-ar"); !pinned.empty())
				return pinned;
			if (access("/usr/bin/llvm-ar", X_OK) == 0)
				return "/usr/bin/llvm-ar";
			if (access("/usr/bin/ar", X_OK) == 0)
				return "/usr/bin/ar";
			return "llvm-ar";
		}

		bool RunDriver(
			const std::string&       driver,
			std::vector<std::string> arguments_storage,
			std::string_view         action,
			std::vector<Diagnostic>& diagnostics
		)
		{
			arguments_storage.insert(arguments_storage.begin(), driver);
			std::vector<char*> arguments;
			arguments.reserve(arguments_storage.size() + 1);
			for (std::string& argument: arguments_storage)
				arguments.push_back(argument.data());
			arguments.push_back(nullptr);

			pid_t     process = 0;
			const int spawn_status =
				posix_spawnp(&process, driver.c_str(), nullptr, nullptr, arguments.data(), environ);
			if (spawn_status != 0)
			{
				DriverError(
					diagnostics,
					"failed to start native " + std::string(action) + " driver `" + driver + "`",
					std::strerror(spawn_status)
				);
				return false;
			}
			int status = 0;
			if (waitpid(process, &status, 0) < 0)
			{
				DriverError(
					diagnostics,
					"failed while waiting for native " + std::string(action),
					std::strerror(errno)
				);
				return false;
			}
			if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
			{
				DriverError(
					diagnostics,
					"native " + std::string(action) + " failed",
					WIFEXITED(status) ? "exit status " + std::to_string(WEXITSTATUS(status))
									  : "terminated by a signal"
				);
				return false;
			}
			return true;
		}

		struct TemporaryArchiveLocation
		{
			std::string directory;
			std::string archive;
		};

		TemporaryArchiveLocation TemporaryArchive(
			const std::string&       output_path,
			std::vector<Diagnostic>& diagnostics
		)
		{
			const std::string template_path = output_path + ".dir-XXXXXX";
			std::vector<char> pattern(template_path.begin(), template_path.end());
			pattern.push_back('\0');
			char* created = mkdtemp(pattern.data());
			if (created == nullptr)
			{
				DriverError(
					diagnostics,
					"cannot create a temporary directory beside `" + output_path + "`",
					std::strerror(errno)
				);
				return {};
			}
			std::string directory(created);
			return TemporaryArchiveLocation{directory, directory + "/archive.a"};
		}

		std::string DirectoryOf(const std::string& path)
		{
			if (path.empty() || path.front() == '<')
				return {};
			const std::size_t slash = path.find_last_of("/\\");
			if (slash == std::string::npos)
				return ".";
			return slash == 0 ? "/" : path.substr(0, slash);
		}

		std::vector<std::shared_ptr<LoadedModuleInterface>> LoadImportedInterfaces(
			const Module&                   module,
			const std::vector<std::string>& search_paths,
			std::vector<Diagnostic>&        diagnostics
		)
		{
			std::vector<std::shared_ptr<LoadedModuleInterface>> loaded_list;
			if (module.imports.empty())
				return loaded_list;
			std::unordered_map<std::string, std::uint64_t> seen_hashes;
			for (const ImportDecl& imp: module.imports)
			{
				const auto path = ResolveModuleInterfacePath(imp.module_name, search_paths);
				if (!path)
					continue;
				std::string err;
				auto        iface = ReadModuleInterfaceFile(*path, err);
				if (!iface)
				{
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						imp.module_span,
						"failed to load module interface `" + *path + "`",
						err,
					});
					continue;
				}
				if (iface->module_name != imp.module_name)
				{
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						imp.module_span,
						"module interface `" + *path + "` declares module `" + iface->module_name
							+ "`, expected `" + imp.module_name + "`",
						{},
					});
					continue;
				}
				seen_hashes[iface->module_name] = iface->interface_hash;
				loaded_list.push_back(std::make_shared<LoadedModuleInterface>(std::move(*iface)));
			}
			// Also check transitive dependencies on disk for stale interface hashes.
			for (const auto& iface: loaded_list)
			{
				for (const InterfaceDependency& dep: iface->dependencies)
				{
					if (seen_hashes.count(dep.module_name) != 0)
						continue;
					const auto dep_path = ResolveModuleInterfacePath(dep.module_name, search_paths);
					if (!dep_path)
						continue;
					std::string err;
					auto        dep_iface = ReadModuleInterfaceFile(*dep_path, err);
					if (dep_iface && dep_iface->interface_hash != dep.interface_hash)
					{
						diagnostics.push_back(Diagnostic{
							DiagnosticSeverity::Error,
							DiagnosticPhase::Driver,
							SourceSpan{},
							"stale module interface: `" + iface->module_name
								+ "` was built against a different interface of `"
								+ dep.module_name + "`",
							"rebuild `" + iface->module_name + "` against the current `"
								+ *dep_path + "`",
						});
					}
				}
			}
			return loaded_list;
		}
	}  // namespace

	CompileResult Compiler::Compile(const std::string& source, const CompileOptions& options) const
	{
		CompileResult result;
		ParseResult   parsed = Parser(source).ParseModule();
		Append(result.diagnostics, parsed.diagnostics);
		if (HasErrors(result.diagnostics) || !parsed.module)
			return result;

		std::vector<std::string> search_paths = options.module_paths;
		if (const std::string input_dir = DirectoryOf(options.input_name); !input_dir.empty())
			search_paths.push_back(input_dir);
		auto loaded_interfaces =
			LoadImportedInterfaces(*parsed.module, search_paths, result.diagnostics);
		if (HasErrors(result.diagnostics))
			return result;

		SemanticModel semantics = TypeChecker().Check(*parsed.module, loaded_interfaces);
		if (!HasErrors(semantics.diagnostics))
			Prover().Prove(*parsed.module, semantics, options.proof_options);
		Append(result.diagnostics, semantics.diagnostics);
		if (HasErrors(result.diagnostics))
			return result;

		if (options.interface_path)
		{
			std::vector<InterfaceDependency> deps;
			deps.reserve(loaded_interfaces.size());
			for (const auto& iface: loaded_interfaces)
				deps.push_back(InterfaceDependency{iface->module_name, iface->interface_hash});
			InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module, deps);
			result.interface_hash       = emitted.interface_hash;
			std::string write_err;
			if (!WriteModuleInterfaceFile(*options.interface_path, emitted.bytes, write_err))
				DriverError(result.diagnostics, write_err);
			else
				result.interface_emitted = true;
		}
		if (HasErrors(result.diagnostics) || options.check_only)
			return result;

		bool                       temporary_object = false;
		std::optional<std::string> object_path      = options.object_path;
		if (options.link && !object_path)
		{
			object_path      = TemporaryObject(result.diagnostics);
			temporary_object = true;
		}
		if (HasErrors(result.diagnostics))
			return result;

		LLVMCodegenOptions codegen_options;
		codegen_options.module_name =
			parsed.module->name.empty() ? options.input_name : parsed.module->name;
		codegen_options.source_path   = options.input_name;
		codegen_options.target_triple = options.target_triple;
		codegen_options.optimize      = options.optimize;
		codegen_options.debug_info    = options.debug_info;
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, codegen_options, object_path);
		result.llvm_ir        = std::move(generated.llvm_ir);
		result.object_emitted = generated.object_emitted;
		Append(result.diagnostics, std::move(generated.diagnostics));
		if (!HasErrors(result.diagnostics) && options.header_path)
		{
			result.foreign_header = GenerateForeignHeader(*parsed.module, semantics);
			result.header_emitted =
				WriteText(*options.header_path, result.foreign_header, result.diagnostics);
		}
		if (!HasErrors(result.diagnostics) && options.ir_path)
			WriteText(*options.ir_path, result.llvm_ir, result.diagnostics);

		if (!HasErrors(result.diagnostics) && options.link && object_path && result.object_emitted)
		{
			std::vector<std::string> link_objects;
			link_objects.push_back(*object_path);
			link_objects.insert(
				link_objects.end(),
				options.extra_link_inputs.begin(),
				options.extra_link_inputs.end()
			);
			if (options.output_kind == LinkedOutputKind::StaticLibrary)
				result.linked_output_emitted =
					Archive(link_objects, options.output_path, result.diagnostics);
			else
				result.linked_output_emitted = Link(
					link_objects,
					options.output_path,
					generated.target_triple,
					options.output_kind == LinkedOutputKind::SharedLibrary,
					result.diagnostics
				);
			result.executable_linked =
				options.output_kind == LinkedOutputKind::Executable && result.linked_output_emitted;
		}

		if (temporary_object && object_path)
			std::remove(object_path->c_str());
		return result;
	}

	CompileResult Compiler::CompileFiles(
		const std::vector<std::string>& input_paths,
		const CompileOptions&           options
	) const
	{
		CompileResult result;
		if (input_paths.empty())
		{
			DriverError(result.diagnostics, "no input files specified");
			return result;
		}
		struct Unit
		{
			std::string             path;
			std::string             source;
			std::string             module_name;
			std::vector<std::string> imports;
		};
		std::vector<Unit> units;
		units.reserve(input_paths.size());
		std::unordered_map<std::string, std::size_t> module_to_unit;
		for (const std::string& path: input_paths)
		{
			auto source = ReadSourceFile(path);
			if (!source)
			{
				DriverError(
					result.diagnostics,
					"cannot read `" + path + "`",
					std::strerror(errno)
				);
				return result;
			}
			ParseResult parsed = Parser(*source).ParseModule();
			if (HasErrors(parsed.diagnostics) || !parsed.module)
			{
				for (Diagnostic& d: parsed.diagnostics)
					d.message = path + ": " + d.message;
				Append(result.diagnostics, std::move(parsed.diagnostics));
				return result;
			}
			Unit unit;
			unit.path        = path;
			unit.source      = std::move(*source);
			unit.module_name = parsed.module->name;
			for (const ImportDecl& imp: parsed.module->imports)
				unit.imports.push_back(imp.module_name);
			if (!unit.module_name.empty())
			{
				if (!module_to_unit.emplace(unit.module_name, units.size()).second)
				{
					DriverError(
						result.diagnostics,
						"duplicate module `" + unit.module_name + "` across input files"
					);
					return result;
				}
			}
			units.push_back(std::move(unit));
		}

		// Topological sort by intra-build module imports (Kahn's algorithm).
		const std::size_t n = units.size();
		std::vector<std::vector<std::size_t>> dependents(n);
		std::vector<std::size_t>              in_degree(n, 0);
		for (std::size_t idx = 0; idx < n; ++idx)
		{
			std::unordered_set<std::size_t> seen_deps;
			for (const std::string& dep_name: units[idx].imports)
			{
				const auto found = module_to_unit.find(dep_name);
				if (found == module_to_unit.end())
					continue;
				if (found->second == idx)
				{
					DriverError(
						result.diagnostics,
						"module `" + dep_name + "` cannot import itself"
					);
					return result;
				}
				if (seen_deps.insert(found->second).second)
				{
					dependents[found->second].push_back(idx);
					++in_degree[idx];
				}
			}
		}
		std::vector<std::size_t> order;
		order.reserve(n);
		std::vector<std::size_t> ready;
		for (std::size_t idx = 0; idx < n; ++idx)
			if (in_degree[idx] == 0)
				ready.push_back(idx);
		while (!ready.empty())
		{
			const std::size_t cur = ready.back();
			ready.pop_back();
			order.push_back(cur);
			for (std::size_t dep_idx: dependents[cur])
				if (--in_degree[dep_idx] == 0)
					ready.push_back(dep_idx);
		}
		if (order.size() != n)
		{
			DriverError(result.diagnostics, "circular module import dependency among input files");
			return result;
		}

		std::vector<char> dir_pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'm', 'o', 'd', 's', '-', 'X', 'X', 'X', 'X', 'X',
		                              'X', '\0'};
		char*             created_dir = mkdtemp(dir_pattern.data());
		if (!created_dir)
		{
			DriverError(
				result.diagnostics,
				"cannot create temporary module staging directory",
				std::strerror(errno)
			);
			return result;
		}
		const std::string        staging_dir(created_dir);
		std::vector<std::string> temp_files;
		std::vector<std::string> object_paths;
		auto cleanup = [&]()
		{
			for (const std::string& f: temp_files)
				std::remove(f.c_str());
			rmdir(staging_dir.c_str());
		};

		std::string target_triple = options.target_triple;
		for (std::size_t step = 0; step < order.size(); ++step)
		{
			const Unit&    unit = units[order[step]];
			CompileOptions unit_opts;
			unit_opts.input_name    = unit.path;
			unit_opts.target_triple = options.target_triple;
			unit_opts.proof_options = options.proof_options;
			unit_opts.optimize      = options.optimize;
			unit_opts.debug_info    = options.debug_info;
			unit_opts.check_only    = options.check_only;
			unit_opts.link          = false;
			unit_opts.module_paths.push_back(staging_dir);
			unit_opts.module_paths.insert(
				unit_opts.module_paths.end(),
				options.module_paths.begin(),
				options.module_paths.end()
			);
			if (!unit.module_name.empty())
			{
				const std::string rhi_path = staging_dir + "/" + unit.module_name + ".rhi";
				unit_opts.interface_path   = rhi_path;
				temp_files.push_back(rhi_path);
			}
			if (!options.check_only)
			{
				const std::string obj_path =
					staging_dir + "/unit_" + std::to_string(step) + ".o";
				unit_opts.object_path = obj_path;
				temp_files.push_back(obj_path);
				object_paths.push_back(obj_path);
			}
			CompileResult unit_res = Compile(unit.source, unit_opts);
			if (HasErrors(unit_res.diagnostics))
			{
				for (Diagnostic& d: unit_res.diagnostics)
					d.message = unit.path + ": " + d.message;
				Append(result.diagnostics, std::move(unit_res.diagnostics));
				cleanup();
				return result;
			}
		}

		if (!options.check_only && options.link && !object_paths.empty())
		{
			std::vector<std::string> all_inputs = object_paths;
			all_inputs.insert(
				all_inputs.end(),
				options.extra_link_inputs.begin(),
				options.extra_link_inputs.end()
			);
			if (options.output_kind == LinkedOutputKind::StaticLibrary)
				result.linked_output_emitted =
					Archive(all_inputs, options.output_path, result.diagnostics);
			else
				result.linked_output_emitted = Link(
					all_inputs,
					options.output_path,
					target_triple,
					options.output_kind == LinkedOutputKind::SharedLibrary,
					result.diagnostics
				);
			result.executable_linked =
				options.output_kind == LinkedOutputKind::Executable && result.linked_output_emitted;
		}
		cleanup();
		return result;
	}

	bool Compiler::Link(
		const std::vector<std::string>& object_paths,
		const std::string&              output_path,
		const std::string&              target_triple,
		bool                            shared,
		std::vector<Diagnostic>&        diagnostics
	) const
	{
		const std::string        driver = LinkerDriver();
		std::vector<std::string> arguments_storage;
		if (!target_triple.empty())
			arguments_storage.push_back("--target=" + target_triple);
		if (shared)
			arguments_storage.push_back("-shared");
		for (const std::string& obj: object_paths)
			arguments_storage.push_back(obj);
		arguments_storage.push_back("-o");
		arguments_storage.push_back(output_path);
		return RunDriver(driver, std::move(arguments_storage), "linker", diagnostics);
	}

	bool Compiler::Archive(
		const std::vector<std::string>& object_paths,
		const std::string&              output_path,
		std::vector<Diagnostic>&        diagnostics
	) const
	{
		const TemporaryArchiveLocation temporary = TemporaryArchive(output_path, diagnostics);
		if (temporary.archive.empty())
			return false;
		const std::string        driver = ArchiveDriver();
		std::vector<std::string> args{"rcs", temporary.archive};
		for (const std::string& obj: object_paths)
			args.push_back(obj);
		if (!RunDriver(driver, std::move(args), "archiver", diagnostics))
		{
			std::remove(temporary.archive.c_str());
			rmdir(temporary.directory.c_str());
			return false;
		}
		if (std::rename(temporary.archive.c_str(), output_path.c_str()) != 0)
		{
			DriverError(
				diagnostics,
				"cannot replace static library `" + output_path + "`",
				std::strerror(errno)
			);
			std::remove(temporary.archive.c_str());
			rmdir(temporary.directory.c_str());
			return false;
		}
		rmdir(temporary.directory.c_str());
		return true;
	}
}  // namespace Rhenium
