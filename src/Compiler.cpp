#include "Compiler.h"

#include "DocComments.h"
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
#include <filesystem>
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
			output.flush();
			const bool write_ok = static_cast<bool>(output);
			output.close();
			if (!write_ok || !output)
			{
				DriverError(diagnostics, "failed while writing output file `" + path + "`");
				return false;
			}
			return true;
		}

		std::string TempDirectory()
		{
			const char* env_tmp = std::getenv("TMPDIR");
			std::string dir     = (env_tmp && env_tmp[0] != '\0') ? std::string(env_tmp) : "/tmp";
			while (dir.size() > 1 && dir.back() == '/')
				dir.pop_back();
			return dir;
		}

		std::string TemporaryObject(std::vector<Diagnostic>& diagnostics)
		{
			const std::string tmpl = TempDirectory() + "/rhenium-XXXXXX";
			std::vector<char> pattern(tmpl.begin(), tmpl.end());
			pattern.push_back('\0');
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

		std::string FindExecutableOnPath(std::string_view tool)
		{
			const char* path_env = std::getenv("PATH");
			if (!path_env || !*path_env)
				return {};
			std::string_view remaining(path_env);
			while (!remaining.empty())
			{
				const std::size_t sep = remaining.find(':');
				const std::string_view dir =
					sep == std::string_view::npos ? remaining : remaining.substr(0, sep);
				if (!dir.empty())
				{
					std::string candidate(dir);
					if (candidate.back() != '/')
						candidate.push_back('/');
					candidate.append(tool.data(), tool.size());
					if (access(candidate.c_str(), X_OK) == 0)
						return candidate;
				}
				if (sep == std::string_view::npos)
					break;
				remaining.remove_prefix(sep + 1);
			}
			return {};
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

		bool DriverAcceptsClangTargetFlag(std::string_view driver)
		{
			const std::size_t      slash = driver.find_last_of("/\\");
			const std::string_view base  = slash == std::string_view::npos
			                                 ? driver
			                                 : driver.substr(slash + 1);
			if (base.find("clang") != std::string_view::npos)
				return true;
#if defined(__APPLE__)
			if (base == "cc")
				return true;
#endif
			return false;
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
			if (std::string on_path = FindExecutableOnPath("clang"); !on_path.empty())
				return on_path;
			if (access("/usr/bin/cc", X_OK) == 0)
				return "/usr/bin/cc";
			if (std::string on_path = FindExecutableOnPath("cc"); !on_path.empty())
				return on_path;
			if (access("/usr/bin/gcc", X_OK) == 0)
				return "/usr/bin/gcc";
			if (std::string on_path = FindExecutableOnPath("gcc"); !on_path.empty())
				return on_path;
			return "cc";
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

		std::string HostDefaultTriple()
		{
#if defined(__APPLE__)
#if defined(__aarch64__) || defined(__arm64__)
			return "arm64-apple-darwin";
#elif defined(__x86_64__)
			return "x86_64-apple-darwin";
#else
			return "unknown-apple-darwin";
#endif
#elif defined(__aarch64__)
			return "aarch64-unknown-linux-gnu";
#elif defined(__x86_64__)
			return "x86_64-unknown-linux-gnu";
#else
			return "unknown-unknown-linux-gnu";
#endif
		}

		struct NormalizedTriple
		{
			std::string arch;
			std::string os;
			std::string abi;
		};

		NormalizedTriple NormalizeTripleArchOsAbi(std::string_view triple)
		{
			auto split = [](std::string_view s)
			{
				std::vector<std::string> parts;
				std::size_t              pos = 0;
				while (pos <= s.size())
				{
					const std::size_t dash = s.find('-', pos);
					parts.emplace_back(
						dash == std::string_view::npos ? s.substr(pos) : s.substr(pos, dash - pos)
					);
					if (dash == std::string_view::npos)
						break;
					pos = dash + 1;
				}
				return parts;
			};
			const auto parts = split(triple);
			NormalizedTriple out;
			out.arch = parts.empty() ? "" : parts[0];
			if (out.arch == "amd64")
				out.arch = "x86_64";
			else if (out.arch == "arm64")
				out.arch = "aarch64";
			for (std::size_t i = 1; i < parts.size(); ++i)
			{
				const std::string& p = parts[i];
				if (out.os.empty())
				{
					if (p.find("linux") != std::string::npos)
						out.os = "linux";
					else if (p.find("windows") != std::string::npos
					         || p.find("win32") != std::string::npos
					         || p.find("mingw") != std::string::npos)
						out.os = "windows";
					else if (p.find("darwin") != std::string::npos
					         || p.find("macos") != std::string::npos)
						out.os = "darwin";
				}
				if (p == "gnux32" || p == "x32" || p.find("x32") != std::string::npos)
					out.abi = "gnux32";
				else if (p.find("musl") != std::string::npos)
					out.abi = "musl";
				else if (p.find("android") != std::string::npos)
					out.abi = "android";
				else if (p.find("msvc") != std::string::npos)
					out.abi = "msvc";
				else if (p.find("mingw") != std::string::npos)
					out.abi = "gnu";
				else if (p.find("gnueabihf") != std::string::npos)
					out.abi = "gnueabihf";
				else if (p.find("gnueabi") != std::string::npos)
					out.abi = "gnueabi";
				else if (p.find("gnu") != std::string::npos)
					out.abi = "gnu";
				else if (p.find("eabihf") != std::string::npos)
					out.abi = "eabihf";
				else if (p.find("eabi") != std::string::npos)
					out.abi = "eabi";
			}
			return out;
		}

		bool TargetsCompatible(std::string_view iface_triple, std::string_view active_triple)
		{
			if (iface_triple.empty())
				return true;
			const auto a = NormalizeTripleArchOsAbi(iface_triple);
			const auto b = NormalizeTripleArchOsAbi(active_triple);
			if (a.arch.empty() || a.arch != b.arch || a.os != b.os)
				return false;
			if (!a.abi.empty() && !b.abi.empty() && a.abi != b.abi)
				return false;
			return true;
		}

		std::string NormalizeLinkObjectPath(const std::string& raw_path)
		{
			namespace fs = std::filesystem;
			std::error_code ec;
			const fs::path  p(raw_path);
			if (fs::exists(p, ec))
			{
				const fs::path canon = fs::weakly_canonical(p, ec);
				if (!ec)
					return canon.string();
			}
			return p.lexically_normal().string();
		}

		void AppendUniqueLinkInputs(
			const std::vector<std::shared_ptr<LoadedModuleInterface>>& interfaces,
			std::vector<std::string>&                                  out_objects,
			std::unordered_set<std::string>&                           seen_objects,
			std::vector<std::string>&                                  out_libraries,
			std::unordered_set<std::string>&                           seen_libraries
		)
		{
			for (const auto& iface: interfaces)
			{
				if (!iface)
					continue;
				const std::string iface_dir = DirectoryOf(iface->source_path);
				for (const std::string& obj: iface->link_objects)
				{
					const std::string resolved =
						(!obj.empty() && obj.front() != '/' && !iface_dir.empty())
							? (iface_dir + "/" + obj)
							: obj;
					const std::string key = NormalizeLinkObjectPath(resolved);
					if (seen_objects.insert(key).second)
						out_objects.push_back(resolved);
				}
				for (const std::string& lib: iface->link_libraries)
					if (seen_libraries.insert(lib).second)
						out_libraries.push_back(lib);
			}
		}

		std::vector<std::shared_ptr<LoadedModuleInterface>> LoadImportedInterfaces(
			const Module&                   module,
			const std::vector<std::string>& search_paths,
			const std::string&              active_target_triple,
			std::vector<Diagnostic>&        diagnostics
		)
		{
			std::vector<std::shared_ptr<LoadedModuleInterface>> ordered_list;
			if (module.imports.empty())
				return ordered_list;
			const std::string effective_target =
				active_target_triple.empty() ? HostDefaultTriple() : active_target_triple;

			std::unordered_map<std::string, std::shared_ptr<LoadedModuleInterface>> loaded_by_name;
			std::unordered_map<std::string, int>                                    visit_state;
			std::unordered_set<std::string>                                         failed_modules;
			std::unordered_set<std::string>                                         reported_stale;

			auto load_one = [&](const std::string&              mod_name,
			                    const std::vector<std::string>& local_paths,
			                    SourceSpan                      span,
			                    bool                            is_direct)
				-> std::shared_ptr<LoadedModuleInterface>
			{
				if (const auto it = loaded_by_name.find(mod_name); it != loaded_by_name.end())
					return it->second;
				if (failed_modules.count(mod_name) != 0)
					return nullptr;
				const auto path = ResolveModuleInterfacePath(mod_name, local_paths);
				if (!path)
					return nullptr;
				std::string err;
				auto        iface = ReadModuleInterfaceFile(*path, err);
				if (!iface)
				{
					failed_modules.insert(mod_name);
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						span,
						"failed to load " + std::string(is_direct ? "" : "transitive ")
							+ "module interface `" + *path + "`",
						err,
					});
					return nullptr;
				}
				if (iface->module_name != mod_name)
				{
					failed_modules.insert(mod_name);
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						span,
						"module interface `" + *path + "` declares module `" + iface->module_name
							+ "`, expected `" + mod_name + "`",
						{},
					});
					return nullptr;
				}
				if (!TargetsCompatible(iface->target_triple, effective_target))
				{
					failed_modules.insert(mod_name);
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						span,
						"target mismatch for imported module interface `" + *path + "`",
						"interface was generated for `" + iface->target_triple
							+ "`, but current compilation target is `" + effective_target + "`",
					});
					return nullptr;
				}
				auto shared = std::make_shared<LoadedModuleInterface>(std::move(*iface));
				loaded_by_name.emplace(mod_name, shared);
				return shared;
			};

			std::vector<std::string> chain;
			auto visit = [&](auto&&                                         self,
			                 const std::shared_ptr<LoadedModuleInterface>&  iface,
			                 SourceSpan                                     root_span) -> void
			{
				if (!iface)
					return;
				int& st = visit_state[iface->module_name];
				if (st == 2)
					return;
				if (st == 1)
				{
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						root_span,
						"circular module interface dependency involving `" + iface->module_name
							+ "`",
						{},
					});
					return;
				}
				st = 1;
				chain.push_back(iface->module_name);

				std::vector<std::string> dep_paths = search_paths;
				if (const std::string iface_dir = DirectoryOf(iface->source_path);
				    !iface_dir.empty())
					dep_paths.push_back(iface_dir);

				for (const InterfaceDependency& dep: iface->dependencies)
				{
					auto dep_iface = load_one(dep.module_name, dep_paths, root_span, false);
					if (!dep_iface)
					{
						const std::string edge_key =
							"missing:" + iface->module_name + "->" + dep.module_name;
						if (reported_stale.insert(edge_key).second)
						{
							std::string chain_str;
							for (const std::string& m: chain)
							{
								if (!chain_str.empty())
									chain_str += " -> ";
								chain_str += m;
							}
							chain_str += " -> " + dep.module_name;
							diagnostics.push_back(Diagnostic{
								DiagnosticSeverity::Error,
								DiagnosticPhase::Driver,
								root_span,
								"cannot find transitive module interface `" + dep.module_name
									+ "` required by `" + iface->module_name + "`",
								"dependency chain: " + chain_str
									+ "; pass `-I <dir>` containing `" + dep.module_name + ".rhi`",
							});
						}
						continue;
					}
					if (dep_iface->interface_hash != dep.interface_hash)
					{
						const std::string edge_key =
							iface->module_name + "->" + dep.module_name;
						if (reported_stale.insert(edge_key).second)
						{
							std::string chain_str;
							for (const std::string& m: chain)
							{
								if (!chain_str.empty())
									chain_str += " -> ";
								chain_str += m;
							}
							chain_str += " -> " + dep.module_name;
							diagnostics.push_back(Diagnostic{
								DiagnosticSeverity::Error,
								DiagnosticPhase::Driver,
								root_span,
								"stale module interface: `" + iface->module_name
									+ "` was built against a different interface of `"
									+ dep.module_name + "`",
								"dependency chain: " + chain_str + "; rebuild `"
									+ iface->module_name + "` against `" + dep_iface->source_path
									+ "`",
							});
						}
					}
					self(self, dep_iface, root_span);
				}

				chain.pop_back();
				st = 2;
				ordered_list.push_back(iface);
			};

			for (const ImportDecl& imp: module.imports)
			{
				auto iface = load_one(imp.module_name, search_paths, imp.module_span, true);
				if (iface)
					visit(visit, iface, imp.module_span);
			}
			return ordered_list;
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
		auto loaded_interfaces = LoadImportedInterfaces(
			*parsed.module,
			search_paths,
			options.target_triple,
			result.diagnostics
		);
		if (HasErrors(result.diagnostics))
			return result;

		CheckOptions check_options;
		check_options.forbid_abort_alloc = options.forbid_abort_alloc;
		check_options.max_stack_bytes    = options.max_stack_bytes;
		check_options.cfg_flags          = options.cfg_flags;
		SemanticModel semantics =
			TypeChecker().Check(*parsed.module, loaded_interfaces, check_options);
		if (!HasErrors(semantics.diagnostics))
		{
			ProofOptions proof_options = options.proof_options;
			if (proof_options.target_triple.empty())
				proof_options.target_triple =
					options.target_triple.empty() ? HostDefaultTriple() : options.target_triple;
			Prover().Prove(*parsed.module, semantics, proof_options);
		}
		Append(result.diagnostics, semantics.diagnostics);
		if (HasErrors(result.diagnostics))
			return result;

		{
			std::unordered_set<std::string> seen_objs;
			std::unordered_set<std::string> seen_libs;
			AppendUniqueLinkInputs(
				loaded_interfaces,
				result.resolved_link_objects,
				seen_objs,
				result.resolved_link_libraries,
				seen_libs
			);
		}

		if (options.interface_path)
		{
			std::unordered_set<std::string> direct_names;
			for (const ImportDecl& imp: parsed.module->imports)
				direct_names.insert(imp.module_name);
			std::vector<InterfaceDependency> deps;
			for (const auto& iface: loaded_interfaces)
				if (direct_names.count(iface->module_name) != 0)
					deps.push_back(InterfaceDependency{iface->module_name, iface->interface_hash});
			FunctionOutFieldMaskMap out_field_masks;
			for (const auto& [fn_name, fn_sym]: semantics.functions)
			{
				if (fn_sym.is_imported)
					continue;
				std::vector<std::pair<bool, std::uint64_t>> masks;
				masks.reserve(fn_sym.parameters.size());
				for (const ParameterSymbol& ps: fn_sym.parameters)
					masks.emplace_back(ps.out_fields_known, ps.out_written_field_mask);
				out_field_masks.emplace(fn_name, std::move(masks));
			}
			InterfaceEmitResult emitted = SerializeModuleInterface(
				*parsed.module,
				deps,
				InterfaceMetadata{},
				semantics.function_stack_bytes,
				out_field_masks,
				options.cfg_flags
			);
			if (!emitted.error.empty())
			{
				DriverError(
					result.diagnostics,
					"cannot emit module interface `" + *options.interface_path + "`",
					emitted.error
				);
			}
			else
			{
				result.interface_hash = emitted.interface_hash;
				std::string write_err;
				if (!WriteModuleInterfaceFile(*options.interface_path, emitted.bytes, write_err))
					DriverError(result.diagnostics, write_err);
				else
				{
					result.interface_emitted = true;
					// Emit `.rhidoc` companion without perturbing `.rhi` bytes. Validate size
					// limits, surface write errors, and remove any stale companion on failure.
					const std::vector<std::uint8_t> doc_bytes =
						SerializeModuleDocCompanion(*parsed.module, source, emitted.interface_hash);
					std::string doc_err;
					const std::string doc_path =
						CompanionDocPathForInterface(*options.interface_path);
					if (doc_bytes.size() > 32u * 1024u * 1024u)
					{
						std::remove(doc_path.c_str());
						DriverError(
							result.diagnostics,
							"documentation companion `" + doc_path
								+ "` exceeds the 32 MiB reader limit"
						);
					}
					else if (!DeserializeModuleDocCompanion(
								 doc_bytes.data(), doc_bytes.size(), doc_err
							 ))
					{
						std::remove(doc_path.c_str());
						DriverError(
							result.diagnostics,
							"cannot validate documentation companion `" + doc_path + "`",
							doc_err
						);
					}
					else if (!WriteModuleInterfaceFile(doc_path, doc_bytes, doc_err))
					{
						std::remove(doc_path.c_str());
						DriverError(result.diagnostics, doc_err);
					}
				}
			}
		}
		if (!HasErrors(result.diagnostics) && options.doc_ir_path)
		{
			const std::string ir = EmitModuleDocIR(*parsed.module, source);
			if (WriteText(*options.doc_ir_path, ir, result.diagnostics))
				result.doc_ir_emitted = true;
		}
		if (!HasErrors(result.diagnostics) && options.certificate_path)
		{
			std::string write_err;
			if (!WriteProofCertificateFile(
					*options.certificate_path,
					semantics.proof_certificate,
					write_err
				))
				DriverError(result.diagnostics, write_err);
			else
				result.certificate_emitted = true;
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
		codegen_options.cpu           = options.cpu;
		codegen_options.features      = options.features;
		codegen_options.optimize      = options.optimize;
		codegen_options.opt_level     = options.opt_level;
		codegen_options.debug_info             = options.debug_info;
		codegen_options.checked_exports        = options.checked_exports;
		codegen_options.verify_translation     = options.verify_translation;
		codegen_options.translation_validation = options.translation_validation;
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, codegen_options, object_path);
		result.llvm_ir                = std::move(generated.llvm_ir);
		result.object_emitted         = generated.object_emitted;
		result.translation_validation = std::move(generated.translation_validation);
		Append(result.diagnostics, std::move(generated.diagnostics));
		if (!HasErrors(result.diagnostics) && options.header_path)
		{
			result.foreign_header =
				GenerateForeignHeader(*parsed.module, semantics, options.checked_exports);
			result.header_emitted =
				WriteText(*options.header_path, result.foreign_header, result.diagnostics);
		}
		if (!HasErrors(result.diagnostics) && options.ir_path)
			WriteText(*options.ir_path, result.llvm_ir, result.diagnostics);

		if (!HasErrors(result.diagnostics) && options.link && object_path && result.object_emitted)
		{
			std::vector<std::string>        link_objects;
			std::unordered_set<std::string> seen_objs;
			auto add_obj = [&](const std::string& p)
			{
				if (seen_objs.insert(NormalizeLinkObjectPath(p)).second)
					link_objects.push_back(p);
			};
			add_obj(*object_path);
			for (const std::string& extra: options.extra_link_inputs)
				add_obj(extra);
			for (const std::string& dep_obj: result.resolved_link_objects)
				add_obj(dep_obj);
			if (options.output_kind == LinkedOutputKind::StaticLibrary)
				result.linked_output_emitted =
					Archive(link_objects, options.output_path, result.diagnostics);
			else
				result.linked_output_emitted = Link(
					link_objects,
					result.resolved_link_libraries,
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
				result.diagnostic_file   = path;
				result.diagnostic_source = std::move(*source);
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

		// Topological sort by intra-build module imports (Kahn's algorithm), including
		// transitive dependencies through prebuilt `.rhi` interfaces so a source unit
		// providing an updated module `a` always builds before any unit importing a
		// prebuilt `b.rhi` that depends on `a` regardless of CLI file order.
		const std::size_t                     n = units.size();
		std::vector<std::vector<std::size_t>> dependents(n);
		std::vector<std::size_t>              in_degree(n, 0);
		for (std::size_t idx = 0; idx < n; ++idx)
		{
			std::unordered_set<std::size_t> seen_deps;
			std::vector<std::string>        search_paths = options.module_paths;
			if (const std::string input_dir = DirectoryOf(units[idx].path); !input_dir.empty())
				search_paths.push_back(input_dir);
			std::vector<std::string>        dep_queue = units[idx].imports;
			std::unordered_set<std::string> visited_mods(dep_queue.begin(), dep_queue.end());
			for (std::size_t qi = 0; qi < dep_queue.size(); ++qi)
			{
				const std::string dep_name = dep_queue[qi];
				const auto        found    = module_to_unit.find(dep_name);
				if (found != module_to_unit.end())
				{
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
					continue;
				}
				if (const auto rhi_path = ResolveModuleInterfacePath(dep_name, search_paths))
				{
					std::string err;
					if (auto loaded = ReadModuleInterfaceFile(*rhi_path, err))
					{
						for (const InterfaceDependency& tdep: loaded->dependencies)
							if (visited_mods.insert(tdep.module_name).second)
								dep_queue.push_back(tdep.module_name);
					}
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

		const std::string dir_tmpl = TempDirectory() + "/rhenium-mods-XXXXXX";
		std::vector<char> dir_pattern(dir_tmpl.begin(), dir_tmpl.end());
		dir_pattern.push_back('\0');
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

		std::vector<std::string>        collected_link_objects;
		std::unordered_set<std::string> seen_link_objects;
		std::vector<std::string>        collected_link_libraries;
		std::unordered_set<std::string> seen_link_libraries;
		std::string                     target_triple = options.target_triple;
		for (std::size_t step = 0; step < order.size(); ++step)
		{
			const Unit&    unit = units[order[step]];
			CompileOptions unit_opts;
			unit_opts.input_name             = unit.path;
			unit_opts.target_triple          = options.target_triple;
			unit_opts.cpu                    = options.cpu;
			unit_opts.features               = options.features;
			unit_opts.cfg_flags              = options.cfg_flags;
			unit_opts.proof_options          = options.proof_options;
			unit_opts.max_stack_bytes        = options.max_stack_bytes;
			unit_opts.forbid_abort_alloc     = options.forbid_abort_alloc;
			unit_opts.optimize               = options.optimize;
			unit_opts.opt_level              = options.opt_level;
			unit_opts.debug_info             = options.debug_info;
			unit_opts.checked_exports        = options.checked_exports;
			unit_opts.verify_translation     = options.verify_translation;
			unit_opts.translation_validation = options.translation_validation;
			unit_opts.check_only             = options.check_only;
			unit_opts.link                   = false;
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
				temp_files.push_back(CompanionDocPathForInterface(rhi_path));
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
				result.diagnostic_file   = unit.path;
				result.diagnostic_source = unit.source;
				Append(result.diagnostics, std::move(unit_res.diagnostics));
				cleanup();
				return result;
			}
			for (const std::string& obj: unit_res.resolved_link_objects)
				if (seen_link_objects.insert(NormalizeLinkObjectPath(obj)).second)
					collected_link_objects.push_back(obj);
			for (const std::string& lib: unit_res.resolved_link_libraries)
				if (seen_link_libraries.insert(lib).second)
					collected_link_libraries.push_back(lib);
		}

		if (!options.check_only && options.link && !object_paths.empty())
		{
			std::vector<std::string>        all_inputs;
			std::unordered_set<std::string> seen_all;
			auto add_input = [&](const std::string& p)
			{
				if (seen_all.insert(NormalizeLinkObjectPath(p)).second)
					all_inputs.push_back(p);
			};
			for (const std::string& p: object_paths)
				add_input(p);
			for (const std::string& p: options.extra_link_inputs)
				add_input(p);
			for (const std::string& p: collected_link_objects)
				add_input(p);
			if (options.output_kind == LinkedOutputKind::StaticLibrary)
				result.linked_output_emitted =
					Archive(all_inputs, options.output_path, result.diagnostics);
			else
				result.linked_output_emitted = Link(
					all_inputs,
					collected_link_libraries,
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
		const std::vector<std::string>& link_libraries,
		const std::string&              output_path,
		const std::string&              target_triple,
		bool                            shared,
		std::vector<Diagnostic>&        diagnostics
	) const
	{
		const char*              explicit_cc = std::getenv("RHENIUM_CC");
		const bool               has_explicit_cc = explicit_cc != nullptr && explicit_cc[0] != '\0';
		const std::string        driver = LinkerDriver();
		std::vector<std::string> arguments_storage;
		if (!target_triple.empty())
		{
			if (DriverAcceptsClangTargetFlag(driver))
			{
				arguments_storage.push_back("--target=" + target_triple);
			}
			else if (!has_explicit_cc && !TargetsCompatible(target_triple, HostDefaultTriple()))
			{
				DriverError(
					diagnostics,
					"linker driver `" + driver + "` does not support cross-target `--target="
						+ target_triple + "`",
					"install `clang` or set `RHENIUM_CC` to a target-specific cross-compiler"
				);
				return false;
			}
		}
		if (shared)
			arguments_storage.push_back("-shared");
		for (const std::string& obj: object_paths)
			arguments_storage.push_back(obj);
		bool has_libm = false;
		for (const std::string& lib: link_libraries)
		{
			if (lib == "m")
				has_libm = true;
			arguments_storage.push_back("-l" + lib);
		}
		if (!has_libm && target_triple.find("windows") == std::string::npos
		    && target_triple.find("msvc") == std::string::npos)
			arguments_storage.push_back("-lm");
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
