#include "LLVMCodeGenerator.h"

#include "ForeignABI.h"
#include "LLVMDynamic.h"
#include "Literals.h"
#include "StandardLibrary.h"

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/DebugInfo.h>
#include <llvm-c/Error.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <limits>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		struct ContextDisposer
		{
			void operator()(LLVMOpaqueContext* context) const
			{
				LLVM().LLVMContextDispose(context);
			}
		};

		struct ModuleDisposer
		{
			void operator()(LLVMOpaqueModule* module) const { LLVM().LLVMDisposeModule(module); }
		};

		struct BuilderDisposer
		{
			void operator()(LLVMOpaqueBuilder* builder) const
			{
				LLVM().LLVMDisposeBuilder(builder);
			}
		};

		struct TargetMachineDisposer
		{
			void operator()(LLVMOpaqueTargetMachine* machine) const
			{
				LLVM().LLVMDisposeTargetMachine(machine);
			}
		};

		struct TargetDataDisposer
		{
			void operator()(LLVMOpaqueTargetData* data) const
			{
				LLVM().LLVMDisposeTargetData(data);
			}
		};

		struct PassBuilderOptionsDisposer
		{
			void operator()(LLVMOpaquePassBuilderOptions* options) const
			{
				LLVM().LLVMDisposePassBuilderOptions(options);
			}
		};

		struct DIBuilderDisposer
		{
			void operator()(LLVMOpaqueDIBuilder* builder) const
			{
				LLVM().LLVMDisposeDIBuilder(builder);
			}
		};

		using ContextPtr            = std::unique_ptr<LLVMOpaqueContext, ContextDisposer>;
		using ModulePtr             = std::unique_ptr<LLVMOpaqueModule, ModuleDisposer>;
		using BuilderPtr            = std::unique_ptr<LLVMOpaqueBuilder, BuilderDisposer>;
		using DIBuilderPtr          = std::unique_ptr<LLVMOpaqueDIBuilder, DIBuilderDisposer>;
		using TargetMachinePtr      = std::unique_ptr<LLVMOpaqueTargetMachine, TargetMachineDisposer>;
		using TargetDataPtr         = std::unique_ptr<LLVMOpaqueTargetData, TargetDataDisposer>;
		using PassBuilderOptionsPtr =
			std::unique_ptr<LLVMOpaquePassBuilderOptions, PassBuilderOptionsDisposer>;

		std::uint64_t MaskBits(std::uint64_t value, std::uint32_t width)
		{
			return width >= 64 ? value : (value & ((std::uint64_t{1} << width) - 1));
		}

		std::int64_t SignExtendBits(std::uint64_t value, std::uint32_t width)
		{
			const std::uint64_t masked = MaskBits(value, width);
			if (width >= 64)
				return static_cast<std::int64_t>(masked);
			const std::uint64_t sign_bit = std::uint64_t{1} << (width - 1);
			if ((masked & sign_bit) == 0)
				return static_cast<std::int64_t>(masked);
			const std::uint64_t extended = masked | (~std::uint64_t{0} << width);
			return static_cast<std::int64_t>(extended);
		}

		bool IsTerminated(LLVMBuilderRef builder)
		{
			LLVMBasicBlockRef block = LLVM().LLVMGetInsertBlock(builder);
			return block != nullptr && LLVM().LLVMGetBasicBlockTerminator(block) != nullptr;
		}

		class Backend
		{
		public:
			Backend(const Module& ast, const SemanticModel& semantics, LLVMCodegenOptions options)
				: m_ast(ast)
				, m_semantics(semantics)
				, m_options(std::move(options))
				, m_context(LLVM().LLVMContextCreate())
				, m_module(
					  LLVM().LLVMModuleCreateWithNameInContext(
						  m_options.module_name.c_str(),
						  m_context.get()
					  )
				  )
				, m_builder(LLVM().LLVMCreateBuilderInContext(m_context.get()))
			{}

			LLVMCodegenResult Run(const std::optional<std::string>& object_path)
			{
				LLVMCodegenResult result;
				if (!m_semantics.type_checked || !m_semantics.proof_checked
				    || !m_semantics.proof_complete)
				{
					AddError(
						SourceSpan{},
						"refusing LLVM emission because safety proof is incomplete",
						"type checking and the prover must complete without an unresolved "
						"obligation"
					);
					result.diagnostics = std::move(m_diagnostics);
					return result;
				}
				if (!ConfigureTarget(result))
					return result;
				if (!ValidateForeignTarget())
				{
					result.target_triple = m_triple;
					result.diagnostics   = std::move(m_diagnostics);
					return result;
				}
				DeclareStructs();
				DeclareGlobals();
				DeclareFunctions();
				if (!HasErrors(m_diagnostics) && m_options.debug_info)
					InitializeDebugInfo();
				if (!HasErrors(m_diagnostics))
				{
					EmitFunctions();
				}
				if (m_di_builder)
					LLVM().LLVMDIBuilderFinalize(m_di_builder.get());
				if (!HasErrors(m_diagnostics))
				{
					VerifyModule("LLVM module verification failed");
				}
				std::string pre_opt_ir;
				if (!HasErrors(m_diagnostics) && m_options.optimize)
				{
					if (m_options.verify_translation)
					{
						char* pre_ir = LLVM().LLVMPrintModuleToString(m_module.get());
						if (pre_ir)
						{
							pre_opt_ir = pre_ir;
							LLVM().LLVMDisposeMessage(pre_ir);
						}
					}
					PassBuilderOptionsPtr pass_options(LLVM().LLVMCreatePassBuilderOptions());
					if (LLVMErrorRef pass_error = LLVM().LLVMRunPasses(
							m_module.get(),
							"default<O2>",
							m_target_machine.get(),
							pass_options.get()
						))
					{
						char* message = LLVM().LLVMGetErrorMessage(pass_error);
						AddError(
							SourceSpan{},
							"LLVM optimization pipeline failed",
							message == nullptr ? std::string{} : std::string(message)
						);
						if (message)
							LLVM().LLVMDisposeErrorMessage(message);
					}
					else
					{
						VerifyModule("LLVM optimized module verification failed");
					}
				}
				if (!HasErrors(m_diagnostics))
				{
					char* ir = LLVM().LLVMPrintModuleToString(m_module.get());
					if (ir)
					{
						result.llvm_ir = ir;
						LLVM().LLVMDisposeMessage(ir);
					}
					if (m_options.optimize && m_options.verify_translation && !pre_opt_ir.empty())
					{
						TranslationValidationResult tv = ValidateLLVMTranslation(
							pre_opt_ir,
							result.llvm_ir,
							m_options.translation_validation
						);
						for (const Diagnostic& d: tv.diagnostics)
							m_diagnostics.push_back(d);
						result.translation_validation = std::move(tv);
					}
					if (!HasErrors(m_diagnostics) && object_path)
					{
						char*             error = nullptr;
						std::vector<char> writable_path(object_path->begin(), object_path->end());
						writable_path.push_back('\0');
						if (LLVM().LLVMTargetMachineEmitToFile(
								m_target_machine.get(),
								m_module.get(),
								writable_path.data(),
								LLVMObjectFile,
								&error
							)
						    != 0)
						{
							AddError(
								SourceSpan{},
								"LLVM failed to emit an object file",
								error == nullptr ? std::string{} : std::string(error)
							);
						}
						else
						{
							result.object_emitted = true;
						}
						if (error)
							LLVM().LLVMDisposeMessage(error);
					}
				}
				result.target_triple = m_triple;
				result.diagnostics   = std::move(m_diagnostics);
				return result;
			}

		private:
			void VerifyModule(const std::string& message)
			{
				char* verification_message = nullptr;
				if (LLVM().LLVMVerifyModule(
						m_module.get(),
						LLVMReturnStatusAction,
						&verification_message
					)
				    != 0)
				{
					AddError(
						SourceSpan{},
						message,
						verification_message == nullptr ? std::string{}
														: std::string(verification_message)
					);
				}
				if (verification_message)
					LLVM().LLVMDisposeMessage(verification_message);
			}

			bool ValidateForeignTarget()
			{
				for (const auto& declaration: m_ast.declarations)
					if (declaration->function
					    && declaration->function->export_linkage == ExportLinkage::Cxx
					    && m_triple.find("linux") == std::string::npos)
					{
						AddError(
							declaration->function->span,
							"C++ exports currently require a 64-bit Linux LP64 target",
							"the GCC/Clang Itanium mangler does not yet model `usize` and "
							"`isize` on `"
								+ m_triple + "`"
						);
						return false;
					}
				return true;
			}

			struct Value
			{
				Type         type;
				LLVMValueRef value   = nullptr;
				LLVMValueRef address = nullptr;
				LLVMValueRef length  = nullptr;
			};

			struct Local
			{
				Type         type;
				LLVMValueRef address  = nullptr;
				LLVMValueRef pointer  = nullptr;
				LLVMValueRef length   = nullptr;
				bool         is_const = false;
			};

			struct Cleanup
			{
				enum class Kind : std::uint8_t
				{
					Free,
					Defer,
				};

				Kind         kind               = Kind::Free;
				LLVMValueRef pointer            = nullptr;
				const Stmt*  defer_body         = nullptr;
				std::size_t  declaration_offset = 0;
			};

			struct Scope
			{
				SourceSpan                             span;
				std::unordered_map<std::string, Local> locals;
				std::vector<Cleanup>                   cleanups;
				LLVMMetadataRef                        di_scope = nullptr;
			};

			struct BranchTarget
			{
				LLVMBasicBlockRef block       = nullptr;
				std::size_t       scope_depth = 0;
			};

			bool ConfigureTarget(LLVMCodegenResult& result)
			{
				LLVM().InitializeTargets();
				if (m_options.target_triple.empty())
				{
					char* default_triple = LLVM().LLVMGetDefaultTargetTriple();
					m_triple =
						default_triple == nullptr ? std::string{} : std::string(default_triple);
					if (default_triple)
						LLVM().LLVMDisposeMessage(default_triple);
				}
				else
				{
					m_triple = m_options.target_triple;
				}
				LLVMTargetRef target = nullptr;
				char*         error  = nullptr;
				if (LLVM().LLVMGetTargetFromTriple(m_triple.c_str(), &target, &error) != 0)
				{
					AddError(
						SourceSpan{},
						"LLVM does not support target triple `" + m_triple + "`",
						error == nullptr ? std::string{} : std::string(error)
					);
					if (error)
						LLVM().LLVMDisposeMessage(error);
					result.diagnostics = m_diagnostics;
					return false;
				}
				std::string resolved_cpu      = m_options.cpu;
				std::string resolved_features = m_options.features;
				if (resolved_cpu == "native")
				{
					char* host_triple = LLVM().LLVMGetDefaultTargetTriple();
					const bool matches_host =
						m_options.target_triple.empty()
						|| (host_triple != nullptr && m_triple == host_triple);
					if (host_triple)
						LLVM().LLVMDisposeMessage(host_triple);
					if (matches_host)
					{
						if (char* host_cpu = LLVM().LLVMGetHostCPUName())
						{
							resolved_cpu = host_cpu;
							LLVM().LLVMDisposeMessage(host_cpu);
						}
						else
							resolved_cpu = "generic";
						if (resolved_features.empty())
						{
							if (char* host_feats = LLVM().LLVMGetHostCPUFeatures())
							{
								resolved_features = host_feats;
								LLVM().LLVMDisposeMessage(host_feats);
							}
						}
					}
					else
						resolved_cpu = "generic";
				}
				m_target_machine.reset(
					LLVM().LLVMCreateTargetMachine(
						target,
						m_triple.c_str(),
						resolved_cpu.c_str(),
						resolved_features.c_str(),
						m_options.optimize ? LLVMCodeGenLevelAggressive : LLVMCodeGenLevelNone,
						LLVMRelocPIC,
						LLVMCodeModelDefault
					)
				);
				if (!m_target_machine)
				{
					AddError(
						SourceSpan{},
						"LLVM failed to create target machine for `" + m_triple + "`"
					);
					result.diagnostics = m_diagnostics;
					return false;
				}
				LLVM().LLVMSetTarget(m_module.get(), m_triple.c_str());
				m_target_data.reset(LLVM().LLVMCreateTargetDataLayout(m_target_machine.get()));
				if (LLVM().LLVMPointerSize(m_target_data.get()) != 8)
				{
					AddError(
						SourceSpan{},
						"target `" + m_triple + "` does not use 64-bit pointers",
						"the current usize/isize model supports only 64-bit target data layouts"
					);
					result.diagnostics = m_diagnostics;
					return false;
				}
				char* layout = LLVM().LLVMCopyStringRepOfTargetData(m_target_data.get());
				if (layout)
				{
					LLVM().LLVMSetDataLayout(m_module.get(), layout);
					LLVM().LLVMDisposeMessage(layout);
				}
				return true;
			}

			LLVMTypeRef LowerType(const Type& type) const
			{
				switch (type.kind)
				{
					case Type::Kind::Void: return LLVM().LLVMVoidTypeInContext(m_context.get());
					case Type::Kind::Bool: return LLVM().LLVMInt1TypeInContext(m_context.get());
					case Type::Kind::Integer:
					case Type::Kind::Enum:
						return LLVM().LLVMIntTypeInContext(m_context.get(), type.bit_width);
					case Type::Kind::Float:
						switch (type.bit_width)
						{
							case 16: return LLVM().LLVMHalfTypeInContext(m_context.get());
							case 32: return LLVM().LLVMFloatTypeInContext(m_context.get());
							case 64: return LLVM().LLVMDoubleTypeInContext(m_context.get());
							case 128: return LLVM().LLVMFP128TypeInContext(m_context.get());
							default: return LLVM().LLVMDoubleTypeInContext(m_context.get());
						}
					case Type::Kind::Array:
						return LLVM().LLVMArrayType2(LowerType(*type.element), type.array_length);
					case Type::Kind::Struct:
						{
							const auto found = m_struct_types.find(type.name);
							if (found != m_struct_types.end())
								return found->second;
							return LLVM().LLVMInt8TypeInContext(m_context.get());
						}
					case Type::Kind::Union:
						{
							const auto found = m_union_types.find(type.name);
							if (found != m_union_types.end())
								return found->second;
							return LLVM().LLVMInt8TypeInContext(m_context.get());
						}
					case Type::Kind::Slice: return SliceStructType();
					case Type::Kind::DynamicArray:
					case Type::Kind::Pointer:
					case Type::Kind::Null:
						return LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
					case Type::Kind::UntypedInteger:
						return LLVM().LLVMInt64TypeInContext(m_context.get());
					case Type::Kind::UntypedFloat:
						return LLVM().LLVMDoubleTypeInContext(m_context.get());
					case Type::Kind::Error: return LLVM().LLVMInt8TypeInContext(m_context.get());
				}
				return LLVM().LLVMInt8TypeInContext(m_context.get());
			}

			LLVMTypeRef SliceStructType() const
			{
				LLVMTypeRef fields[2] = {
					LLVM().LLVMPointerTypeInContext(m_context.get(), 0),
					LLVM().LLVMInt64TypeInContext(m_context.get()),
				};
				return LLVM().LLVMStructTypeInContext(m_context.get(), fields, 2, 0);
			}

			LLVMValueRef PackSlice(LLVMValueRef pointer, LLVMValueRef length)
			{
				LLVMValueRef slice = LLVM().LLVMGetUndef(SliceStructType());
				slice = LLVM().LLVMBuildInsertValue(m_builder.get(), slice, pointer, 0, "slice.ptr");
				slice = LLVM().LLVMBuildInsertValue(m_builder.get(), slice, length, 1, "slice.len");
				return slice;
			}

			void AddAttribute(LLVMValueRef function, unsigned index, const char* name)
			{
				const unsigned kind = LLVM().LLVMGetEnumAttributeKindForName(
					name,
					std::char_traits<char>::length(name)
				);
				if (kind != 0)
					LLVM().LLVMAddAttributeAtIndex(
						function,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), kind, 0)
					);
			}

			void AddCallAttribute(LLVMValueRef call, unsigned index, const char* name)
			{
				const unsigned kind = LLVM().LLVMGetEnumAttributeKindForName(
					name,
					std::char_traits<char>::length(name)
				);
				if (kind != 0)
					LLVM().LLVMAddCallSiteAttribute(
						call,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), kind, 0)
					);
			}

			const char* ExtensionAttribute(const Type& type) const
			{
				if (type == Type::Bool()
				    || ((type.kind == Type::Kind::Integer || type.kind == Type::Kind::Enum)
				        && type.bit_width < 32))
					return type.is_signed ? "signext" : "zeroext";
				return nullptr;
			}

			void DeclareStructs()
			{
				for (const auto& [name, symbol]: m_semantics.structs)
				{
					(void)symbol;
					m_struct_types.emplace(
						name,
						LLVM().LLVMStructCreateNamed(m_context.get(), name.c_str())
					);
				}
				for (const auto& [name, symbol]: m_semantics.unions)
				{
					(void)symbol;
					m_union_types.emplace(
						name,
						LLVM().LLVMStructCreateNamed(m_context.get(), name.c_str())
					);
				}
				for (const auto& [name, symbol]: m_semantics.structs)
				{
					if (symbol.is_opaque)
						continue;
					std::vector<LLVMTypeRef> field_types;
					field_types.reserve(symbol.fields.size());
					for (const StructFieldSymbol& field: symbol.fields)
						field_types.push_back(LowerType(field.type));
					LLVM().LLVMStructSetBody(
						m_struct_types.at(name),
						field_types.data(),
						static_cast<unsigned>(field_types.size()),
						0
					);
				}
				for (const auto& [name, symbol]: m_semantics.unions)
				{
					std::vector<LLVMTypeRef> body;
					body.push_back(LLVM().LLVMIntTypeInContext(m_context.get(), symbol.tag_bit_width));
					if (symbol.payload_size != 0)
					{
						const std::uint64_t unit_bytes =
							std::clamp<std::uint64_t>(symbol.payload_align, 1, 16);
						const std::uint64_t unit_count =
							(symbol.payload_size + unit_bytes - 1) / unit_bytes;
						LLVMTypeRef unit_type = LLVM().LLVMIntTypeInContext(
							m_context.get(),
							static_cast<unsigned>(unit_bytes * 8u)
						);
						body.push_back(LLVM().LLVMArrayType2(unit_type, unit_count));
					}
					LLVM().LLVMStructSetBody(
						m_union_types.at(name),
						body.data(),
						static_cast<unsigned>(body.size()),
						0
					);
				}
			}

			const Expr* ResolveConstantStructFieldExpr(const Expr& expression) const
			{
				if (expression.kind != Expr::Kind::Member || !expression.first)
					return nullptr;
				const ExpressionInfo* base_info = m_semantics.Get(expression.first.get());
				if (!base_info || base_info->type.kind != Type::Kind::Struct)
					return nullptr;
				const auto struct_it = m_semantics.structs.find(base_info->type.name);
				if (struct_it == m_semantics.structs.end())
					return nullptr;
				const auto field_it = struct_it->second.field_indices.find(expression.text);
				if (field_it == struct_it->second.field_indices.end())
					return nullptr;
				const std::uint32_t target_index = field_it->second;

				const Expr* base_expr = expression.first.get();
				for (int depth = 0; depth < 32 && base_expr; ++depth)
				{
					if (base_expr->kind == Expr::Kind::Name)
					{
						const auto g = m_semantics.globals.find(base_expr->text);
						if (g != m_semantics.globals.end() && g->second.declaration
						    && g->second.declaration->value)
						{
							base_expr = g->second.declaration->value.get();
							continue;
						}
						return nullptr;
					}
					if (base_expr->kind == Expr::Kind::Member)
					{
						const auto resolved_g = m_semantics.resolved_globals.find(base_expr);
						if (resolved_g != m_semantics.resolved_globals.end())
						{
							const auto g = m_semantics.globals.find(resolved_g->second);
							if (g != m_semantics.globals.end() && g->second.declaration
							    && g->second.declaration->value)
							{
								base_expr = g->second.declaration->value.get();
								continue;
							}
							return nullptr;
						}
						base_expr = ResolveConstantStructFieldExpr(*base_expr);
						continue;
					}
					break;
				}
				if (!base_expr || base_expr->kind != Expr::Kind::CompoundLiteral)
					return nullptr;
				for (std::size_t index = 0; index < base_expr->initializers.size(); ++index)
				{
					const Expr::InitializerItem& item = base_expr->initializers[index];
					if (item.field_name.empty())
					{
						if (index == target_index)
							return item.value.get();
					}
					else if (item.field_name == expression.text)
						return item.value.get();
				}
				return nullptr;
			}

			LLVMValueRef BuildUnionConstant(
				const UnionSymbol& tagged,
				std::uint32_t      tag,
				LLVMValueRef       payload_const
			)
			{
				LLVMTypeRef  i8_type  = LLVM().LLVMInt8TypeInContext(m_context.get());
				LLVMTypeRef  tag_type = LLVM().LLVMIntTypeInContext(m_context.get(), tagged.tag_bit_width);
				LLVMValueRef tag_val  = LLVM().LLVMConstInt(tag_type, tag, false);
				if (tagged.payload_size == 0)
					return LLVM().LLVMConstNamedStruct(m_union_types.at(tagged.name), &tag_val, 1);

				std::vector<LLVMValueRef> parts;
				parts.push_back(tag_val);
				const std::uint64_t tag_bytes = tagged.tag_bit_width / 8u;
				if (tagged.payload_offset > tag_bytes)
					parts.push_back(
						LLVM().LLVMConstNull(
							LLVM().LLVMArrayType2(i8_type, tagged.payload_offset - tag_bytes)
						)
					);
				std::uint64_t written = tagged.payload_offset;
				if (payload_const)
				{
					parts.push_back(payload_const);
					written += LLVM().LLVMABISizeOfType(
						m_target_data.get(),
						LLVM().LLVMTypeOf(payload_const)
					);
				}
				if (tagged.size > written)
					parts.push_back(
						LLVM().LLVMConstNull(LLVM().LLVMArrayType2(i8_type, tagged.size - written))
					);
				return LLVM().LLVMConstStructInContext(
					m_context.get(),
					parts.data(),
					static_cast<unsigned>(parts.size()),
					1
				);
			}

			void DeclareGlobals()
			{
				for (const auto& iface: m_semantics.imported_modules)
				{
					if (!iface || !iface->module)
						continue;
					for (const auto& declaration: iface->module->declarations)
					{
						if (declaration->kind != Decl::Kind::Global || !declaration->global)
							continue;
						const GlobalDecl& global = *declaration->global;
						const std::string key    = iface->alias + "." + global.name;
						const auto        symbol = m_semantics.globals.find(key);
						if (symbol == m_semantics.globals.end())
							continue;
						LLVMTypeRef type = LowerType(symbol->second.type);
						LLVMValueRef initializer =
							global.value ? EmitConstant(*global.value, symbol->second.type)
							             : nullptr;
						LLVMTypeRef global_type =
							initializer ? LLVM().LLVMTypeOf(initializer) : type;
						LLVMValueRef value = LLVM().LLVMAddGlobal(
							m_module.get(),
							global_type,
							symbol->second.link_name.c_str()
						);
						if (symbol->second.type.kind == Type::Kind::Union)
						{
							if (const auto u = m_semantics.unions.find(symbol->second.type.name);
							    u != m_semantics.unions.end() && u->second.align > 1)
								LLVM().LLVMSetAlignment(value, static_cast<unsigned>(u->second.align));
						}
						LLVM().LLVMSetGlobalConstant(value, 1);
						LLVM().LLVMSetLinkage(value, LLVMExternalLinkage);
						m_globals.emplace(key, value);
						if (initializer)
							m_global_initializers.emplace(key, initializer);
						if (global.value)
							if (auto bits = EvaluateConstantBits(*global.value, symbol->second.type))
								m_global_int_values.emplace(key, *bits);
					}
				}
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Global || !declaration->global)
						continue;
					const GlobalDecl& global = *declaration->global;
					const auto        symbol = m_semantics.globals.find(global.name);
					if (symbol == m_semantics.globals.end())
						continue;
					LLVMTypeRef  type        = LowerType(symbol->second.type);
					LLVMValueRef initializer = EmitConstant(*global.value, symbol->second.type);
					if (!initializer)
					{
						AddError(global.span, "global initializer is not a compile-time constant");
						initializer = LLVM().LLVMConstNull(type);
					}
					LLVMTypeRef  global_type = LLVM().LLVMTypeOf(initializer);
					LLVMValueRef value       = LLVM().LLVMAddGlobal(
                        m_module.get(),
                        global_type,
                        symbol->second.link_name.c_str()
                    );
					if (symbol->second.type.kind == Type::Kind::Union)
					{
						if (const auto u = m_semantics.unions.find(symbol->second.type.name);
						    u != m_semantics.unions.end() && u->second.align > 1)
							LLVM().LLVMSetAlignment(value, static_cast<unsigned>(u->second.align));
					}
					LLVM().LLVMSetInitializer(value, initializer);
					LLVM().LLVMSetGlobalConstant(value, 1);
					if (!global.is_pub)
						LLVM().LLVMSetLinkage(value, LLVMInternalLinkage);
					m_globals.emplace(global.name, value);
					m_global_initializers.emplace(global.name, initializer);
					if (auto bits = EvaluateConstantBits(*global.value, symbol->second.type))
						m_global_int_values.emplace(global.name, *bits);
				}
			}

			std::optional<std::uint64_t> EvaluateConstantBits(
				const Expr& expression,
				const Type& expected
			) const
			{
				if (expected != Type::Bool() && expected.kind != Type::Kind::Enum
				    && (!expected.IsConcreteInteger() || expected.bit_width > 64))
					return std::nullopt;
				const std::uint32_t width =
					expected == Type::Bool() ? 1u : expected.bit_width;
				switch (expression.kind)
				{
					case Expr::Kind::Integer:
						return MaskBits(expression.integer_value, width);
					case Expr::Kind::Bool:
						return expression.bool_value ? std::uint64_t{1} : std::uint64_t{0};
					case Expr::Kind::ByteCharacter:
						{
							const std::vector<std::uint8_t> bytes =
								DecodeByteLiteral(expression.text).bytes;
							return bytes.empty() ? std::uint64_t{0}
							                     : static_cast<std::uint64_t>(bytes.front());
						}
					case Expr::Kind::Sizeof:
					case Expr::Kind::Alignof:
						{
							const ExpressionInfo* info = m_semantics.Get(&expression);
							return info && info->interval.known
							         ? std::optional<std::uint64_t>(
										   MaskBits(info->interval.lower, width)
									   )
							         : std::nullopt;
						}
					case Expr::Kind::EnumShorthand:
						{
							const ExpressionInfo* info = m_semantics.Get(&expression);
							return info && info->interval.known
							         ? std::optional<std::uint64_t>(
										   MaskBits(info->interval.lower, width)
									   )
							         : std::nullopt;
						}
					case Expr::Kind::Name:
						{
							const auto rg  = m_semantics.resolved_globals.find(&expression);
							const auto key = rg != m_semantics.resolved_globals.end()
							                   ? rg->second
							                   : expression.text;
							const auto found = m_global_int_values.find(key);
							return found == m_global_int_values.end()
							         ? std::nullopt
							         : std::optional<std::uint64_t>(
										   MaskBits(found->second, width)
									   );
						}
					case Expr::Kind::Member:
						{
							if (const auto rg = m_semantics.resolved_globals.find(&expression);
							    rg != m_semantics.resolved_globals.end())
							{
								const auto found = m_global_int_values.find(rg->second);
								if (found != m_global_int_values.end())
									return MaskBits(found->second, width);
							}
							const ExpressionInfo* info = m_semantics.Get(&expression);
							if (info && info->signed_constant.known)
								return MaskBits(
									static_cast<std::uint64_t>(info->signed_constant.value),
									width
								);
							if (info && info->interval.known
							    && info->interval.lower == info->interval.upper)
								return MaskBits(info->interval.lower, width);
							if (expression.text == "len" && expression.first)
							{
								const ExpressionInfo* base = m_semantics.Get(expression.first.get());
								if (base && base->type.kind == Type::Kind::Array)
									return MaskBits(base->type.array_length, width);
							}
							if (const Expr* field_expr = ResolveConstantStructFieldExpr(expression))
								return EvaluateConstantBits(*field_expr, expected);
							return std::nullopt;
						}
					case Expr::Kind::Unary:
						{
							if (!expression.first)
								return std::nullopt;
							const ExpressionInfo* operand_info =
								m_semantics.Get(expression.first.get());
							const Type operand_type = operand_info ? operand_info->type : expected;
							auto operand = EvaluateConstantBits(*expression.first, operand_type);
							if (!operand)
								return std::nullopt;
							if (expression.text == "+")
								return MaskBits(*operand, width);
							if (expression.text == "-")
								return MaskBits(std::uint64_t{0} - *operand, width);
							if (expression.text == "!")
								return *operand == 0 ? std::uint64_t{1} : std::uint64_t{0};
							if (expression.text == "~")
								return MaskBits(~(*operand), width);
							return std::nullopt;
						}
					case Expr::Kind::Binary:
						{
							if (!expression.first || !expression.second)
								return std::nullopt;
							const ExpressionInfo* left_info =
								m_semantics.Get(expression.first.get());
							const ExpressionInfo* right_info =
								m_semantics.Get(expression.second.get());
							if (!left_info || !right_info)
								return std::nullopt;
							auto lhs = EvaluateConstantBits(*expression.first, left_info->type);
							auto rhs = EvaluateConstantBits(*expression.second, right_info->type);
							if (!lhs || !rhs)
								return std::nullopt;
							if (expression.text == "&&")
								return (*lhs != 0 && *rhs != 0) ? 1 : 0;
							if (expression.text == "||")
								return (*lhs != 0 || *rhs != 0) ? 1 : 0;
							const std::uint32_t op_width =
								left_info->type == Type::Bool() ? 1u : left_info->type.bit_width;
							const bool op_signed = left_info->type.is_signed;
							if (expression.text == "==")
								return MaskBits(*lhs, op_width) == MaskBits(*rhs, op_width) ? 1 : 0;
							if (expression.text == "!=")
								return MaskBits(*lhs, op_width) != MaskBits(*rhs, op_width) ? 1 : 0;
							if (expression.text == "<" || expression.text == "<="
							    || expression.text == ">" || expression.text == ">=")
							{
								if (op_signed)
								{
									const std::int64_t a = SignExtendBits(*lhs, op_width);
									const std::int64_t b = SignExtendBits(*rhs, op_width);
									if (expression.text == "<")
										return a < b ? 1 : 0;
									if (expression.text == "<=")
										return a <= b ? 1 : 0;
									if (expression.text == ">")
										return a > b ? 1 : 0;
									return a >= b ? 1 : 0;
								}
								const std::uint64_t a = MaskBits(*lhs, op_width);
								const std::uint64_t b = MaskBits(*rhs, op_width);
								if (expression.text == "<")
									return a < b ? 1 : 0;
								if (expression.text == "<=")
									return a <= b ? 1 : 0;
								if (expression.text == ">")
									return a > b ? 1 : 0;
								return a >= b ? 1 : 0;
							}
							if (expression.text == "+")
								return MaskBits(*lhs + *rhs, width);
							if (expression.text == "-")
								return MaskBits(*lhs - *rhs, width);
							if (expression.text == "*")
								return MaskBits(*lhs * *rhs, width);
							if (expression.text == "/")
							{
								if (op_signed)
								{
									const std::int64_t a = SignExtendBits(*lhs, op_width);
									const std::int64_t b = SignExtendBits(*rhs, op_width);
									if (b == 0)
										return std::nullopt;
									if (b == -1)
										return MaskBits(std::uint64_t{0} - *lhs, width);
									return MaskBits(static_cast<std::uint64_t>(a / b), width);
								}
								const std::uint64_t b = MaskBits(*rhs, op_width);
								return b == 0 ? std::nullopt
								              : std::optional<std::uint64_t>(
													MaskBits(MaskBits(*lhs, op_width) / b, width)
												);
							}
							if (expression.text == "%")
							{
								if (op_signed)
								{
									const std::int64_t a = SignExtendBits(*lhs, op_width);
									const std::int64_t b = SignExtendBits(*rhs, op_width);
									if (b == 0)
										return std::nullopt;
									if (b == -1)
										return std::uint64_t{0};
									return MaskBits(static_cast<std::uint64_t>(a % b), width);
								}
								const std::uint64_t b = MaskBits(*rhs, op_width);
								return b == 0 ? std::nullopt
								              : std::optional<std::uint64_t>(
													MaskBits(MaskBits(*lhs, op_width) % b, width)
												);
							}
							if (expression.text == "&")
								return MaskBits(*lhs & *rhs, width);
							if (expression.text == "|")
								return MaskBits(*lhs | *rhs, width);
							if (expression.text == "^")
								return MaskBits(*lhs ^ *rhs, width);
							if (expression.text == "<<")
							{
								if (*rhs >= width)
									return std::nullopt;
								return MaskBits(*lhs << *rhs, width);
							}
							if (expression.text == ">>")
							{
								if (*rhs >= width)
									return std::nullopt;
								if (op_signed)
									return MaskBits(
										static_cast<std::uint64_t>(
											SignExtendBits(*lhs, op_width) >> *rhs
										),
										width
									);
								return MaskBits(MaskBits(*lhs, op_width) >> *rhs, width);
							}
							return std::nullopt;
						}
					case Expr::Kind::Conditional:
						{
							if (!expression.first || !expression.second || !expression.third)
								return std::nullopt;
							auto cond = EvaluateConstantBits(*expression.first, Type::Bool());
							if (!cond)
								return std::nullopt;
							return EvaluateConstantBits(
								*cond != 0 ? *expression.second : *expression.third,
								expected
							);
						}
					case Expr::Kind::Call:
						{
							if (const ExpressionInfo* call_info = m_semantics.Get(&expression);
							    call_info && call_info->comptime_bool.has_value())
								return *call_info->comptime_bool ? std::uint64_t{1}
								                                 : std::uint64_t{0};
							if (expression.arguments.size() != 1)
								return std::nullopt;
							const ExpressionInfo* source_info =
								m_semantics.Get(expression.arguments.front().get());
							if (!source_info)
								return std::nullopt;
							auto source = EvaluateConstantBits(
								*expression.arguments.front(),
								source_info->type
							);
							if (!source)
								return std::nullopt;
							if (expected == Type::Bool())
								return *source != 0 ? std::uint64_t{1} : std::uint64_t{0};
							if (source_info->type == Type::Bool())
								return *source != 0 ? std::uint64_t{1} : std::uint64_t{0};
							if (source_info->type.is_signed)
								return MaskBits(
									static_cast<std::uint64_t>(
										SignExtendBits(*source, source_info->type.bit_width)
									),
									width
								);
							return MaskBits(*source, width);
						}
					case Expr::Kind::Index:
						{
							if (expression.first && expression.first->kind == Expr::Kind::Member
							    && expression.first->text == "bits" && expression.first->first
							    && expression.second && expression.second->kind == Expr::Kind::Range
							    && expression.second->first)
							{
								const ExpressionInfo* source_info =
									m_semantics.Get(expression.first->first.get());
								if (!source_info || !source_info->type.IsConcreteInteger())
									return std::nullopt;
								auto source = EvaluateConstantBits(
									*expression.first->first,
									source_info->type
								);
								const ExpressionInfo* begin_info =
									m_semantics.Get(expression.second->first.get());
								const std::uint64_t begin = begin_info && begin_info->interval.known
								                              ? begin_info->interval.lower
								                              : expression.second->first->integer_value;
								if (!source || begin >= 64)
									return std::nullopt;
								return MaskBits(*source >> begin, width);
							}
							return std::nullopt;
						}
					default: return std::nullopt;
				}
			}

			LLVMValueRef EmitFloatConstant(
				const Expr& expression,
				const Type& expected,
				bool        negative = false
			)
			{
				if (expression.kind == Expr::Kind::Unary && expression.first
				    && (expression.text == "+" || expression.text == "-"))
					return EmitFloatConstant(
						*expression.first,
						expected,
						negative != (expression.text == "-")
					);
				if (expression.kind == Expr::Kind::Name || expression.kind == Expr::Kind::Member)
				{
					const auto rg = m_semantics.resolved_globals.find(&expression);
					if (rg != m_semantics.resolved_globals.end())
					{
						const auto found = m_semantics.globals.find(rg->second);
						if (found != m_semantics.globals.end() && found->second.declaration
						    && found->second.declaration->value)
							return EmitFloatConstant(
								*found->second.declaration->value,
								expected,
								negative
							);
						return nullptr;
					}
					if (expression.kind == Expr::Kind::Name)
					{
						const auto found = m_semantics.globals.find(expression.text);
						if (found != m_semantics.globals.end() && found->second.declaration
						    && found->second.declaration->value)
							return EmitFloatConstant(
								*found->second.declaration->value,
								expected,
								negative
							);
						return nullptr;
					}
				}
				if (expression.kind == Expr::Kind::Conditional && expression.first
				    && expression.second && expression.third)
				{
					if (auto cond = EvaluateConstantBits(*expression.first, Type::Bool()))
						return EmitFloatConstant(
							*cond != 0 ? *expression.second : *expression.third,
							expected,
							negative
						);
					return nullptr;
				}
				if (expression.kind != Expr::Kind::Float)
					return nullptr;
				const ParsedFloatLiteral parsed = ParseFloatLiteral(expression.text);
				if (!parsed.valid)
					return nullptr;
				std::string normalized;
				normalized.reserve(parsed.numeric_length + (negative ? 1u : 0u));
				if (negative)
					normalized.push_back('-');
				for (std::size_t index = 0; index < parsed.numeric_length; ++index)
					if (expression.text[index] != '_')
						normalized.push_back(expression.text[index]);
				return LLVM().LLVMConstRealOfStringAndSize(
					LowerType(expected),
					normalized.data(),
					normalized.size()
				);
			}

			LLVMValueRef EmitConstant(const Expr& expression, const Type& expected)
			{
				if (expression.kind == Expr::Kind::Name)
				{
					const auto found = m_global_initializers.find(expression.text);
					if (found != m_global_initializers.end())
						return found->second;
				}
				if (expression.kind == Expr::Kind::Conditional && expression.first
				    && expression.second && expression.third)
				{
					if (auto cond = EvaluateConstantBits(*expression.first, Type::Bool()))
						return EmitConstant(
							*cond != 0 ? *expression.second : *expression.third,
							expected
						);
				}
				if (expected.IsFloat())
					if (LLVMValueRef value = EmitFloatConstant(expression, expected))
						return value;
				if (auto bits = EvaluateConstantBits(expression, expected))
					return LLVM().LLVMConstInt(LowerType(expected), *bits, false);
				const ExpressionInfo* constant_info = m_semantics.Get(&expression);
				if ((expected.IsConcreteInteger() || expected.kind == Type::Kind::Enum
				     || expected == Type::Bool())
				    && constant_info && constant_info->interval.known
				    && constant_info->interval.lower == constant_info->interval.upper)
					return LLVM()
					    .LLVMConstInt(LowerType(expected), constant_info->interval.lower, false);
				if (expression.kind == Expr::Kind::Integer)
					return LLVM()
					    .LLVMConstInt(LowerType(expected), expression.integer_value, false);
				if (expression.kind == Expr::Kind::Bool)
					return LLVM()
					    .LLVMConstInt(LowerType(expected), expression.bool_value ? 1 : 0, false);
				if (expression.kind == Expr::Kind::Null)
					return LLVM().LLVMConstNull(LowerType(expected));
				if (expression.kind == Expr::Kind::ByteCharacter)
				{
					const std::vector<std::uint8_t> bytes =
						DecodeByteLiteral(expression.text).bytes;
					return LLVM().LLVMConstInt(
						LowerType(expected),
						bytes.empty() ? 0 : bytes.front(),
						false
					);
				}
				if (expression.kind == Expr::Kind::Unary && expression.first)
				{
					LLVMValueRef operand = EmitConstant(*expression.first, expected);
					if (!operand)
						return nullptr;
					if (expression.text == "+")
						return operand;
					if (expression.text == "-")
						return LLVM().LLVMConstNeg(operand);
					if (expression.text == "!" || expression.text == "~")
						return LLVM().LLVMConstNot(operand);
				}
				if ((expression.kind == Expr::Kind::ByteString
				     || expression.kind == Expr::Kind::String)
				    && expected.kind == Type::Kind::Array && expected.element)
				{
					const std::vector<std::uint8_t> bytes =
						DecodeByteLiteral(expression.text).bytes;
					std::vector<LLVMValueRef> values;
					values.reserve(bytes.size());
					LLVMTypeRef element_type = LowerType(*expected.element);
					for (std::uint8_t byte: bytes)
						values.push_back(LLVM().LLVMConstInt(element_type, byte, false));
					return LLVM().LLVMConstArray2(element_type, values.data(), values.size());
				}
				if (expected.kind == Type::Kind::Union)
				{
					const auto union_it = m_semantics.unions.find(expected.name);
					if (union_it == m_semantics.unions.end())
						return nullptr;
					const UnionSymbol&    tagged = union_it->second;
					const ExpressionInfo* info   = m_semantics.Get(&expression);
					if (!info || !info->interval.known)
						return nullptr;
					const std::uint32_t tag = static_cast<std::uint32_t>(info->interval.lower);
					if (tag >= tagged.variants.size())
						return nullptr;
					const UnionVariantSymbol& variant = tagged.variants[tag];
					if (variant.type.kind == Type::Kind::Void)
						return BuildUnionConstant(tagged, tag, nullptr);
					const Expr* payload_expr = nullptr;
					if (expression.kind == Expr::Kind::Call && expression.arguments.size() == 1)
						payload_expr = expression.arguments[0].get();
					else if (expression.kind == Expr::Kind::CompoundLiteral
					         && expression.initializers.size() == 1)
						payload_expr = expression.initializers[0].value.get();
					if (!payload_expr)
						return nullptr;
					LLVMValueRef payload_const = EmitConstant(*payload_expr, variant.type);
					if (!payload_const)
						return nullptr;
					return BuildUnionConstant(tagged, tag, payload_const);
				}
				if (expression.kind == Expr::Kind::Member)
				{
					if (const auto rg = m_semantics.resolved_globals.find(&expression);
					    rg != m_semantics.resolved_globals.end())
					{
						const auto found = m_global_initializers.find(rg->second);
						if (found != m_global_initializers.end())
							return found->second;
					}
					if (const Expr* field_expr = ResolveConstantStructFieldExpr(expression))
						return EmitConstant(*field_expr, expected);
					const ExpressionInfo* info = m_semantics.Get(&expression);
					if (info && info->interval.known)
						return LLVM()
						    .LLVMConstInt(LowerType(expected), info->interval.lower, false);
				}
				if (expression.kind == Expr::Kind::EnumShorthand)
				{
					const ExpressionInfo* info = m_semantics.Get(&expression);
					if (info && info->interval.known)
						return LLVM()
						    .LLVMConstInt(LowerType(expected), info->interval.lower, false);
				}
				if (expression.kind == Expr::Kind::CompoundLiteral)
				{
					if (expected.kind == Type::Kind::Struct)
					{
						const auto struct_it = m_semantics.structs.find(expected.name);
						if (struct_it == m_semantics.structs.end())
							return nullptr;
						const StructSymbol&       structure = struct_it->second;
						std::vector<LLVMValueRef> fields(structure.fields.size(), nullptr);
						for (std::size_t index = 0; index < expression.initializers.size(); ++index)
						{
							const Expr::InitializerItem& item = expression.initializers[index];
							if (!item.value)
								return nullptr;
							std::size_t field_index = index;
							if (!item.field_name.empty())
							{
								const auto it = structure.field_indices.find(item.field_name);
								if (it == structure.field_indices.end())
									return nullptr;
								field_index = it->second;
							}
							if (field_index >= fields.size())
								return nullptr;
							fields[field_index] =
								EmitConstant(*item.value, structure.fields[field_index].type);
							if (!fields[field_index])
								return nullptr;
						}
						bool exact_types = true;
						for (std::size_t index = 0; index < fields.size(); ++index)
							if (LLVM().LLVMTypeOf(fields[index])
							    != LowerType(structure.fields[index].type))
								exact_types = false;
						if (exact_types)
							return LLVM().LLVMConstNamedStruct(
								LowerType(expected),
								fields.data(),
								static_cast<unsigned>(fields.size())
							);
						return LLVM().LLVMConstStructInContext(
							m_context.get(),
							fields.data(),
							static_cast<unsigned>(fields.size()),
							0
						);
					}
					if (expected.kind == Type::Kind::Array && expected.element)
					{
						std::vector<LLVMValueRef> values;
						values.reserve(expression.initializers.size());
						LLVMTypeRef expected_elem = LowerType(*expected.element);
						bool        uniform       = true;
						for (const Expr::InitializerItem& item: expression.initializers)
						{
							if (!item.value)
								return nullptr;
							LLVMValueRef element = EmitConstant(*item.value, *expected.element);
							if (!element)
								return nullptr;
							if (LLVM().LLVMTypeOf(element) != expected_elem)
								uniform = false;
							values.push_back(element);
						}
						if (uniform)
							return LLVM().LLVMConstArray2(
								expected_elem,
								values.data(),
								values.size()
							);
						return LLVM().LLVMConstStructInContext(
							m_context.get(),
							values.data(),
							static_cast<unsigned>(values.size()),
							1
						);
					}
				}
				if (expression.kind == Expr::Kind::Lut && expected.kind == Type::Kind::Array
				    && expected.element && expression.first)
				{
					LLVMValueRef default_value = EmitConstant(*expression.first, *expected.element);
					if (!default_value)
						return nullptr;
					std::vector<LLVMValueRef> values(
						static_cast<std::size_t>(expected.array_length),
						default_value
					);
					for (std::size_t index = 0; index + 1 < expression.arguments.size(); index += 2)
					{
						const Expr& key          = *expression.arguments[index];
						const Expr& value        = *expression.arguments[index + 1];
						auto        key_bounds   = ConstantBounds(key);
						auto        value_bounds = ConstantBounds(value);
						if (!key_bounds || !value_bounds || key_bounds->second >= values.size())
							return nullptr;
						for (std::uint64_t destination = key_bounds->first;
						     destination <= key_bounds->second;
						     ++destination)
						{
							const std::uint64_t source =
								value.kind == Expr::Kind::Range
									? value_bounds->first + destination - key_bounds->first
									: value_bounds->first;
							values[static_cast<std::size_t>(destination)] =
								LLVM().LLVMConstInt(LowerType(*expected.element), source, false);
						}
					}
					return LLVM().LLVMConstArray2(
						LowerType(*expected.element),
						values.data(),
						values.size()
					);
				}
				return nullptr;
			}

			std::optional<std::pair<std::uint64_t, std::uint64_t>> ConstantBounds(
				const Expr& expression
			) const
			{
				auto exact = [&](const Expr& value) -> std::optional<std::uint64_t>
				{
					const ExpressionInfo* info = m_semantics.Get(&value);
					if (!info)
						return std::nullopt;
					if (info->signed_constant.known)
						return static_cast<std::uint64_t>(info->signed_constant.value);
					if (!info->interval.known || info->interval.lower != info->interval.upper)
						return std::nullopt;
					return info->interval.lower;
				};
				if (expression.kind != Expr::Kind::Range)
				{
					auto value = exact(expression);
					return value ? std::optional(std::pair{*value, *value}) : std::nullopt;
				}
				if (!expression.first || !expression.second)
					return std::nullopt;
				auto first = exact(*expression.first);
				auto last  = exact(*expression.second);
				if (!first || !last)
					return std::nullopt;
				return std::pair{*first, expression.text == ".." ? *last - 1 : *last};
			}

			bool PassStructByConstPointer(
				const FunctionSymbol&  symbol,
				const ParameterSymbol& parameter
			) const
			{
				return !parameter.out && parameter.is_const
				    && parameter.type.kind == Type::Kind::Struct
				    && symbol.export_linkage == ExportLinkage::None && !symbol.is_extern;
			}

			const void* CallArgRootSymbol(const Expr* expr) const
			{
				const Expr* cur = expr;
				while (cur)
				{
					if (cur->kind == Expr::Kind::Member && cur->first)
						cur = cur->first.get();
					else if (cur->kind == Expr::Kind::Index && cur->first)
						cur = cur->first.get();
					else if (cur->kind == Expr::Kind::Unary && cur->text == "&" && cur->first)
						cur = cur->first.get();
					else
						break;
				}
				if (!cur)
					return nullptr;
				const ExpressionInfo* info = m_semantics.Get(cur);
				return info ? info->symbol : nullptr;
			}

			void DeclareFunctions()
			{
				auto declare_one = [&](const std::string& key, const FunctionSymbol& symbol)
				{
					if (!symbol.declaration || symbol.is_spec || symbol.is_lemma)
						return;
					const FunctionDecl&      function = *symbol.declaration;
					std::vector<LLVMTypeRef> parameters;
					for (const ParameterSymbol& parameter: symbol.parameters)
					{
						if (parameter.out || PassStructByConstPointer(symbol, parameter))
						{
							parameters.push_back(
								LLVM().LLVMPointerTypeInContext(m_context.get(), 0)
							);
						}
						else if (parameter.type.kind == Type::Kind::Slice)
						{
							parameters.push_back(
								LLVM().LLVMPointerTypeInContext(m_context.get(), 0)
							);
							parameters.push_back(LLVM().LLVMInt64TypeInContext(m_context.get()));
						}
						else
						{
							parameters.push_back(LowerType(parameter.type));
						}
					}
					LLVMTypeRef function_type = LLVM().LLVMFunctionType(
						LowerType(symbol.return_type),
						parameters.data(),
						parameters.size(),
						false
					);
					const std::string& native_name = symbol.link_name;
					LLVMValueRef       value =
						LLVM().LLVMAddFunction(m_module.get(), native_name.c_str(), function_type);
					if (!symbol.is_imported && !symbol.is_pub
					    && function.export_linkage == ExportLinkage::None && !function.is_extern
					    && function.name != "main")
						LLVM().LLVMSetLinkage(value, LLVMInternalLinkage);
					if (const char* extension = ExtensionAttribute(symbol.return_type))
						AddAttribute(value, LLVMAttributeReturnIndex, extension);
					m_functions.emplace(key, value);
					m_function_types.emplace(key, function_type);
					unsigned llvm_index = 0;
					for (const ParameterSymbol& parameter: symbol.parameters)
					{
						LLVMValueRef argument = LLVM().LLVMGetParam(value, llvm_index);
						LLVM().LLVMSetValueName2(
							argument,
							parameter.name.c_str(),
							parameter.name.size()
						);
						if (parameter.noalias)
							AddAttribute(value, llvm_index + 1, "noalias");
						if (PassStructByConstPointer(symbol, parameter))
						{
							AddAttribute(value, llvm_index + 1, "readonly");
							AddAttribute(value, llvm_index + 1, "nonnull");
						}
						else if (!parameter.out && parameter.type.kind != Type::Kind::Slice)
							if (const char* extension = ExtensionAttribute(parameter.type))
								AddAttribute(value, llvm_index + 1, extension);
						if (!parameter.out && parameter.type.kind == Type::Kind::Slice
						    && parameter.type.is_const)
							AddAttribute(value, llvm_index + 1, "readonly");
						++llvm_index;
						if (parameter.type.kind == Type::Kind::Slice && !parameter.out)
						{
							LLVMValueRef      length      = LLVM().LLVMGetParam(value, llvm_index);
							const std::string length_name = parameter.name + ".len";
							LLVM()
								.LLVMSetValueName2(length, length_name.c_str(), length_name.size());
							++llvm_index;
						}
					}
					if (!symbol.is_imported && function.is_inline)
						AddAttribute(value, LLVMAttributeFunctionIndex, "alwaysinline");
				};
				for (const auto& iface: m_semantics.imported_modules)
					if (iface && iface->module)
						for (const auto& declaration: iface->module->declarations)
							if (declaration->kind == Decl::Kind::Function && declaration->function)
							{
								const std::string key =
									iface->alias + "." + declaration->function->name;
								const auto symbol_it = m_semantics.functions.find(key);
								if (symbol_it != m_semantics.functions.end())
									declare_one(key, symbol_it->second);
							}
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function)
						continue;
					const auto symbol_it = m_semantics.functions.find(declaration->function->name);
					if (symbol_it != m_semantics.functions.end())
						declare_one(declaration->function->name, symbol_it->second);
				}
			}

			void EmitFunctions()
			{
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function
					    || declaration->function->is_extern || declaration->function->is_spec
					    || declaration->function->is_lemma)
						continue;
					EmitFunction(*declaration->function);
				}
			}

			void InitializeDebugInfo()
			{
				LLVMTypeRef i32_type = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVM().LLVMAddModuleFlag(
					m_module.get(),
					LLVMModuleFlagBehaviorWarning,
					"Dwarf Version",
					13,
					LLVM().LLVMValueAsMetadata(LLVM().LLVMConstInt(i32_type, 4, false))
				);
				LLVM().LLVMAddModuleFlag(
					m_module.get(),
					LLVMModuleFlagBehaviorWarning,
					"Debug Info Version",
					18,
					LLVM().LLVMValueAsMetadata(
						LLVM().LLVMConstInt(i32_type, LLVM().LLVMDebugMetadataVersion(), false)
					)
				);
				m_di_builder.reset(LLVM().LLVMCreateDIBuilder(m_module.get()));
				std::string directory = ".";
				std::string filename  = m_options.source_path;
				if (filename.empty() || filename.front() == '<')
					filename = m_options.module_name + ".rhn";
				else
				{
					const std::size_t slash = filename.find_last_of("/\\");
					if (slash != std::string::npos)
					{
						directory = slash == 0 ? "/" : filename.substr(0, slash);
						filename  = filename.substr(slash + 1);
					}
				}
				m_di_file = LLVM().LLVMDIBuilderCreateFile(
					m_di_builder.get(),
					filename.c_str(),
					filename.size(),
					directory.c_str(),
					directory.size()
				);
				const std::string producer = "rheniumc";
				m_di_compile_unit          = LLVM().LLVMDIBuilderCreateCompileUnit(
                    m_di_builder.get(),
                    LLVMDWARFSourceLanguageC99,
                    m_di_file,
                    producer.c_str(),
                    producer.size(),
                    m_options.optimize ? 1 : 0,
                    "",
                    0,
                    0,
                    "",
                    0,
                    LLVMDWARFEmissionFull,
                    0,
                    0,
                    0,
                    "",
                    0,
                    "",
                    0
                );
			}

			std::uint64_t DITypeSizeBits(const Type& type)
			{
				if (type.kind == Type::Kind::Void)
					return 0;
				return LLVM().LLVMABISizeOfType(m_target_data.get(), LowerType(type)) * 8;
			}

			LLVMMetadataRef LowerDIType(const Type& type)
			{
				if (!m_di_builder)
					return nullptr;
				const std::uint64_t ptr_bits =
					static_cast<std::uint64_t>(LLVM().LLVMPointerSize(m_target_data.get())) * 8;
				switch (type.kind)
				{
					case Type::Kind::Void: return nullptr;
					case Type::Kind::Bool:
						return LLVM().LLVMDIBuilderCreateBasicType(
							m_di_builder.get(),
							"bool",
							4,
							8,
							2,  // DW_ATE_boolean
							LLVMDIFlagZero
						);
					case Type::Kind::Integer:
						{
							const std::uint64_t bits =
								std::max<std::uint64_t>(8, DITypeSizeBits(type));
							const std::string name =
								type.name.empty() ? (type.is_signed ? "int" : "uint") : type.name;
							return LLVM().LLVMDIBuilderCreateBasicType(
								m_di_builder.get(),
								name.c_str(),
								name.size(),
								bits,
								type.is_signed ? 5 : 7,  // DW_ATE_signed / DW_ATE_unsigned
								LLVMDIFlagZero
							);
						}
					case Type::Kind::Float:
						{
							const std::string name = type.name.empty() ? "float" : type.name;
							return LLVM().LLVMDIBuilderCreateBasicType(
								m_di_builder.get(),
								name.c_str(),
								name.size(),
								type.bit_width,
								4,  // DW_ATE_float
								LLVMDIFlagZero
							);
						}
					case Type::Kind::Pointer:
						{
							LLVMMetadataRef pointee =
								type.element ? LowerDIType(*type.element) : nullptr;
							return LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								pointee,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
						}
					case Type::Kind::Slice:
						{
							LLVMMetadataRef elem_di =
								type.element ? LowerDIType(*type.element) : nullptr;
							LLVMMetadataRef ptr_di = LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								elem_di,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
							LLVMMetadataRef len_di =
								LowerDIType(Type::Integer(64, false, "usize"));
							LLVMMetadataRef members[2] = {
								LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									"ptr",
									3,
									m_di_file,
									0,
									ptr_bits,
									static_cast<std::uint32_t>(ptr_bits),
									0,
									LLVMDIFlagZero,
									ptr_di
								),
								LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									"len",
									3,
									m_di_file,
									0,
									64,
									64,
									ptr_bits,
									LLVMDIFlagZero,
									len_di
								),
							};
							const std::string sname = "slice";
							return LLVM().LLVMDIBuilderCreateStructType(
								m_di_builder.get(),
								m_di_file,
								sname.c_str(),
								sname.size(),
								m_di_file,
								0,
								ptr_bits + 64,
								static_cast<std::uint32_t>(ptr_bits),
								LLVMDIFlagZero,
								nullptr,
								members,
								2,
								0,
								nullptr,
								"",
								0
							);
						}
					case Type::Kind::DynamicArray:
						{
							LLVMMetadataRef elem_di =
								type.element ? LowerDIType(*type.element) : nullptr;
							return LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								elem_di,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
						}
					case Type::Kind::Array:
						{
							LLVMMetadataRef elem_di =
								type.element ? LowerDIType(*type.element) : nullptr;
							LLVMMetadataRef subrange = LLVM().LLVMDIBuilderGetOrCreateSubrange(
								m_di_builder.get(),
								0,
								static_cast<std::int64_t>(type.array_length)
							);
							const std::uint64_t total_bits = DITypeSizeBits(type);
							const std::uint64_t elem_bits =
								type.element ? std::max<std::uint64_t>(8, DITypeSizeBits(*type.element))
								             : 8;
							return LLVM().LLVMDIBuilderCreateArrayType(
								m_di_builder.get(),
								total_bits,
								static_cast<std::uint32_t>(std::min<std::uint64_t>(elem_bits, 64)),
								elem_di,
								&subrange,
								1
							);
						}
					case Type::Kind::Enum:
						{
							const std::string cache_key = "enum:" + type.name;
							if (const auto found = m_di_types.find(cache_key);
							    found != m_di_types.end())
								return found->second;
							const std::uint64_t bits =
								std::max<std::uint64_t>(8, DITypeSizeBits(type));
							LLVMMetadataRef backing = LLVM().LLVMDIBuilderCreateBasicType(
								m_di_builder.get(),
								type.is_signed ? "int" : "uint",
								type.is_signed ? 3 : 4,
								bits,
								type.is_signed ? 5 : 7,
								LLVMDIFlagZero
							);
							std::vector<LLVMMetadataRef> enumerators;
							unsigned                     line = 0;
							if (const auto it = m_semantics.enums.find(type.name);
							    it != m_semantics.enums.end())
							{
								if (it->second.declaration)
									line = static_cast<unsigned>(
										it->second.declaration->span.begin.line
									);
								for (const auto& [cname, cval]: it->second.cases)
									enumerators.push_back(LLVM().LLVMDIBuilderCreateEnumerator(
										m_di_builder.get(),
										cname.c_str(),
										cname.size(),
										static_cast<std::int64_t>(cval),
										type.is_signed ? 0 : 1
									));
							}
							LLVMMetadataRef di = LLVM().LLVMDIBuilderCreateEnumerationType(
								m_di_builder.get(),
								m_di_file,
								type.name.c_str(),
								type.name.size(),
								m_di_file,
								line,
								bits,
								static_cast<std::uint32_t>(std::min<std::uint64_t>(bits, 64)),
								enumerators.data(),
								static_cast<unsigned>(enumerators.size()),
								backing
							);
							m_di_types.emplace(cache_key, di);
							return di;
						}
					case Type::Kind::Struct:
						{
							const std::string cache_key = "struct:" + type.name;
							if (const auto found = m_di_types.find(cache_key);
							    found != m_di_types.end())
								return found->second;
							const auto it = m_semantics.structs.find(type.name);
							if (it == m_semantics.structs.end())
								return nullptr;
							const StructSymbol& structure = it->second;
							const unsigned      line =
								structure.declaration
									? static_cast<unsigned>(structure.declaration->span.begin.line)
									: 0u;
							// Insert a replaceable forward declaration first so recursive
							// pointer structs (`struct Node { Node* next; }`) terminate cleanly.
							constexpr unsigned kDwTagStructureType = 0x13u;
							LLVMMetadataRef    temp_di =
								LLVM().LLVMDIBuilderCreateReplaceableCompositeType(
									m_di_builder.get(),
									kDwTagStructureType,
									type.name.c_str(),
									type.name.size(),
									m_di_file,
									m_di_file,
									line,
									0,
									structure.size * 8,
									static_cast<std::uint32_t>(structure.align * 8),
									LLVMDIFlagFwdDecl,
									"",
									0
								);
							m_di_types[cache_key] = temp_di;
							std::vector<LLVMMetadataRef> members;
							members.reserve(structure.fields.size());
							for (const StructFieldSymbol& field: structure.fields)
							{
								LLVMMetadataRef     ftype = LowerDIType(field.type);
								const std::uint64_t fsize = DITypeSizeBits(field.type);
								const std::uint32_t falign =
									static_cast<std::uint32_t>(
										std::max<std::uint64_t>(8, std::min<std::uint64_t>(fsize, 64))
									);
								members.push_back(LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									field.name.c_str(),
									field.name.size(),
									m_di_file,
									line,
									fsize,
									falign,
									field.offset * 8,
									LLVMDIFlagZero,
									ftype
								));
							}
							LLVMMetadataRef di = LLVM().LLVMDIBuilderCreateStructType(
								m_di_builder.get(),
								m_di_file,
								type.name.c_str(),
								type.name.size(),
								m_di_file,
								line,
								structure.size * 8,
								static_cast<std::uint32_t>(structure.align * 8),
								LLVMDIFlagZero,
								nullptr,
								members.data(),
								static_cast<unsigned>(members.size()),
								0,
								nullptr,
								"",
								0
							);
							m_di_types[cache_key] = di;
							LLVM().LLVMMetadataReplaceAllUsesWith(temp_di, di);
							return di;
						}
					case Type::Kind::Union:
						{
							const std::string cache_key = "union:" + type.name;
							if (const auto found = m_di_types.find(cache_key);
							    found != m_di_types.end())
								return found->second;
							const auto it = m_semantics.unions.find(type.name);
							if (it == m_semantics.unions.end())
								return nullptr;
							const UnionSymbol& tagged = it->second;
							const unsigned     line =
								tagged.declaration
									? static_cast<unsigned>(tagged.declaration->span.begin.line)
									: 0u;
							const std::uint32_t tag_bits =
								std::max<std::uint32_t>(8, tagged.tag_bit_width);
							const std::string tag_name = "u" + std::to_string(tag_bits);
							LLVMMetadataRef   tag_ty   = LowerDIType(
                                Type::Integer(tag_bits, false, tag_name)
                            );
							std::vector<LLVMMetadataRef> members;
							members.push_back(LLVM().LLVMDIBuilderCreateMemberType(
								m_di_builder.get(),
								m_di_file,
								"tag",
								3,
								m_di_file,
								line,
								tag_bits,
								tag_bits,
								0,
								LLVMDIFlagZero,
								tag_ty
							));
							if (tagged.payload_size > 0)
							{
								LLVMMetadataRef byte_ty = LowerDIType(Type::Integer(8, false, "u8"));
								LLVMMetadataRef subrange = LLVM().LLVMDIBuilderGetOrCreateSubrange(
									m_di_builder.get(),
									0,
									static_cast<std::int64_t>(tagged.payload_size)
								);
								LLVMMetadataRef payload_ty = LLVM().LLVMDIBuilderCreateArrayType(
									m_di_builder.get(),
									tagged.payload_size * 8,
									8,
									byte_ty,
									&subrange,
									1
								);
								members.push_back(LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									"payload",
									7,
									m_di_file,
									line,
									tagged.payload_size * 8,
									static_cast<std::uint32_t>(tagged.payload_align * 8),
									tagged.payload_offset * 8,
									LLVMDIFlagZero,
									payload_ty
								));
							}
							LLVMMetadataRef di = LLVM().LLVMDIBuilderCreateStructType(
								m_di_builder.get(),
								m_di_file,
								type.name.c_str(),
								type.name.size(),
								m_di_file,
								line,
								tagged.size * 8,
								static_cast<std::uint32_t>(tagged.align * 8),
								LLVMDIFlagZero,
								nullptr,
								members.data(),
								static_cast<unsigned>(members.size()),
								0,
								nullptr,
								"",
								0
							);
							m_di_types.emplace(cache_key, di);
							return di;
						}
					default: return nullptr;
				}
			}

			LLVMMetadataRef CurrentDIScope() const
			{
				for (auto it = m_scopes.rbegin(); it != m_scopes.rend(); ++it)
					if (it->di_scope)
						return it->di_scope;
				return m_current_subprogram;
			}

			LLVMMetadataRef MakeDebugLocation(const SourceSpan& span) const
			{
				if (!m_di_builder)
					return nullptr;
				LLVMMetadataRef scope = CurrentDIScope();
				if (!scope)
					return nullptr;
				const unsigned line =
					span.begin.line > 0 ? static_cast<unsigned>(span.begin.line)
					                    : m_current_function_line;
				const unsigned col =
					span.begin.column > 0 ? static_cast<unsigned>(span.begin.column) : 1u;
				return LLVM().LLVMDIBuilderCreateDebugLocation(
					m_context.get(),
					line,
					col,
					scope,
					nullptr
				);
			}

			void SetDebugLocation(const SourceSpan& span)
			{
				if (!m_di_builder)
					return;
				if (LLVMMetadataRef loc = MakeDebugLocation(span))
					LLVM().LLVMSetCurrentDebugLocation2(m_builder.get(), loc);
			}

			void EmitDebugLocalDeclare(
				const std::string& name,
				const Type&        type,
				LLVMValueRef       storage,
				const SourceSpan&  span
			)
			{
				if (!m_di_builder || !storage)
					return;
				LLVMMetadataRef scope = CurrentDIScope();
				LLVMMetadataRef ty    = LowerDIType(type);
				if (!scope || !ty)
					return;
				const unsigned line =
					span.begin.line > 0 ? static_cast<unsigned>(span.begin.line)
					                    : m_current_function_line;
				LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateAutoVariable(
					m_di_builder.get(),
					scope,
					name.c_str(),
					name.size(),
					m_di_file,
					line,
					ty,
					1,
					LLVMDIFlagZero,
					0
				);
				LLVMMetadataRef expr = LLVM().LLVMDIBuilderCreateExpression(
					m_di_builder.get(),
					nullptr,
					0
				);
				LLVMMetadataRef loc = MakeDebugLocation(span);
				LLVM().LLVMDIBuilderInsertDeclareRecordAtEnd(
					m_di_builder.get(),
					storage,
					var,
					expr,
					loc,
					LLVM().LLVMGetInsertBlock(m_builder.get())
				);
			}

			void EmitFunction(const FunctionDecl& function)
			{
				const auto symbol_it = m_semantics.functions.find(function.name);
				const auto value_it  = m_functions.find(function.name);
				if (symbol_it == m_semantics.functions.end() || value_it == m_functions.end())
					return;
				m_current_symbol        = &symbol_it->second;
				m_current_function      = value_it->second;
				m_current_function_line = function.span.begin.line > 0
				                            ? static_cast<unsigned>(function.span.begin.line)
				                            : 1u;
				if (m_di_builder)
				{
					std::vector<LLVMMetadataRef> param_types;
					param_types.push_back(LowerDIType(m_current_symbol->return_type));
					for (const ParameterSymbol& parameter: m_current_symbol->parameters)
					{
						if (parameter.out || PassStructByConstPointer(*m_current_symbol, parameter))
						{
							const std::uint64_t ptr_bits =
								static_cast<std::uint64_t>(
									LLVM().LLVMPointerSize(m_target_data.get())
								)
								* 8;
							param_types.push_back(LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								LowerDIType(parameter.type),
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							));
						}
						else
							param_types.push_back(LowerDIType(parameter.type));
					}
					LLVMMetadataRef sub_type = LLVM().LLVMDIBuilderCreateSubroutineType(
						m_di_builder.get(),
						m_di_file,
						param_types.data(),
						static_cast<unsigned>(param_types.size()),
						LLVMDIFlagZero
					);
					const bool is_local =
						!m_current_symbol->is_pub
						&& function.export_linkage == ExportLinkage::None
						&& function.name != "main";
					const unsigned scope_line =
						function.body && function.body->span.begin.line > 0
							? static_cast<unsigned>(function.body->span.begin.line)
							: m_current_function_line;
					m_current_subprogram = LLVM().LLVMDIBuilderCreateFunction(
						m_di_builder.get(),
						m_di_file,
						function.name.c_str(),
						function.name.size(),
						m_current_symbol->link_name.c_str(),
						m_current_symbol->link_name.size(),
						m_di_file,
						m_current_function_line,
						sub_type,
						is_local ? 1 : 0,
						1,
						scope_line,
						LLVMDIFlagPrototyped,
						m_options.optimize ? 1 : 0
					);
					LLVM().LLVMSetSubprogram(m_current_function, m_current_subprogram);
				}
				m_entry_block = LLVM().LLVMAppendBasicBlockInContext(
                    m_context.get(),
                    m_current_function,
                    "entry"
                );
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), m_entry_block);
				m_scopes.clear();
				m_break_targets.clear();
				m_continue_targets.clear();
				m_label_blocks.clear();
				m_label_offsets.clear();
				m_wrapping_depth = 0;
				if (function.body && function.body->kind == Stmt::Kind::Block)
					for (const auto& statement: function.body->statements)
						if (statement->kind == Stmt::Kind::Label)
						{
							m_label_offsets.emplace(statement->name, statement->span.begin.offset);
							m_label_blocks.emplace(
								statement->name,
								LLVM().LLVMAppendBasicBlockInContext(
									m_context.get(),
									m_current_function,
									("label." + statement->name).c_str()
								)
							);
						}
				PushScope(function.span, m_current_subprogram);
				SetDebugLocation(function.span);

				unsigned llvm_index = 0;
				unsigned arg_index  = 0;
				for (const ParameterSymbol& parameter: m_current_symbol->parameters)
				{
					++arg_index;
					Local local;
					local.type     = parameter.type;
					local.is_const = !parameter.out && parameter.type.kind == Type::Kind::Slice;
					if (parameter.out)
					{
						local.address  = LLVM().LLVMGetParam(m_current_function, llvm_index++);
						local.is_const = false;
					}
					else if (PassStructByConstPointer(*m_current_symbol, parameter))
					{
						local.address  = LLVM().LLVMGetParam(m_current_function, llvm_index++);
						local.is_const = true;
					}
					else if (parameter.type.kind == Type::Kind::Slice)
					{
						local.pointer = LLVM().LLVMGetParam(m_current_function, llvm_index++);
						local.length  = LLVM().LLVMGetParam(m_current_function, llvm_index++);
					}
					else
					{
						LLVMValueRef argument =
							LLVM().LLVMGetParam(m_current_function, llvm_index++);
						local.address = CreateAlloca(parameter.type, parameter.name);
						LLVM().LLVMBuildStore(m_builder.get(), argument, local.address);
					}
					if (m_di_builder && m_current_subprogram)
					{
						const SourceSpan pspan =
							arg_index - 1 < function.parameters.size()
								? function.parameters[arg_index - 1].span
								: function.span;
						const unsigned pline =
							pspan.begin.line > 0 ? static_cast<unsigned>(pspan.begin.line)
							                     : m_current_function_line;
						LLVMMetadataRef expr = LLVM().LLVMDIBuilderCreateExpression(
							m_di_builder.get(),
							nullptr,
							0
						);
						LLVMMetadataRef loc = MakeDebugLocation(pspan);
						if (parameter.type.kind == Type::Kind::Slice && !parameter.out
						    && local.pointer)
						{
							const std::uint64_t ptr_bits =
								static_cast<std::uint64_t>(
									LLVM().LLVMPointerSize(m_target_data.get())
								)
								* 8;
							LLVMMetadataRef elem_di =
								parameter.type.element ? LowerDIType(*parameter.type.element)
								                       : nullptr;
							LLVMMetadataRef ptr_di = LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								elem_di,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
							LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateParameterVariable(
								m_di_builder.get(),
								m_current_subprogram,
								parameter.name.c_str(),
								parameter.name.size(),
								arg_index,
								m_di_file,
								pline,
								ptr_di,
								1,
								LLVMDIFlagZero
							);
							LLVM().LLVMDIBuilderInsertDbgValueRecordAtEnd(
								m_di_builder.get(),
								local.pointer,
								var,
								expr,
								loc,
								m_entry_block
							);
						}
						else if (local.address)
						{
							LLVMMetadataRef pty = LowerDIType(parameter.type);
							if (pty)
							{
								LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateParameterVariable(
									m_di_builder.get(),
									m_current_subprogram,
									parameter.name.c_str(),
									parameter.name.size(),
									arg_index,
									m_di_file,
									pline,
									pty,
									1,
									LLVMDIFlagZero
								);
								LLVM().LLVMDIBuilderInsertDeclareRecordAtEnd(
									m_di_builder.get(),
									local.address,
									var,
									expr,
									loc,
									m_entry_block
								);
							}
						}
					}
					m_scopes.back().locals.emplace(parameter.name, local);
				}

				if (function.body)
					EmitStatement(*function.body);
				if (!IsTerminated(m_builder.get()))
				{
					SetDebugLocation(function.span);
					if (m_current_symbol->return_type.kind == Type::Kind::Void)
						LLVM().LLVMBuildRetVoid(m_builder.get());
					else
						LLVM().LLVMBuildUnreachable(m_builder.get());
				}
				PopScope();
				if (m_di_builder)
					LLVM().LLVMSetCurrentDebugLocation2(m_builder.get(), nullptr);
				m_current_subprogram = nullptr;
				m_current_symbol     = nullptr;
				m_current_function   = nullptr;
				m_entry_block        = nullptr;
			}

			unsigned TypeABIAlignment(const Type& type) const
			{
				switch (type.kind)
				{
					case Type::Kind::Bool: return 1;
					case Type::Kind::Integer:
					case Type::Kind::Enum:
						if (type.bit_width <= 8)
							return 1;
						if (type.bit_width <= 16)
							return 2;
						if (type.bit_width <= 32)
							return 4;
						if (type.bit_width <= 64)
							return 8;
						return 16;
					case Type::Kind::Float:
						if (type.bit_width <= 16)
							return 2;
						if (type.bit_width <= 32)
							return 4;
						if (type.bit_width <= 64)
							return 8;
						return 16;
					case Type::Kind::Pointer:
					case Type::Kind::Slice:
					case Type::Kind::DynamicArray: return 8;
					case Type::Kind::Array:
						return type.element ? TypeABIAlignment(*type.element) : 1;
					case Type::Kind::Struct:
						if (const auto it = m_semantics.structs.find(type.name);
						    it != m_semantics.structs.end() && it->second.align > 0)
							return static_cast<unsigned>(it->second.align);
						return 1;
					case Type::Kind::Union:
						if (const auto it = m_semantics.unions.find(type.name);
						    it != m_semantics.unions.end() && it->second.align > 0)
							return static_cast<unsigned>(it->second.align);
						return 1;
					default: return 0;
				}
			}

			LLVMValueRef CreateAlloca(const Type& type, const std::string& name)
			{
				BuilderPtr   alloca_builder(LLVM().LLVMCreateBuilderInContext(m_context.get()));
				LLVMValueRef first = LLVM().LLVMGetFirstInstruction(m_entry_block);
				if (first)
					LLVM().LLVMPositionBuilderBefore(alloca_builder.get(), first);
				else
					LLVM().LLVMPositionBuilderAtEnd(alloca_builder.get(), m_entry_block);
				LLVMValueRef alloca_inst =
					LLVM().LLVMBuildAlloca(alloca_builder.get(), LowerType(type), name.c_str());
				if (const unsigned align = TypeABIAlignment(type); align > 1)
					LLVM().LLVMSetAlignment(alloca_inst, align);
				return alloca_inst;
			}

			void DeclareAutomaticStorageRuntime()
			{
				if (m_calloc)
					return;
				LLVMTypeRef usize_type   = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef pointer_type = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
				LLVMTypeRef calloc_parameters[] = {usize_type, usize_type};
				m_calloc_type = LLVM().LLVMFunctionType(pointer_type, calloc_parameters, 2, false);
				m_calloc      = LLVM().LLVMAddFunction(m_module.get(), "calloc", m_calloc_type);
				m_free_type   = LLVM().LLVMFunctionType(
                    LLVM().LLVMVoidTypeInContext(m_context.get()),
                    &pointer_type,
                    1,
                    false
                );
				m_free       = LLVM().LLVMAddFunction(m_module.get(), "free", m_free_type);
			}

			void DeclareAbortRuntime()
			{
				if (m_abort)
					return;
				m_abort_type = LLVM().LLVMFunctionType(
					LLVM().LLVMVoidTypeInContext(m_context.get()),
					nullptr,
					0,
					false
				);
				m_abort = LLVM().LLVMAddFunction(m_module.get(), "abort", m_abort_type);
				AddAttribute(m_abort, LLVMAttributeFunctionIndex, "noreturn");
			}

			Local EmitDynamicArray(const Stmt& statement, const Type& type)
			{
				DeclareAutomaticStorageRuntime();
				Value        extent     = EmitExpression(*statement.array_extent);
				LLVMTypeRef  usize_type = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMValueRef length     = extent.value;
				if (LLVM().LLVMTypeOf(length) != usize_type)
					length = LLVM().LLVMBuildIntCast2(
						m_builder.get(),
						length,
						usize_type,
						false,
						statement.name.c_str()
					);
				const std::uint64_t abi_size = std::max<std::uint64_t>(
					1,
					LLVM().LLVMABISizeOfType(m_target_data.get(), LowerType(*type.element))
				);
				LLVMValueRef arguments[] = {
					length,
					LLVM().LLVMConstInt(usize_type, abi_size, false),
				};
				LLVMValueRef pointer = LLVM().LLVMBuildCall2(
					m_builder.get(),
					m_calloc_type,
					m_calloc,
					arguments,
					2,
					(statement.name + ".storage").c_str()
				);
				if (statement.else_branch)
				{
					AddAttribute(m_calloc, LLVMAttributeFunctionIndex, "nobuiltin");
					AddCallAttribute(pointer, LLVMAttributeFunctionIndex, "nobuiltin");
				}

				LLVMValueRef zero  = LLVM().LLVMConstInt(usize_type, 0, false);
				LLVMValueRef empty = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntEQ,
					length,
					zero,
					(statement.name + ".empty").c_str()
				);
				LLVMValueRef allocated = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntNE,
					pointer,
					LLVM().LLVMConstNull(LLVM().LLVMPointerTypeInContext(m_context.get(), 0)),
					(statement.name + ".allocated").c_str()
				);
				LLVMValueRef available = LLVM().LLVMBuildOr(
					m_builder.get(),
					empty,
					allocated,
					(statement.name + ".available").c_str()
				);
				LLVMBasicBlockRef failure = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"allocation.failed"
				);
				LLVMBasicBlockRef success = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"allocation.ready"
				);
				LLVM().LLVMBuildCondBr(m_builder.get(), available, success, failure);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), failure);
				if (statement.else_branch)
				{
					EmitStatement(*statement.else_branch);
					if (!IsTerminated(m_builder.get()))
						LLVM().LLVMBuildUnreachable(m_builder.get());
				}
				else
				{
					DeclareAbortRuntime();
					LLVM().LLVMBuildCall2(m_builder.get(), m_abort_type, m_abort, nullptr, 0, "");
					LLVM().LLVMBuildUnreachable(m_builder.get());
				}
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), success);

				m_scopes.back().cleanups.push_back(
					Cleanup{Cleanup::Kind::Free, pointer, nullptr, statement.span.begin.offset}
				);
				Local local;
				local.type     = type;
				local.pointer  = pointer;
				local.length   = length;
				local.is_const = false;
				return local;
			}

			void EmitFree(LLVMValueRef pointer)
			{
				DeclareAutomaticStorageRuntime();
				LLVM().LLVMBuildCall2(m_builder.get(), m_free_type, m_free, &pointer, 1, "");
			}

			void EmitCleanup(const Cleanup& cleanup)
			{
				if (cleanup.kind == Cleanup::Kind::Free)
					EmitFree(cleanup.pointer);
				else if (cleanup.defer_body && !IsTerminated(m_builder.get()))
					EmitStatement(*cleanup.defer_body);
			}

			void EmitCleanupsToDepth(std::size_t depth)
			{
				std::vector<Cleanup> pending;
				for (std::size_t index = m_scopes.size(); index > depth; --index)
				{
					const auto& cleanups = m_scopes[index - 1].cleanups;
					pending.insert(pending.end(), cleanups.rbegin(), cleanups.rend());
				}
				for (const Cleanup& cleanup: pending)
					EmitCleanup(cleanup);
			}

			void EmitGotoCleanups(std::size_t target_offset)
			{
				std::vector<Cleanup> pending;
				for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
				{
					const bool target_in_scope = scope->span.begin.offset <= target_offset
					                          && target_offset < scope->span.end.offset;
					for (auto cleanup = scope->cleanups.rbegin(); cleanup != scope->cleanups.rend();
					     ++cleanup)
						if (!target_in_scope || cleanup->declaration_offset > target_offset)
							pending.push_back(*cleanup);
				}
				for (const Cleanup& cleanup: pending)
					EmitCleanup(cleanup);
			}

			void EmitStatement(const Stmt& statement)
			{
				if (IsTerminated(m_builder.get()) && statement.kind != Stmt::Kind::Label)
					return;
				SetDebugLocation(statement.span);
				switch (statement.kind)
				{
					case Stmt::Kind::Block:
						PushScope(statement.span);
						for (const auto& child: statement.statements)
						{
							if (IsTerminated(m_builder.get()) && child->kind != Stmt::Kind::Label)
								continue;
							EmitStatement(*child);
						}
						PopScope();
						break;
					case Stmt::Kind::Variable:
						{
							Type type = ResolveStatementType(statement);
							if (type.kind == Type::Kind::DynamicArray)
							{
								Local dyn = EmitDynamicArray(statement, type);
								if (m_di_builder && dyn.pointer)
								{
									LLVMMetadataRef scope = CurrentDIScope();
									LLVMMetadataRef ty    = LowerDIType(type);
									if (scope && ty)
									{
										const unsigned line =
											statement.span.begin.line > 0
												? static_cast<unsigned>(statement.span.begin.line)
												: m_current_function_line;
										LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateAutoVariable(
											m_di_builder.get(),
											scope,
											statement.name.c_str(),
											statement.name.size(),
											m_di_file,
											line,
											ty,
											1,
											LLVMDIFlagZero,
											0
										);
										LLVMMetadataRef expr = LLVM().LLVMDIBuilderCreateExpression(
											m_di_builder.get(),
											nullptr,
											0
										);
										LLVM().LLVMDIBuilderInsertDbgValueRecordAtEnd(
											m_di_builder.get(),
											dyn.pointer,
											var,
											expr,
											MakeDebugLocation(statement.span),
											LLVM().LLVMGetInsertBlock(m_builder.get())
										);
									}
								}
								m_scopes.back().locals[statement.name] = dyn;
								break;
							}
							Local local;
							local.type     = type;
							local.is_const = statement.is_const;
							local.address  = CreateAlloca(type, statement.name);
							EmitDebugLocalDeclare(statement.name, type, local.address, statement.span);
							if (statement.expression)
							{
								Value        initializer = EmitExpression(*statement.expression);
								LLVMValueRef value =
									MaterializeValue(initializer, type, statement.expression->span);
								if (value)
									LLVM().LLVMBuildStore(m_builder.get(), value, local.address);
							}
							else
								LLVM().LLVMBuildStore(
									m_builder.get(),
									LLVM().LLVMConstNull(LowerType(type)),
									local.address
								);
							m_scopes.back().locals[statement.name] = local;
							break;
						}
					case Stmt::Kind::Expression:
						if (statement.expression)
						{
							const ExpressionInfo* expr_info =
								m_semantics.Get(statement.expression.get());
							if (statement.expression->kind == Expr::Kind::Call && expr_info
							    && expr_info->symbol)
							{
								const auto* decl =
									static_cast<const FunctionDecl*>(expr_info->symbol);
								if (decl && (decl->is_lemma || decl->is_spec))
									break;
							}
							EmitExpression(*statement.expression);
						}
						break;
					case Stmt::Kind::Assignment:
						{
							if (statement.operation == "=" && statement.condition
							    && statement.condition->kind == Expr::Kind::Name
							    && statement.condition->text == "_")
							{
								if (statement.expression)
									EmitExpression(*statement.expression);
								break;
							}
							LLVMValueRef          address = EmitAddress(*statement.condition);
							const ExpressionInfo* target_info =
								m_semantics.Get(statement.condition.get());
							if (!address || !target_info)
								break;
							if (statement.operation == "++" || statement.operation == "--")
							{
								LLVMValueRef left = LLVM().LLVMBuildLoad2(
									m_builder.get(),
									LowerType(target_info->type),
									address,
									"step.old"
								);
								LLVMValueRef one =
									LLVM().LLVMConstInt(LowerType(target_info->type), 1, false);
								LLVMValueRef value = EmitIntegerOperation(
									statement.operation == "++" ? "+" : "-",
									left,
									one,
									target_info->type,
									"step.value"
								);
								LLVM().LLVMBuildStore(m_builder.get(), value, address);
								break;
							}
							Value        right       = EmitExpression(*statement.expression);
							LLVMValueRef right_value = MaterializeValue(
								right,
								target_info->type,
								statement.expression->span
							);
							if (!right_value)
								break;
							LLVMValueRef value = right_value;
							if (statement.operation != "=")
							{
								LLVMValueRef left = LLVM().LLVMBuildLoad2(
									m_builder.get(),
									LowerType(target_info->type),
									address,
									"assign.old"
								);
								const std::string operation =
									statement.operation.substr(0, statement.operation.size() - 1);
								value = target_info->type.IsConcreteFloat() ? EmitFloatingOperation(
																				  operation,
																				  left,
																				  value,
																				  "assign.value"
																			  )
								                                            : EmitIntegerOperation(
																				  operation,
																				  left,
																				  value,
																				  target_info->type,
																				  "assign.value"
																			  );
							}
							LLVM().LLVMBuildStore(m_builder.get(), value, address);
							break;
						}
					case Stmt::Kind::Return:
						if (statement.expression
						    && m_current_symbol->return_type.kind != Type::Kind::Void)
						{
							Value        value = EmitExpression(*statement.expression);
							LLVMValueRef materialized = MaterializeValue(
								value,
								m_current_symbol->return_type,
								statement.expression->span
							);
							if (materialized)
							{
								EmitCleanupsToDepth(0);
								LLVM().LLVMBuildRet(m_builder.get(), materialized);
							}
						}
						else
						{
							if (statement.expression)
								EmitExpression(*statement.expression);
							EmitCleanupsToDepth(0);
							LLVM().LLVMBuildRetVoid(m_builder.get());
						}
						break;
					case Stmt::Kind::If: EmitIf(statement); break;
					case Stmt::Kind::While: EmitWhile(statement); break;
					case Stmt::Kind::RangeFor: EmitRangeFor(statement); break;
					case Stmt::Kind::CFor: EmitCFor(statement); break;
					case Stmt::Kind::Match: EmitMatch(statement); break;
					case Stmt::Kind::Break:
						if (!m_break_targets.empty())
						{
							EmitCleanupsToDepth(m_break_targets.back().scope_depth);
							LLVM().LLVMBuildBr(m_builder.get(), m_break_targets.back().block);
						}
						break;
					case Stmt::Kind::Continue:
						if (!m_continue_targets.empty())
						{
							EmitCleanupsToDepth(m_continue_targets.back().scope_depth);
							LLVM().LLVMBuildBr(m_builder.get(), m_continue_targets.back().block);
						}
						break;
					case Stmt::Kind::Goto:
						if (const auto target = m_label_blocks.find(statement.name);
						    target != m_label_blocks.end())
						{
							EmitGotoCleanups(m_label_offsets.at(statement.name));
							LLVM().LLVMBuildBr(m_builder.get(), target->second);
						}
						else
							AddError(
								statement.name_span,
								"unknown goto target `" + statement.name + "`"
							);
						break;
					case Stmt::Kind::Label:
						if (const auto target = m_label_blocks.find(statement.name);
						    target != m_label_blocks.end())
						{
							if (!IsTerminated(m_builder.get()))
								LLVM().LLVMBuildBr(m_builder.get(), target->second);
							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), target->second);
						}
						else
							AddError(statement.name_span, "unknown label `" + statement.name + "`");
						break;
					case Stmt::Kind::Wrapping:
						++m_wrapping_depth;
						if (statement.then_branch)
							EmitStatement(*statement.then_branch);
						--m_wrapping_depth;
						break;
					case Stmt::Kind::Unsafe:
						if (statement.then_branch)
							EmitStatement(*statement.then_branch);
						break;
					case Stmt::Kind::Defer:
						if (!m_scopes.empty() && statement.then_branch)
							m_scopes.back().cleanups.push_back(
								Cleanup{
									Cleanup::Kind::Defer,
									nullptr,
									statement.then_branch.get(),
									statement.span.begin.offset,
								}
							);
						break;
					case Stmt::Kind::Assert: break;
				}
			}

			LLVMValueRef MaterializeValue(
				const Value&      value,
				const Type&       expected,
				const SourceSpan& span
			)
			{
				if (expected.kind == Type::Kind::Slice)
				{
					if (value.type.kind == Type::Kind::Slice && value.value
					    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(value.value))
					           == LLVMStructTypeKind)
						return value.value;
					LLVMValueRef ptr = SequencePointer(value);
					LLVMValueRef len = SequenceLength(value);
					if (ptr && len)
						return PackSlice(ptr, len);
					if (value.address)
						return LLVM().LLVMBuildLoad2(
							m_builder.get(),
							SliceStructType(),
							value.address,
							"slice.value"
						);
					AddError(span, "cannot materialize slice value for native lowering");
					return nullptr;
				}
				if (value.value)
					return value.value;
				if ((expected.kind == Type::Kind::Array || expected.kind == Type::Kind::Struct
				     || expected.kind == Type::Kind::Union)
				    && value.address)
					return LLVM().LLVMBuildLoad2(
						m_builder.get(),
						LowerType(expected),
						value.address,
						expected.kind == Type::Kind::Struct  ? "struct.value"
						: expected.kind == Type::Kind::Union ? "union.value"
						                                     : "array.value"
					);
				AddError(span, "cannot materialize expression value for native lowering");
				return nullptr;
			}

			void EmitIf(const Stmt& statement)
			{
				if (const ExpressionInfo* cond_info = m_semantics.Get(statement.condition.get());
				    cond_info && cond_info->comptime_bool.has_value())
				{
					if (*cond_info->comptime_bool)
					{
						if (statement.then_branch)
							EmitStatement(*statement.then_branch);
					}
					else if (statement.else_branch)
					{
						EmitStatement(*statement.else_branch);
					}
					return;
				}
				Value             condition  = EmitExpression(*statement.condition);
				LLVMBasicBlockRef then_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"if.then"
				);
				LLVMBasicBlockRef else_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"if.else"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"if.end"
				);
				LLVM().LLVMBuildCondBr(m_builder.get(), condition.value, then_block, else_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), then_block);
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), else_block);
				if (statement.else_branch)
					EmitStatement(*statement.else_branch);
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
			}

			void EmitWhile(const Stmt& statement)
			{
				LLVMBasicBlockRef condition_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.cond"
				);
				LLVMBasicBlockRef body_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.body"
				);
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.end"
				);
				LLVM().LLVMBuildBr(m_builder.get(), condition_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
				Value condition = EmitExpression(*statement.condition);
				LLVM().LLVMBuildCondBr(m_builder.get(), condition.value, body_block, end_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				m_break_targets.push_back(BranchTarget{end_block, m_scopes.size()});
				m_continue_targets.push_back(BranchTarget{condition_block, m_scopes.size()});
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), condition_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
			}

			void EmitRangeFor(const Stmt& statement)
			{
				Value        sequence = EmitExpression(*statement.expression);
				LLVMValueRef length   = SequenceLength(sequence);
				LLVMValueRef pointer  = SequencePointer(sequence);
				if (!length || !pointer)
					return;
				const Type   element_type = *sequence.type.element;
				LLVMValueRef index_address =
					CreateAlloca(Type::Integer(64, false, "usize"), statement.name + ".index");
				LLVM().LLVMBuildStore(
					m_builder.get(),
					LLVM().LLVMConstInt(LLVM().LLVMInt64TypeInContext(m_context.get()), 0, false),
					index_address
				);
				LLVMBasicBlockRef condition_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"for.cond"
				);
				LLVMBasicBlockRef body_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"for.body"
				);
				LLVMBasicBlockRef latch_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"for.latch"
				);
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"for.end"
				);
				LLVM().LLVMBuildBr(m_builder.get(), condition_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
				LLVMValueRef index = LLVM().LLVMBuildLoad2(
					m_builder.get(),
					LLVM().LLVMInt64TypeInContext(m_context.get()),
					index_address,
					"for.index"
				);
				LLVMValueRef test =
					LLVM().LLVMBuildICmp(m_builder.get(), LLVMIntULT, index, length, "for.test");
				LLVM().LLVMBuildCondBr(m_builder.get(), test, body_block, end_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				LLVMValueRef element_address = LLVM().LLVMBuildGEP2(
					m_builder.get(),
					LowerType(element_type),
					pointer,
					&index,
					1,
					"for.element"
				);
				const std::size_t outer_scope_depth = m_scopes.size();
				PushScope(statement.then_branch ? statement.then_branch->span : statement.span);
				m_scopes.back().locals[statement.name] =
					Local{element_type, element_address, nullptr, nullptr, true};
				EmitDebugLocalDeclare(statement.name, element_type, element_address, statement.span);
				m_break_targets.push_back(BranchTarget{end_block, outer_scope_depth});
				m_continue_targets.push_back(BranchTarget{latch_block, outer_scope_depth});
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				PopScope();
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), latch_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), latch_block);
				LLVMValueRef old_index = LLVM().LLVMBuildLoad2(
					m_builder.get(),
					LLVM().LLVMInt64TypeInContext(m_context.get()),
					index_address,
					"for.old"
				);
				LLVMValueRef next = LLVM().LLVMBuildAdd(
					m_builder.get(),
					old_index,
					LLVM().LLVMConstInt(LLVM().LLVMInt64TypeInContext(m_context.get()), 1, false),
					"for.next"
				);
				LLVM().LLVMBuildStore(m_builder.get(), next, index_address);
				LLVM().LLVMBuildBr(m_builder.get(), condition_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
			}

			void EmitCFor(const Stmt& statement)
			{
				PushScope(statement.span);
				if (statement.initializer)
					EmitStatement(*statement.initializer);
				const std::size_t loop_scope_depth = m_scopes.size();
				LLVMBasicBlockRef condition_block  = LLVM().LLVMAppendBasicBlockInContext(
                    m_context.get(),
                    m_current_function,
                    "cfor.cond"
                );
				LLVMBasicBlockRef body_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"cfor.body"
				);
				LLVMBasicBlockRef iteration_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"cfor.iter"
				);
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"cfor.end"
				);
				LLVM().LLVMBuildBr(m_builder.get(), condition_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
				if (statement.condition)
				{
					Value condition = EmitExpression(*statement.condition);
					LLVM().LLVMBuildCondBr(m_builder.get(), condition.value, body_block, end_block);
				}
				else
					LLVM().LLVMBuildBr(m_builder.get(), body_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				m_break_targets.push_back(BranchTarget{end_block, loop_scope_depth});
				m_continue_targets.push_back(BranchTarget{iteration_block, loop_scope_depth});
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), iteration_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), iteration_block);
				if (statement.iteration)
					EmitStatement(*statement.iteration);
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), condition_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
				PopScope();
			}

			void EmitMatch(const Stmt& statement)
			{
				Value subject = EmitExpression(*statement.expression);
				if (subject.type.kind == Type::Kind::Union)
				{
					const auto union_it = m_semantics.unions.find(subject.type.name);
					const auto arms_it  = m_semantics.union_match_arms.find(&statement);
					if (union_it == m_semantics.unions.end()
					    || arms_it == m_semantics.union_match_arms.end())
						return;
					const UnionSymbol& tagged          = union_it->second;
					LLVMTypeRef        union_llvm_type = LowerType(subject.type);
					LLVMValueRef       subject_addr    = subject.address;
					if (!subject_addr)
					{
						subject_addr = CreateAlloca(subject.type, "match.union");
						LLVMValueRef val =
							MaterializeValue(subject, subject.type, statement.expression->span);
						if (val)
							LLVM().LLVMBuildStore(m_builder.get(), val, subject_addr);
					}
					LLVMValueRef tag_ptr = LLVM().LLVMBuildStructGEP2(
						m_builder.get(),
						union_llvm_type,
						subject_addr,
						0,
						"union.tag.ptr"
					);
					LLVMTypeRef  tag_type =
						LLVM().LLVMIntTypeInContext(m_context.get(), tagged.tag_bit_width);
					LLVMValueRef tag_val =
						LLVM().LLVMBuildLoad2(m_builder.get(), tag_type, tag_ptr, "union.tag");
					LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(),
						m_current_function,
						"match.end"
					);
					bool has_live_arm = false;
					for (std::size_t index = 0; index < statement.arms.size(); ++index)
					{
						LLVMBasicBlockRef arm_block = LLVM().LLVMAppendBasicBlockInContext(
							m_context.get(),
							m_current_function,
							"match.arm"
						);
						const std::optional<UnionMatchArmInfo>& arm_info =
							index < arms_it->second.size() ? arms_it->second[index]
							                               : std::optional<UnionMatchArmInfo>{};
						LLVMBasicBlockRef next_block = nullptr;
						if (!arm_info)
						{
							LLVM().LLVMBuildBr(m_builder.get(), arm_block);
						}
						else
						{
							next_block = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(),
								m_current_function,
								"match.next"
							);
							LLVMValueRef expected_tag =
								LLVM().LLVMConstInt(tag_type, arm_info->tag, false);
							LLVMValueRef matches = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntEQ,
								tag_val,
								expected_tag,
								"match.tag"
							);
							LLVM().LLVMBuildCondBr(m_builder.get(), matches, arm_block, next_block);
						}
						LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), arm_block);
						PushScope(statement.arms[index]->span);
						if (arm_info && arm_info->has_payload && !arm_info->binding_name.empty())
						{
							LLVMValueRef payload_slot = LLVM().LLVMBuildStructGEP2(
								m_builder.get(),
								union_llvm_type,
								subject_addr,
								1,
								"union.payload.ptr"
							);
							LLVMValueRef loaded = LLVM().LLVMBuildLoad2(
								m_builder.get(),
								LowerType(arm_info->payload_type),
								payload_slot,
								arm_info->binding_name.c_str()
							);
							LLVMValueRef binding_addr =
								CreateAlloca(arm_info->payload_type, arm_info->binding_name);
							LLVM().LLVMBuildStore(m_builder.get(), loaded, binding_addr);
							Local local;
							local.type     = arm_info->payload_type;
							local.address  = binding_addr;
							local.is_const = true;
							m_scopes.back().locals[arm_info->binding_name] = local;
							EmitDebugLocalDeclare(
								arm_info->binding_name,
								arm_info->payload_type,
								binding_addr,
								statement.arms[index]->span
							);
						}
						EmitStatement(*statement.arms[index]);
						PopScope();
						if (!IsTerminated(m_builder.get()))
						{
							has_live_arm = true;
							LLVM().LLVMBuildBr(m_builder.get(), end_block);
						}
						if (next_block == nullptr)
							break;
						LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), next_block);
					}
					if (!IsTerminated(m_builder.get()))
						LLVM().LLVMBuildUnreachable(m_builder.get());
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
					if (!has_live_arm)
						LLVM().LLVMBuildUnreachable(m_builder.get());
					return;
				}
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"match.end"
				);
				bool has_live_arm = false;
				for (std::size_t index = 0; index < statement.arms.size(); ++index)
				{
					LLVMBasicBlockRef arm_block = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(),
						m_current_function,
						"match.arm"
					);
					const Expr*       pattern    = index < statement.patterns.size()
					                                 ? statement.patterns[index].get()
					                                 : nullptr;
					LLVMBasicBlockRef next_block = nullptr;
					if (pattern == nullptr)
						LLVM().LLVMBuildBr(m_builder.get(), arm_block);
					else
					{
						next_block = LLVM().LLVMAppendBasicBlockInContext(
							m_context.get(),
							m_current_function,
							"match.next"
						);
						LLVMValueRef condition = nullptr;
						if (pattern->kind == Expr::Kind::Range && pattern->first && pattern->second)
						{
							LLVMValueRef lower    = EmitConstant(*pattern->first, subject.type);
							LLVMValueRef upper    = EmitConstant(*pattern->second, subject.type);
							LLVMValueRef at_least = LLVM().LLVMBuildICmp(
								m_builder.get(),
								subject.type.is_signed ? LLVMIntSGE : LLVMIntUGE,
								subject.value,
								lower,
								"match.lower"
							);
							LLVMValueRef below = LLVM().LLVMBuildICmp(
								m_builder.get(),
								pattern->text == ".."
									? (subject.type.is_signed ? LLVMIntSLT : LLVMIntULT)
									: (subject.type.is_signed ? LLVMIntSLE : LLVMIntULE),
								subject.value,
								upper,
								"match.upper"
							);
							condition =
								LLVM()
									.LLVMBuildAnd(m_builder.get(), at_least, below, "match.range");
						}
						else
							condition = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntEQ,
								subject.value,
								EmitConstant(*pattern, subject.type),
								"match.equal"
							);
						LLVM().LLVMBuildCondBr(m_builder.get(), condition, arm_block, next_block);
					}

					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), arm_block);
					EmitStatement(*statement.arms[index]);
					if (!IsTerminated(m_builder.get()))
					{
						has_live_arm = true;
						LLVM().LLVMBuildBr(m_builder.get(), end_block);
					}
					if (next_block == nullptr)
						break;
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), next_block);
				}
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildUnreachable(m_builder.get());
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
				if (!has_live_arm)
					LLVM().LLVMBuildUnreachable(m_builder.get());
			}

			Value EmitExpression(const Expr& expression)
			{
				const ExpressionInfo* info = m_semantics.Get(&expression);
				Value                 result;
				result.type = info ? info->type : Type::Error();
				switch (expression.kind)
				{
					case Expr::Kind::Integer:
						{
							const std::uint64_t value =
								info && info->interval.known
										&& info->interval.lower == info->interval.upper
									? info->interval.lower
									: expression.integer_value;
							result.value =
								LLVM().LLVMConstInt(LowerType(result.type), value, false);
							break;
						}
					case Expr::Kind::Float:
						result.value = EmitFloatConstant(expression, result.type);
						break;
					case Expr::Kind::Bool:
						result.value = LLVM().LLVMConstInt(
							LLVM().LLVMInt1TypeInContext(m_context.get()),
							expression.bool_value ? 1 : 0,
							false
						);
						break;
					case Expr::Kind::Null:
						result.value = LLVM().LLVMConstNull(
							LLVM().LLVMPointerTypeInContext(m_context.get(), 0)
						);
						break;
					case Expr::Kind::ByteCharacter:
						{
							std::vector<std::uint8_t> bytes =
								DecodeByteLiteral(expression.text).bytes;
							result.value = LLVM().LLVMConstInt(
								LowerType(result.type),
								bytes.empty() ? 0 : bytes.front(),
								false
							);
							break;
						}
					case Expr::Kind::ByteString:
					case Expr::Kind::String: return EmitString(expression, result.type);
					case Expr::Kind::Name: return EmitName(expression, result.type);
					case Expr::Kind::EnumShorthand:
					case Expr::Kind::Member: return EmitMember(expression, result.type);
					case Expr::Kind::Unary:
						{
							if (expression.text == "-" && expression.first
							    && expression.first->kind == Expr::Kind::Integer
							    && result.type.IsConcreteInteger())
							{
								LLVMValueRef positive = LLVM().LLVMConstInt(
									LowerType(result.type),
									expression.first->integer_value,
									false
								);
								result.value = LLVM().LLVMConstNeg(positive);
								break;
							}
							if (expression.text == "&")
							{
								result.value = EmitAddress(*expression.first);
								break;
							}
							if (expression.text == "*")
							{
								Value pointer  = EmitExpression(*expression.first);
								result.address = pointer.value;
								result.value   = LLVM().LLVMBuildLoad2(
                                    m_builder.get(),
                                    LowerType(result.type),
                                    result.address,
                                    "deref"
                                );
								break;
							}
							Value operand = EmitExpression(*expression.first);
							if (expression.text == "!")
								result.value =
									LLVM().LLVMBuildNot(m_builder.get(), operand.value, "not");
							else if (expression.text == "~")
								result.value =
									LLVM().LLVMBuildNot(m_builder.get(), operand.value, "bitnot");
							else if (expression.text == "-")
								result.value = result.type.IsConcreteFloat()
								                 ? LLVM().LLVMBuildFNeg(
													   m_builder.get(),
													   operand.value,
													   "fneg"
												   )
								                 : MarkNoWrap(
													   LLVM().LLVMBuildNeg(
														   m_builder.get(),
														   operand.value,
														   "neg"
													   ),
													   result.type
												   );
							else
								result.value = operand.value;
							break;
						}
					case Expr::Kind::Binary: return EmitBinary(expression, result.type);
					case Expr::Kind::Conditional: return EmitConditional(expression, result.type);
					case Expr::Kind::Call: return EmitCall(expression, result.type);
					case Expr::Kind::Index:
						{
							if (expression.first->kind == Expr::Kind::Member
							    && expression.first->text == "bits" && expression.first->first)
							{
								const ExpressionInfo* bits_base =
									m_semantics.Get(expression.first->first.get());
								if (bits_base && bits_base->type.IsConcreteInteger())
									return EmitBits(expression, result.type);
							}
							if (expression.second && expression.second->kind == Expr::Kind::Range
							    && expression.second->first && expression.second->second)
							{
								Value       sequence  = EmitExpression(*expression.first);
								Value       start_val = EmitExpression(*expression.second->first);
								Value       end_val   = EmitExpression(*expression.second->second);
								LLVMTypeRef usize_type =
									LLVM().LLVMInt64TypeInContext(m_context.get());
								auto to_usize = [&](LLVMValueRef v, const char* name)
								{
									if (v
									    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(v))
									           == LLVMIntegerTypeKind
									    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(v)) != 64)
										return LLVM().LLVMBuildIntCast2(
											m_builder.get(),
											v,
											usize_type,
											false,
											name
										);
									return v;
								};
								LLVMValueRef start_i64 =
									to_usize(start_val.value, "subslice.start");
								LLVMValueRef end_i64  = to_usize(end_val.value, "subslice.end");
								LLVMValueRef base_ptr = SequencePointer(sequence);
								LLVMValueRef sub_ptr  = LLVM().LLVMBuildGEP2(
                                    m_builder.get(),
                                    LowerType(*result.type.element),
                                    base_ptr,
                                    &start_i64,
                                    1,
                                    "subslice.ptr"
                                );
								LLVMValueRef sub_len = LLVM().LLVMBuildSub(
									m_builder.get(),
									end_i64,
									start_i64,
									"subslice.len"
								);
								LLVM().LLVMSetNUW(sub_len, 1);
								result.value = PackSlice(sub_ptr, sub_len);
								break;
							}
							result.address = EmitAddress(expression);
							if (result.type.kind == Type::Kind::Array)
								result.length = LLVM().LLVMConstInt(
									LLVM().LLVMInt64TypeInContext(m_context.get()),
									result.type.array_length,
									false
								);
							else
								result.value = LLVM().LLVMBuildLoad2(
									m_builder.get(),
									LowerType(result.type),
									result.address,
									"index.value"
								);
							break;
						}
					case Expr::Kind::Range: break;
					case Expr::Kind::Lut:
						result.value = EmitConstant(expression, result.type);
						break;
					case Expr::Kind::Sizeof:
					case Expr::Kind::Alignof:
						result.value = LLVM().LLVMConstInt(
							LowerType(result.type),
							info && info->interval.known ? info->interval.lower : 0,
							false
						);
						break;
					case Expr::Kind::Old:
					case Expr::Kind::Forall: break;
					case Expr::Kind::CompoundLiteral:
						return EmitCompoundLiteral(expression, result.type);
				}
				return result;
			}

			Value EmitName(const Expr& expression, const Type& type)
			{
				Value result;
				result.type        = type;
				const Local* local = LookupLocal(expression.text);
				if (local)
				{
					result.address = local->address;
					if (type.kind == Type::Kind::Slice)
					{
						if (local->pointer)
						{
							result.value  = local->pointer;
							result.length = local->length;
						}
						else if (local->address)
						{
							result.value = LLVM().LLVMBuildLoad2(
								m_builder.get(),
								SliceStructType(),
								local->address,
								expression.text.c_str()
							);
						}
					}
					else if (type.kind == Type::Kind::Array)
					{
						result.length = LLVM().LLVMConstInt(
							LLVM().LLVMInt64TypeInContext(m_context.get()),
							type.array_length,
							false
						);
					}
					else if (type.kind == Type::Kind::DynamicArray)
					{
						result.address = local->pointer;
						result.length  = local->length;
					}
					else if (local->address)
					{
						result.value = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							LowerType(type),
							local->address,
							expression.text.c_str()
						);
					}
					return result;
				}
				const auto global = m_globals.find(expression.text);
				if (global != m_globals.end())
				{
					result.address = global->second;
					if (type.kind == Type::Kind::Array)
						result.length = LLVM().LLVMConstInt(
							LLVM().LLVMInt64TypeInContext(m_context.get()),
							type.array_length,
							false
						);
					else
						result.value = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							LowerType(type),
							result.address,
							expression.text.c_str()
						);
				}
				return result;
			}

			Value EmitUnionConstruction(
				const UnionSymbol& tagged,
				std::uint32_t      tag,
				const Expr*        payload_expr
			)
			{
				Value result;
				result.type             = tagged.type;
				LLVMTypeRef  union_type = LowerType(tagged.type);
				LLVMValueRef storage    = CreateAlloca(tagged.type, "union.init");
				LLVM().LLVMBuildStore(m_builder.get(), LLVM().LLVMConstNull(union_type), storage);
				LLVMValueRef tag_ptr = LLVM().LLVMBuildStructGEP2(
					m_builder.get(),
					union_type,
					storage,
					0,
					"union.tag.ptr"
				);
				LLVMTypeRef tag_type =
					LLVM().LLVMIntTypeInContext(m_context.get(), tagged.tag_bit_width);
				LLVM().LLVMBuildStore(
					m_builder.get(),
					LLVM().LLVMConstInt(tag_type, tag, false),
					tag_ptr
				);
				if (payload_expr && tag < tagged.variants.size()
				    && tagged.variants[tag].type.kind != Type::Kind::Void)
				{
					Value        payload = EmitExpression(*payload_expr);
					LLVMValueRef val =
						MaterializeValue(payload, tagged.variants[tag].type, payload_expr->span);
					if (val)
					{
						LLVMValueRef payload_ptr = LLVM().LLVMBuildStructGEP2(
							m_builder.get(),
							union_type,
							storage,
							1,
							"union.payload.ptr"
						);
						LLVM().LLVMBuildStore(m_builder.get(), val, payload_ptr);
					}
				}
				result.address = storage;
				result.value   = LLVM().LLVMBuildLoad2(
                    m_builder.get(),
                    union_type,
                    storage,
                    "union.value"
                );
				return result;
			}

			Value EmitMember(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				if (const auto rg = m_semantics.resolved_globals.find(&expression);
				    rg != m_semantics.resolved_globals.end())
				{
					const auto global = m_globals.find(rg->second);
					if (global != m_globals.end())
					{
						result.address = global->second;
						if (type.kind != Type::Kind::Array)
							result.value = LLVM().LLVMBuildLoad2(
								m_builder.get(),
								LowerType(type),
								global->second,
								"global.value"
							);
						return result;
					}
				}
				const ExpressionInfo* info = m_semantics.Get(&expression);
				if (type.kind == Type::Kind::Union && info && info->interval.known)
				{
					const auto union_it = m_semantics.unions.find(type.name);
					if (union_it != m_semantics.unions.end())
						return EmitUnionConstruction(
							union_it->second,
							static_cast<std::uint32_t>(info->interval.lower),
							nullptr
						);
				}
				if ((type.kind == Type::Kind::Enum || type.IsConcreteInteger()) && info
				    && expression.text != "len" && expression.text != "bits")
				{
					if (info->signed_constant.known && info->signed_constant.value < 0)
					{
						result.value = LLVM().LLVMConstInt(
							LowerType(type),
							static_cast<std::uint64_t>(info->signed_constant.value),
							true
						);
						return result;
					}
					if (info->interval.known)
					{
						result.value =
							LLVM().LLVMConstInt(LowerType(type), info->interval.lower, false);
						return result;
					}
				}
				const ExpressionInfo* member_base_info =
					expression.first ? m_semantics.Get(expression.first.get()) : nullptr;
				if (expression.text == "len" && member_base_info
				    && member_base_info->type.IsSequence())
				{
					Value sequence = EmitExpression(*expression.first);
					result.value   = SequenceLength(sequence);
					return result;
				}
				if (expression.text == "bits" && member_base_info
				    && member_base_info->type.IsConcreteInteger())
					return EmitExpression(*expression.first);
				if (expression.first)
				{
					const ExpressionInfo* base_info = m_semantics.Get(expression.first.get());
					if (base_info && base_info->type.kind == Type::Kind::Struct)
					{
						const auto struct_it = m_semantics.structs.find(base_info->type.name);
						if (struct_it != m_semantics.structs.end())
						{
							const auto field_it =
								struct_it->second.field_indices.find(expression.text);
							if (field_it != struct_it->second.field_indices.end())
							{
								if (base_info->is_lvalue)
								{
									result.address = EmitAddress(expression);
									if (result.address)
									{
										if (type.kind == Type::Kind::Array)
											result.length = LLVM().LLVMConstInt(
												LLVM().LLVMInt64TypeInContext(m_context.get()),
												type.array_length,
												false
											);
										else
											result.value = LLVM().LLVMBuildLoad2(
												m_builder.get(),
												LowerType(type),
												result.address,
												("field." + expression.text).c_str()
											);
									}
									return result;
								}
								Value base_value = EmitExpression(*expression.first);
								LLVMValueRef agg = MaterializeValue(
									base_value,
									base_info->type,
									expression.first->span
								);
								if (agg)
								{
									result.value = LLVM().LLVMBuildExtractValue(
										m_builder.get(),
										agg,
										field_it->second,
										("extract." + expression.text).c_str()
									);
									if (type.kind == Type::Kind::Array)
										result.length = LLVM().LLVMConstInt(
											LLVM().LLVMInt64TypeInContext(m_context.get()),
											type.array_length,
											false
										);
								}
								return result;
							}
						}
					}
				}
				return result;
			}

			Value EmitCompoundLiteral(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				if (type.kind == Type::Kind::Union)
				{
					const auto            union_it = m_semantics.unions.find(type.name);
					const ExpressionInfo* info     = m_semantics.Get(&expression);
					if (union_it != m_semantics.unions.end() && info && info->interval.known
					    && expression.initializers.size() == 1)
						return EmitUnionConstruction(
							union_it->second,
							static_cast<std::uint32_t>(info->interval.lower),
							expression.initializers[0].value.get()
						);
					return result;
				}
				if (type.kind == Type::Kind::Struct)
				{
					const auto struct_it = m_semantics.structs.find(type.name);
					if (struct_it == m_semantics.structs.end())
						return result;
					const StructSymbol&      structure = struct_it->second;
					std::vector<const Expr*> field_exprs(structure.fields.size(), nullptr);
					for (std::size_t index = 0; index < expression.initializers.size(); ++index)
					{
						const Expr::InitializerItem& item        = expression.initializers[index];
						std::size_t                  field_index = index;
						if (!item.field_name.empty())
						{
							const auto it = structure.field_indices.find(item.field_name);
							if (it == structure.field_indices.end())
								continue;
							field_index = it->second;
						}
						if (field_index < field_exprs.size())
							field_exprs[field_index] = item.value.get();
					}
					LLVMValueRef aggregate = LLVM().LLVMGetUndef(LowerType(type));
					for (std::size_t index = 0; index < structure.fields.size(); ++index)
					{
						if (!field_exprs[index])
							continue;
						Value        field_val = EmitExpression(*field_exprs[index]);
						LLVMValueRef materialized = MaterializeValue(
							field_val,
							structure.fields[index].type,
							field_exprs[index]->span
						);
						if (!materialized)
							continue;
						aggregate = LLVM().LLVMBuildInsertValue(
							m_builder.get(),
							aggregate,
							materialized,
							static_cast<unsigned>(index),
							"struct.init"
						);
					}
					result.value = aggregate;
					return result;
				}
				if (type.kind == Type::Kind::Array && type.element)
				{
					LLVMValueRef aggregate = LLVM().LLVMGetUndef(LowerType(type));
					for (std::size_t index = 0; index < expression.initializers.size(); ++index)
					{
						const Expr::InitializerItem& item = expression.initializers[index];
						if (!item.value)
							continue;
						Value        elem_val = EmitExpression(*item.value);
						LLVMValueRef materialized =
							MaterializeValue(elem_val, *type.element, item.value->span);
						if (!materialized)
							continue;
						aggregate = LLVM().LLVMBuildInsertValue(
							m_builder.get(),
							aggregate,
							materialized,
							static_cast<unsigned>(index),
							"array.init"
						);
					}
					result.value  = aggregate;
					result.length = LLVM().LLVMConstInt(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						type.array_length,
						false
					);
					return result;
				}
				return result;
			}

			Value EmitString(const Expr& expression, const Type& type)
			{
				const std::vector<std::uint8_t> bytes = DecodeByteLiteral(expression.text).bytes;
				LLVMTypeRef               byte_type = LLVM().LLVMInt8TypeInContext(m_context.get());
				std::vector<LLVMValueRef> values;
				values.reserve(bytes.size());
				for (std::uint8_t byte: bytes)
					values.push_back(LLVM().LLVMConstInt(byte_type, byte, false));
				LLVMTypeRef  array_type = LLVM().LLVMArrayType2(byte_type, values.size());
				LLVMValueRef initializer =
					LLVM().LLVMConstArray2(byte_type, values.data(), values.size());
				const std::string name = ".rhenium.bytes." + std::to_string(m_string_counter++);
				LLVMValueRef      global =
					LLVM().LLVMAddGlobal(m_module.get(), array_type, name.c_str());
				LLVM().LLVMSetInitializer(global, initializer);
				LLVM().LLVMSetGlobalConstant(global, 1);
				LLVM().LLVMSetLinkage(global, LLVMPrivateLinkage);
				LLVM().LLVMSetUnnamedAddress(global, LLVMGlobalUnnamedAddr);
				Value result;
				result.type    = type;
				result.address = global;
				result.length  = LLVM().LLVMConstInt(
                    LLVM().LLVMInt64TypeInContext(m_context.get()),
                    values.size(),
                    false
                );
				return result;
			}

			Value EmitBinary(const Expr& expression, const Type& type)
			{
				if (expression.text == "&&" || expression.text == "||")
					return EmitShortCircuit(expression);
				Value left  = EmitExpression(*expression.first);
				Value right = EmitExpression(*expression.second);
				Value result;
				result.type = type;
				if (left.type.IsConcreteFloat())
				{
					result.value =
						EmitFloatingOperation(expression.text, left.value, right.value, "floating");
					return result;
				}
				if (expression.text == "==")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntEQ,
						left.value,
						right.value,
						"eq"
					);
				else if (expression.text == "!=")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntNE,
						left.value,
						right.value,
						"ne"
					);
				else if (expression.text == "<")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSLT : LLVMIntULT,
						left.value,
						right.value,
						"lt"
					);
				else if (expression.text == "<=")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSLE : LLVMIntULE,
						left.value,
						right.value,
						"le"
					);
				else if (expression.text == ">")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSGT : LLVMIntUGT,
						left.value,
						right.value,
						"gt"
					);
				else if (expression.text == ">=")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSGE : LLVMIntUGE,
						left.value,
						right.value,
						"ge"
					);
				else
					result.value = EmitIntegerOperation(
						expression.text,
						left.value,
						right.value,
						left.type,
						"binary"
					);
				return result;
			}

			LLVMValueRef EmitFloatingOperation(
				const std::string& operation,
				LLVMValueRef       left,
				LLVMValueRef       right,
				const char*        name
			)
			{
				if (operation == "+")
					return LLVM().LLVMBuildFAdd(m_builder.get(), left, right, name);
				if (operation == "-")
					return LLVM().LLVMBuildFSub(m_builder.get(), left, right, name);
				if (operation == "*")
					return LLVM().LLVMBuildFMul(m_builder.get(), left, right, name);
				if (operation == "/")
					return LLVM().LLVMBuildFDiv(m_builder.get(), left, right, name);
				LLVMRealPredicate predicate;
				if (operation == "==")
					predicate = LLVMRealOEQ;
				else if (operation == "!=")
					predicate = LLVMRealUNE;
				else if (operation == "<")
					predicate = LLVMRealOLT;
				else if (operation == "<=")
					predicate = LLVMRealOLE;
				else if (operation == ">")
					predicate = LLVMRealOGT;
				else if (operation == ">=")
					predicate = LLVMRealOGE;
				else
					return nullptr;
				return LLVM().LLVMBuildFCmp(m_builder.get(), predicate, left, right, name);
			}

			LLVMValueRef MarkNoWrap(LLVMValueRef instruction, const Type& type)
			{
				// LLVM's builder may fold constant arithmetic immediately. No-wrap
				// flags belong to instructions, never to the resulting ConstantInt.
				if (instruction && LLVM().LLVMIsAInstruction(instruction) && m_wrapping_depth == 0)
				{
					if (type.is_signed)
						LLVM().LLVMSetNSW(instruction, 1);
					else
						LLVM().LLVMSetNUW(instruction, 1);
				}
				return instruction;
			}

			LLVMValueRef EmitGuardedSignedDivision(
				bool         is_remainder,
				LLVMValueRef left,
				LLVMValueRef right,
				const Type&  type,
				const char*  name
			)
			{
				LLVMTypeRef  integer_type = LowerType(type);
				LLVMValueRef minus_one =
					LLVM().LLVMConstInt(integer_type, ~std::uint64_t{0}, true);
				LLVMValueRef is_neg_one = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntEQ,
					right,
					minus_one,
					is_remainder ? "srem.is_neg_one" : "sdiv.is_neg_one"
				);
				LLVMBasicBlockRef neg_one_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					is_remainder ? "srem.neg_one" : "sdiv.neg_one"
				);
				LLVMBasicBlockRef regular_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					is_remainder ? "srem.regular" : "sdiv.regular"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					is_remainder ? "srem.end" : "sdiv.end"
				);
				LLVM().LLVMBuildCondBr(m_builder.get(), is_neg_one, neg_one_block, regular_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), neg_one_block);
				LLVMValueRef special = is_remainder
				                         ? LLVM().LLVMConstNull(integer_type)
				                         : LLVM().LLVMBuildNeg(m_builder.get(), left, "sdiv.neg");
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), regular_block);
				LLVMValueRef regular =
					is_remainder
						? LLVM().LLVMBuildSRem(m_builder.get(), left, right, "srem.value")
						: LLVM().LLVMBuildSDiv(m_builder.get(), left, right, "sdiv.value");
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef      phi      = LLVM().LLVMBuildPhi(m_builder.get(), integer_type, name);
				LLVMValueRef      values[] = {special, regular};
				LLVMBasicBlockRef blocks[] = {neg_one_block, regular_block};
				LLVM().LLVMAddIncoming(phi, values, blocks, 2);
				return phi;
			}

			LLVMValueRef EmitIntegerOperation(
				const std::string& operation,
				LLVMValueRef       left,
				LLVMValueRef       right,
				const Type&        type,
				const char*        name
			)
			{
				if (operation == "+")
					return MarkNoWrap(
						LLVM().LLVMBuildAdd(m_builder.get(), left, right, name),
						type
					);
				if (operation == "-")
					return MarkNoWrap(
						LLVM().LLVMBuildSub(m_builder.get(), left, right, name),
						type
					);
				if (operation == "*")
					return MarkNoWrap(
						LLVM().LLVMBuildMul(m_builder.get(), left, right, name),
						type
					);
				if (operation == "/")
				{
					if (!type.is_signed)
						return LLVM().LLVMBuildUDiv(m_builder.get(), left, right, name);
					if (m_wrapping_depth == 0)
						return LLVM().LLVMBuildSDiv(m_builder.get(), left, right, name);
					return EmitGuardedSignedDivision(false, left, right, type, name);
				}
				if (operation == "%")
				{
					if (!type.is_signed)
						return LLVM().LLVMBuildURem(m_builder.get(), left, right, name);
					return EmitGuardedSignedDivision(true, left, right, type, name);
				}
				if (operation == "&")
					return LLVM().LLVMBuildAnd(m_builder.get(), left, right, name);
				if (operation == "|")
					return LLVM().LLVMBuildOr(m_builder.get(), left, right, name);
				if (operation == "^")
					return LLVM().LLVMBuildXor(m_builder.get(), left, right, name);
				if (operation == "<<")
				{
					if (LLVM().LLVMTypeOf(right) != LowerType(type))
						right = LLVM().LLVMBuildIntCast2(
							m_builder.get(),
							right,
							LowerType(type),
							false,
							"shift.amount"
						);
					return MarkNoWrap(
						LLVM().LLVMBuildShl(m_builder.get(), left, right, name),
						type
					);
				}
				if (operation == ">>")
				{
					if (LLVM().LLVMTypeOf(right) != LowerType(type))
						right = LLVM().LLVMBuildIntCast2(
							m_builder.get(),
							right,
							LowerType(type),
							false,
							"shift.amount"
						);
					return type.is_signed
					         ? LLVM().LLVMBuildAShr(m_builder.get(), left, right, name)
					         : LLVM().LLVMBuildLShr(m_builder.get(), left, right, name);
				}
				return nullptr;
			}

			Value EmitShortCircuit(const Expr& expression)
			{
				Value             left      = EmitExpression(*expression.first);
				LLVMBasicBlockRef origin    = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVMBasicBlockRef rhs_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"logic.rhs"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"logic.end"
				);
				const bool is_and = expression.text == "&&";
				if (is_and)
					LLVM().LLVMBuildCondBr(m_builder.get(), left.value, rhs_block, merge_block);
				else
					LLVM().LLVMBuildCondBr(m_builder.get(), left.value, merge_block, rhs_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), rhs_block);
				Value             right   = EmitExpression(*expression.second);
				LLVMBasicBlockRef rhs_end = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef phi = LLVM().LLVMBuildPhi(
					m_builder.get(),
					LLVM().LLVMInt1TypeInContext(m_context.get()),
					"logic"
				);
				LLVMValueRef shortcut = LLVM().LLVMConstInt(
					LLVM().LLVMInt1TypeInContext(m_context.get()),
					is_and ? 0 : 1,
					false
				);
				LLVMValueRef      values[] = {shortcut, right.value};
				LLVMBasicBlockRef blocks[] = {origin, rhs_end};
				LLVM().LLVMAddIncoming(phi, values, blocks, 2);
				return Value{Type::Bool(), phi, nullptr, nullptr};
			}

			Value EmitConditional(const Expr& expression, const Type& type)
			{
				if (const ExpressionInfo* cond_info = m_semantics.Get(expression.first.get());
				    cond_info && cond_info->comptime_bool.has_value())
				{
					return EmitExpression(
						*cond_info->comptime_bool ? *expression.second : *expression.third
					);
				}
				Value             condition  = EmitExpression(*expression.first);
				LLVMBasicBlockRef then_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.then"
				);
				LLVMBasicBlockRef else_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.else"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.end"
				);
				LLVM().LLVMBuildCondBr(m_builder.get(), condition.value, then_block, else_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), then_block);
				Value             then_value = EmitExpression(*expression.second);
				LLVMValueRef      then_val =
					MaterializeValue(then_value, type, expression.second->span);
				LLVMBasicBlockRef then_end = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), else_block);
				Value             else_value = EmitExpression(*expression.third);
				LLVMValueRef      else_val =
					MaterializeValue(else_value, type, expression.third->span);
				LLVMBasicBlockRef else_end = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef      phi      = LLVM().LLVMBuildPhi(m_builder.get(), LowerType(type), "select");
				LLVMValueRef      values[] = {then_val, else_val};
				LLVMBasicBlockRef blocks[] = {then_end, else_end};
				LLVM().LLVMAddIncoming(phi, values, blocks, 2);
				return Value{type, phi, nullptr, nullptr};
			}

			Value EmitCall(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				const auto resolved_call = m_semantics.resolved_calls.find(&expression);
				if (type.kind == Type::Kind::Union && expression.arguments.size() == 1
				    && resolved_call == m_semantics.resolved_calls.end() && expression.first
				    && (expression.first->kind == Expr::Kind::EnumShorthand
				        || expression.first->kind == Expr::Kind::Member))
				{
					const auto            union_it = m_semantics.unions.find(type.name);
					const ExpressionInfo* info     = m_semantics.Get(&expression);
					if (union_it != m_semantics.unions.end() && info && info->interval.known)
						return EmitUnionConstruction(
							union_it->second,
							static_cast<std::uint32_t>(info->interval.lower),
							expression.arguments[0].get()
						);
					return result;
				}
				const std::string name = resolved_call != m_semantics.resolved_calls.end()
				                           ? resolved_call->second
				                           : expression.first->text;
				if (resolved_call == m_semantics.resolved_calls.end() && IsHostedIOFunction(name))
					return EmitHostedIOCall(expression, type);
				if (m_semantics.functions.count(name) == 0)
				{
					auto emit_bswap = [&](LLVMValueRef val, std::uint32_t bits) -> LLVMValueRef
					{
						LLVMTypeRef       ity = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						const std::string iname = "llvm.bswap.i" + std::to_string(bits);
						LLVMTypeRef       ptys[1] = {ity};
						LLVMTypeRef       fty     = LLVM().LLVMFunctionType(ity, ptys, 1, 0);
						LLVMValueRef      fn =
							LLVM().LLVMGetNamedFunction(m_module.get(), iname.c_str());
						if (!fn)
							fn = LLVM().LLVMAddFunction(m_module.get(), iname.c_str(), fty);
						LLVMValueRef args[1] = {val};
						return LLVM().LLVMBuildCall2(m_builder.get(), fty, fn, args, 1, "bswap");
					};
					auto emit_bit_count = [&](const std::string& intr, LLVMValueRef val,
					                          std::uint32_t bits) -> LLVMValueRef
					{
						LLVMTypeRef       ity     = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMTypeRef       i1ty    = LLVM().LLVMInt1TypeInContext(m_context.get());
						const std::string iname   = "llvm." + intr + ".i" + std::to_string(bits);
						LLVMTypeRef       ptys[2] = {ity, i1ty};
						LLVMTypeRef       fty     = LLVM().LLVMFunctionType(ity, ptys, 2, 0);
						LLVMValueRef      fn =
							LLVM().LLVMGetNamedFunction(m_module.get(), iname.c_str());
						if (!fn)
							fn = LLVM().LLVMAddFunction(m_module.get(), iname.c_str(), fty);
						LLVMValueRef args[2] = {val, LLVM().LLVMConstInt(i1ty, 0, false)};
						LLVMValueRef cnt =
							LLVM().LLVMBuildCall2(m_builder.get(), fty, fn, args, 2, intr.c_str());
						if (bits != 32)
							cnt = LLVM().LLVMBuildTrunc(
								m_builder.get(),
								cnt,
								LLVM().LLVMIntTypeInContext(m_context.get(), 32),
								"bitcnt.u32"
							);
						return cnt;
					};
					auto to_i64_index = [&](const Value& idx_val) -> LLVMValueRef
					{
						LLVMTypeRef i64ty = LLVM().LLVMInt64TypeInContext(m_context.get());
						if (LLVM().LLVMTypeOf(idx_val.value) == i64ty)
							return idx_val.value;
						return LLVM().LLVMBuildIntCast2(
							m_builder.get(),
							idx_val.value,
							i64ty,
							idx_val.type.is_signed,
							"wide.idx"
						);
					};

					if ((name == "load_le32" || name == "load_le64")
					    && expression.arguments.size() == 2)
					{
						const std::uint32_t bits = name == "load_le64" ? 64 : 32;
						Value               seq  = EmitExpression(*expression.arguments[0]);
						Value               off  = EmitExpression(*expression.arguments[1]);
						LLVMValueRef        base = SequencePointer(seq);
						LLVMValueRef        idx  = to_i64_index(off);
						LLVMTypeRef         i8ty = LLVM().LLVMInt8TypeInContext(m_context.get());
						LLVMValueRef        gep  = LLVM().LLVMBuildGEP2(
                            m_builder.get(),
                            i8ty,
                            base,
                            &idx,
                            1,
                            "load.le.ptr"
                        );
						LLVMTypeRef  ity = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMValueRef ld =
							LLVM().LLVMBuildLoad2(m_builder.get(), ity, gep, "load.le");
						LLVM().LLVMSetAlignment(ld, 1);
						if (LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
							ld = emit_bswap(ld, bits);
						result.value = ld;
						return result;
					}
					if ((name == "store_le32" || name == "store_le64")
					    && expression.arguments.size() == 3)
					{
						const std::uint32_t bits = name == "store_le64" ? 64 : 32;
						Value               seq  = EmitExpression(*expression.arguments[0]);
						Value               off  = EmitExpression(*expression.arguments[1]);
						Value               val  = EmitExpression(*expression.arguments[2]);
						LLVMValueRef        base = SequencePointer(seq);
						LLVMValueRef        idx  = to_i64_index(off);
						LLVMTypeRef         i8ty = LLVM().LLVMInt8TypeInContext(m_context.get());
						LLVMValueRef        gep  = LLVM().LLVMBuildGEP2(
                            m_builder.get(),
                            i8ty,
                            base,
                            &idx,
                            1,
                            "store.le.ptr"
                        );
						LLVMValueRef stored_val = val.value;
						if (LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
							stored_val = emit_bswap(stored_val, bits);
						LLVMValueRef st = LLVM().LLVMBuildStore(m_builder.get(), stored_val, gep);
						LLVM().LLVMSetAlignment(st, 1);
						return result;
					}
					if (name == "simd_mismatch_u8x16" && expression.arguments.size() == 4)
					{
						Value        a_seq = EmitExpression(*expression.arguments[0]);
						Value        a_off = EmitExpression(*expression.arguments[1]);
						Value        b_seq = EmitExpression(*expression.arguments[2]);
						Value        b_off = EmitExpression(*expression.arguments[3]);
						LLVMTypeRef  i8ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
						LLVMTypeRef  v16i8 = LLVM().LLVMVectorType(i8ty, 16);
						LLVMValueRef a_idx = to_i64_index(a_off);
						LLVMValueRef b_idx = to_i64_index(b_off);
						LLVMValueRef a_ptr = LLVM().LLVMBuildGEP2(
							m_builder.get(),
							i8ty,
							SequencePointer(a_seq),
							&a_idx,
							1,
							"simd.a.ptr"
						);
						LLVMValueRef b_ptr = LLVM().LLVMBuildGEP2(
							m_builder.get(),
							i8ty,
							SequencePointer(b_seq),
							&b_idx,
							1,
							"simd.b.ptr"
						);
						LLVMValueRef va =
							LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, a_ptr, "simd.va");
						LLVM().LLVMSetAlignment(va, 1);
						LLVMValueRef vb =
							LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, b_ptr, "simd.vb");
						LLVM().LLVMSetAlignment(vb, 1);
						LLVMValueRef neq =
							LLVM().LLVMBuildICmp(m_builder.get(), LLVMIntNE, va, vb, "simd.neq");
						LLVMTypeRef  i16ty = LLVM().LLVMIntTypeInContext(m_context.get(), 16);
						LLVMValueRef mask =
							LLVM().LLVMBuildBitCast(m_builder.get(), neq, i16ty, "simd.mask");
						LLVMTypeRef  i1ty    = LLVM().LLVMInt1TypeInContext(m_context.get());
						LLVMTypeRef  ptys[2] = {i16ty, i1ty};
						LLVMTypeRef  fty     = LLVM().LLVMFunctionType(i16ty, ptys, 2, 0);
						const bool   is_big_endian =
							m_target_data
							&& LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian;
						const char*  intrinsic_name =
							is_big_endian ? "llvm.ctlz.i16" : "llvm.cttz.i16";
						LLVMValueRef fn =
							LLVM().LLVMGetNamedFunction(m_module.get(), intrinsic_name);
						if (!fn)
							fn = LLVM().LLVMAddFunction(m_module.get(), intrinsic_name, fty);
						LLVMValueRef args[2] = {mask, LLVM().LLVMConstInt(i1ty, 0, false)};
						LLVMValueRef cnt16   = LLVM().LLVMBuildCall2(
                            m_builder.get(),
                            fty,
                            fn,
                            args,
                            2,
                            is_big_endian ? "simd.clz16" : "simd.ctz16"
                        );
						result.value = LLVM().LLVMBuildZExt(
							m_builder.get(),
							cnt16,
							LLVM().LLVMIntTypeInContext(m_context.get(), 32),
							"simd.mismatch"
						);
						return result;
					}
					if (name == "cfg" && expression.arguments.size() == 1)
					{
						const ExpressionInfo* info = m_semantics.Get(&expression);
						const bool            val  = info && info->comptime_bool.value_or(false);
						result.value               = LLVM().LLVMConstInt(
                            LLVM().LLVMInt1TypeInContext(m_context.get()),
                            val ? 1 : 0,
                            false
                        );
						return result;
					}
					Value source = EmitExpression(*expression.arguments.front());
					if (name == "ctz32" || name == "ctz64")
					{
						result.value =
							emit_bit_count("cttz", source.value, name == "ctz64" ? 64 : 32);
						return result;
					}
					if (name == "clz32" || name == "clz64")
					{
						result.value =
							emit_bit_count("ctlz", source.value, name == "clz64" ? 64 : 32);
						return result;
					}
					if (name == "bswap32" || name == "bswap64")
					{
						result.value = emit_bswap(source.value, name == "bswap64" ? 64 : 32);
						return result;
					}
					if (name == "bitreverse32")
					{
						LLVMTypeRef  i32ty   = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						LLVMTypeRef  ptys[1] = {i32ty};
						LLVMTypeRef  fty     = LLVM().LLVMFunctionType(i32ty, ptys, 1, 0);
						LLVMValueRef fn =
							LLVM().LLVMGetNamedFunction(m_module.get(), "llvm.bitreverse.i32");
						if (!fn)
							fn = LLVM().LLVMAddFunction(m_module.get(), "llvm.bitreverse.i32", fty);
						LLVMValueRef args[1] = {source.value};
						result.value         = LLVM().LLVMBuildCall2(
                            m_builder.get(),
                            fty,
                            fn,
                            args,
                            1,
                            "bitrev32"
                        );
						return result;
					}
					if (name == "finite")
					{
						LLVMTypeRef  fty  = LowerType(source.type);
						LLVMValueRef diff = LLVM().LLVMBuildFSub(
							m_builder.get(),
							source.value,
							source.value,
							"finite.diff"
						);
						LLVMValueRef zero = LLVM().LLVMConstNull(fty);
						result.value      = LLVM().LLVMBuildFCmp(
                            m_builder.get(),
                            LLVMRealOEQ,
                            diff,
                            zero,
                            "is.finite"
                        );
						return result;
					}
					if (name == "trunc" || name == "floor" || name == "ceil" || name == "round")
					{
						LLVMTypeRef fty = LowerType(source.type);
						const std::string intrinsic_name =
							"llvm." + name + ".f" + std::to_string(source.type.bit_width);
						LLVMTypeRef param_types[1] = {fty};
						LLVMTypeRef fn_type        = LLVM().LLVMFunctionType(fty, param_types, 1, 0);
						LLVMValueRef intrinsic =
							LLVM().LLVMGetNamedFunction(m_module.get(), intrinsic_name.c_str());
						if (!intrinsic)
							intrinsic = LLVM().LLVMAddFunction(
								m_module.get(),
								intrinsic_name.c_str(),
								fn_type
							);
						LLVMValueRef args[1] = {source.value};
						result.value         = LLVM().LLVMBuildCall2(
                            m_builder.get(),
                            fn_type,
                            intrinsic,
                            args,
                            1,
                            name.c_str()
                        );
						return result;
					}
					if (name == "raw_ptr")
					{
						result.value = SequencePointer(source);
						return result;
					}
					if (!type.IsConcreteFloat() && !type.IsConcreteInteger()
					    && type.kind != Type::Kind::Enum && type != Type::Bool())
					{
						source.type = type;
						return source;
					}
					if (type.IsConcreteInteger() && source.type.IsConcreteFloat())
					{
						result.value = type.is_signed ? LLVM().LLVMBuildFPToSI(
															m_builder.get(),
															source.value,
															LowerType(type),
															"float.to.sint"
														)
						                              : LLVM().LLVMBuildFPToUI(
															m_builder.get(),
															source.value,
															LowerType(type),
															"float.to.uint"
														);
						return result;
					}
					if (type.IsConcreteFloat())
					{
						if (source.type.IsConcreteFloat())
							result.value = source.type.bit_width == type.bit_width ? source.value
							             : source.type.bit_width < type.bit_width
							                 ? LLVM().LLVMBuildFPExt(
												   m_builder.get(),
												   source.value,
												   LowerType(type),
												   "float.extend"
											   )
							                 : LLVM().LLVMBuildFPTrunc(
												   m_builder.get(),
												   source.value,
												   LowerType(type),
												   "float.truncate"
											   );
						else
							result.value = source.type.is_signed ? LLVM().LLVMBuildSIToFP(
																	   m_builder.get(),
																	   source.value,
																	   LowerType(type),
																	   "signed.to.float"
																   )
							                                     : LLVM().LLVMBuildUIToFP(
																	   m_builder.get(),
																	   source.value,
																	   LowerType(type),
																	   "unsigned.to.float"
																   );
					}
					else if (type == Type::Bool() && source.type != Type::Bool())
					{
						result.value = LLVM().LLVMBuildICmp(
							m_builder.get(),
							LLVMIntNE,
							source.value,
							LLVM().LLVMConstNull(LowerType(source.type)),
							"to.bool"
						);
					}
					else if (source.type == Type::Bool() && type != Type::Bool())
					{
						result.value = LLVM().LLVMBuildZExt(
							m_builder.get(),
							source.value,
							LowerType(type),
							"from.bool"
						);
					}
					else
					{
						result.value = LLVM().LLVMBuildIntCast2(
							m_builder.get(),
							source.value,
							LowerType(type),
							source.type.is_signed,
							"cast"
						);
					}
					return result;
				}
				const FunctionSymbol&     symbol = m_semantics.functions.at(name);
				// Collect roots of any mutable (`out` or non-const pointer/slice) arguments so
				// a `const Struct` passed by pointer never aliases a mutated argument in the same
				// call (e.g. `copy_step(s, s)` keeps exact value semantics via a temp copy).
				std::vector<const void*> mutated_roots;
				bool                     has_unknown_mutated = false;
				for (std::size_t mi = 0; mi < symbol.parameters.size(); ++mi)
				{
					const ParameterSymbol& mp = symbol.parameters[mi];
					if (mp.out
					    || ((mp.type.kind == Type::Kind::Pointer
					         || mp.type.kind == Type::Kind::Slice)
					        && !mp.type.is_const))
					{
						const void* root = CallArgRootSymbol(expression.arguments[mi].get());
						if (root)
							mutated_roots.push_back(root);
						else
							has_unknown_mutated = true;
					}
				}
				std::vector<LLVMValueRef> arguments;
				for (std::size_t index = 0; index < symbol.parameters.size(); ++index)
				{
					const ParameterSymbol& parameter = symbol.parameters[index];
					if (parameter.out)
					{
						arguments.push_back(EmitAddress(*expression.arguments[index]));
					}
					else if (PassStructByConstPointer(symbol, parameter))
					{
						const Expr&           arg_expr = *expression.arguments[index];
						const ExpressionInfo* arg_info = m_semantics.Get(&arg_expr);
						const void*           arg_root = CallArgRootSymbol(&arg_expr);
						// Check whether `arg_expr` accesses memory through a slice or pointer
						// indirection (which could alias another mutable slice/pointer argument
						// even when their syntactic root symbols differ).
						bool arg_through_view_or_ptr = false;
						{
							const Expr* cur = &arg_expr;
							while (cur)
							{
								if (cur->kind == Expr::Kind::Unary && cur->text == "*")
								{
									arg_through_view_or_ptr = true;
									break;
								}
								if (cur->kind == Expr::Kind::Index && cur->first)
								{
									const ExpressionInfo* base_i = m_semantics.Get(cur->first.get());
									if (base_i
									    && (base_i->type.kind == Type::Kind::Slice
									        || base_i->type.kind == Type::Kind::Pointer))
									{
										arg_through_view_or_ptr = true;
										break;
									}
									cur = cur->first.get();
									continue;
								}
								if (cur->kind == Expr::Kind::Member && cur->first)
								{
									cur = cur->first.get();
									continue;
								}
								break;
							}
						}
						const bool has_any_mutated =
							has_unknown_mutated || !mutated_roots.empty();
						const bool may_alias_mutated =
							has_unknown_mutated
							|| (has_any_mutated && (!arg_root || arg_through_view_or_ptr))
							|| (arg_root
							    && std::find(
									   mutated_roots.begin(),
									   mutated_roots.end(),
									   arg_root
								   ) != mutated_roots.end());
						LLVMValueRef ptr = nullptr;
						if (!may_alias_mutated && arg_info && arg_info->is_lvalue)
							ptr = EmitAddress(arg_expr);
						if (!ptr)
						{
							Value        arg_val = EmitExpression(arg_expr);
							LLVMValueRef val     = MaterializeValue(
                                arg_val,
                                parameter.type,
                                arg_expr.span
                            );
							ptr = CreateAlloca(parameter.type, "const.struct.arg");
							if (val)
								LLVM().LLVMBuildStore(m_builder.get(), val, ptr);
						}
						arguments.push_back(ptr);
					}
					else if (parameter.type.kind == Type::Kind::Slice)
					{
						Value sequence = EmitExpression(*expression.arguments[index]);
						arguments.push_back(SequencePointer(sequence));
						arguments.push_back(SequenceLength(sequence));
					}
					else
					{
						Value arg_val = EmitExpression(*expression.arguments[index]);
						arguments.push_back(MaterializeValue(
							arg_val,
							parameter.type,
							expression.arguments[index]->span
						));
					}
				}
				result.value = LLVM().LLVMBuildCall2(
					m_builder.get(),
					m_function_types.at(name),
					m_functions.at(name),
					arguments.data(),
					arguments.size(),
					type.kind == Type::Kind::Void ? "" : "call"
				);
				if (const char* extension = ExtensionAttribute(symbol.return_type))
					AddCallAttribute(result.value, LLVMAttributeReturnIndex, extension);
				unsigned llvm_index = 0;
				for (const ParameterSymbol& parameter: symbol.parameters)
				{
					if (PassStructByConstPointer(symbol, parameter))
					{
						AddCallAttribute(result.value, llvm_index + 1, "readonly");
						AddCallAttribute(result.value, llvm_index + 1, "nonnull");
					}
					else if (!parameter.out && parameter.type.kind != Type::Kind::Slice)
						if (const char* extension = ExtensionAttribute(parameter.type))
							AddCallAttribute(result.value, llvm_index + 1, extension);
					llvm_index +=
						parameter.type.kind == Type::Kind::Slice && !parameter.out ? 2 : 1;
				}
				return result;
			}

			Value EmitHostedIOCall(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				const HostedIOFunction hosted_function =
					ClassifyHostedIOFunction(expression.first->text);
				Value        sequence = EmitExpression(*expression.arguments.front());
				LLVMValueRef pointer  = SequencePointer(sequence);
				LLVMValueRef length   = SequenceLength(sequence);
				if (!m_host_write)
				{
					LLVMTypeRef parameters[] = {
						LLVM().LLVMIntTypeInContext(m_context.get(), 32),
						LLVM().LLVMPointerTypeInContext(m_context.get(), 0),
						LLVM().LLVMInt64TypeInContext(m_context.get()),
					};
					m_host_write_type = LLVM().LLVMFunctionType(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						parameters,
						3,
						false
					);
					m_host_write =
						LLVM().LLVMAddFunction(m_module.get(), "write", m_host_write_type);
				}
				LLVMValueRef arguments[] = {
					LLVM().LLVMConstInt(
						LLVM().LLVMIntTypeInContext(m_context.get(), 32),
						HostedIOWritesToStderr(hosted_function) ? 2 : 1,
						false
					),
					pointer,
					length,
				};
				LLVMValueRef written = LLVM().LLVMBuildCall2(
					m_builder.get(),
					m_host_write_type,
					m_host_write,
					arguments,
					3,
					type.kind == Type::Kind::Void ? "" : "written"
				);
				if (HostedIOAppendsNewline(hosted_function))
				{
					if (!m_newline)
					{
						LLVMTypeRef  byte_type    = LLVM().LLVMInt8TypeInContext(m_context.get());
						LLVMValueRef newline      = LLVM().LLVMConstInt(byte_type, '\n', false);
						LLVMTypeRef  newline_type = LLVM().LLVMArrayType2(byte_type, 1);
						m_newline =
							LLVM().LLVMAddGlobal(m_module.get(), newline_type, ".rhenium.newline");
						LLVM().LLVMSetInitializer(
							m_newline,
							LLVM().LLVMConstArray2(byte_type, &newline, 1)
						);
						LLVM().LLVMSetGlobalConstant(m_newline, 1);
						LLVM().LLVMSetLinkage(m_newline, LLVMPrivateLinkage);
						LLVM().LLVMSetUnnamedAddress(m_newline, LLVMGlobalUnnamedAddr);
					}
					LLVMValueRef newline_arguments[] = {
						arguments[0],
						m_newline,
						LLVM()
							.LLVMConstInt(LLVM().LLVMInt64TypeInContext(m_context.get()), 1, false),
					};
					LLVM().LLVMBuildCall2(
						m_builder.get(),
						m_host_write_type,
						m_host_write,
						newline_arguments,
						3,
						""
					);
					return result;
				}
				result.value = written;
				return result;
			}

			Value EmitBits(const Expr& expression, const Type& type)
			{
				Value               source  = EmitExpression(*expression.first->first);
				const Expr&         range   = *expression.second;
				const ExpressionInfo* begin_info = m_semantics.Get(range.first.get());
				const std::uint64_t   begin      = begin_info && begin_info->interval.known
				                                     ? begin_info->interval.lower
				                                     : range.first->integer_value;
				LLVMValueRef        shifted = source.value;
				if (begin != 0)
					shifted = LLVM().LLVMBuildLShr(
						m_builder.get(),
						source.value,
						LLVM().LLVMConstInt(LowerType(source.type), begin, false),
						"bits.shift"
					);
				Value result;
				result.type = type;
				result.value =
					LLVM().LLVMBuildTrunc(m_builder.get(), shifted, LowerType(type), "bits");
				return result;
			}

			LLVMValueRef EmitAddress(const Expr& expression)
			{
				if (expression.kind == Expr::Kind::Name)
				{
					const Local* local = LookupLocal(expression.text);
					if (local)
						return local->address;
					const auto global = m_globals.find(expression.text);
					return global == m_globals.end() ? nullptr : global->second;
				}
				if (expression.kind == Expr::Kind::Unary && expression.text == "*")
					return EmitExpression(*expression.first).value;
				if (expression.kind == Expr::Kind::Member && expression.first)
				{
					if (const auto rg = m_semantics.resolved_globals.find(&expression);
					    rg != m_semantics.resolved_globals.end())
					{
						const auto global = m_globals.find(rg->second);
						return global == m_globals.end() ? nullptr : global->second;
					}
					const ExpressionInfo* base_info = m_semantics.Get(expression.first.get());
					if (base_info && base_info->type.kind == Type::Kind::Struct)
					{
						LLVMValueRef base_address = EmitAddress(*expression.first);
						if (!base_address)
							return nullptr;
						const auto struct_it = m_semantics.structs.find(base_info->type.name);
						if (struct_it == m_semantics.structs.end())
							return nullptr;
						const auto field_it =
							struct_it->second.field_indices.find(expression.text);
						if (field_it == struct_it->second.field_indices.end())
							return nullptr;
						return LLVM().LLVMBuildStructGEP2(
							m_builder.get(),
							LowerType(base_info->type),
							base_address,
							field_it->second,
							("field." + expression.text).c_str()
						);
					}
				}
				if (expression.kind != Expr::Kind::Index)
					return nullptr;
				Value sequence = EmitExpression(*expression.first);
				Value index    = EmitExpression(*expression.second);
				if (!sequence.type.element)
					return nullptr;
				LLVMValueRef index_value = index.value;
				LLVMTypeRef  usize_type  = LLVM().LLVMInt64TypeInContext(m_context.get());
				if (index_value
				    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(index_value)) == LLVMIntegerTypeKind
				    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(index_value)) != 64)
					index_value = LLVM().LLVMBuildIntCast2(
						m_builder.get(),
						index_value,
						usize_type,
						false,
						"index.usize"
					);
				if (sequence.type.kind == Type::Kind::Array)
				{
					LLVMValueRef zero = LLVM().LLVMConstInt(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						0,
						false
					);
					LLVMValueRef indices[] = {zero, index_value};
					return LLVM().LLVMBuildGEP2(
						m_builder.get(),
						LowerType(sequence.type),
						sequence.address,
						indices,
						2,
						"index.address"
					);
				}
				LLVMValueRef pointer = SequencePointer(sequence);
				return LLVM().LLVMBuildGEP2(
					m_builder.get(),
					LowerType(*sequence.type.element),
					pointer,
					&index_value,
					1,
					"index.address"
				);
			}

			LLVMValueRef SequencePointer(const Value& sequence)
			{
				if (sequence.type.kind == Type::Kind::Slice)
				{
					if (sequence.value)
					{
						if (LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(sequence.value))
						    == LLVMStructTypeKind)
							return LLVM().LLVMBuildExtractValue(
								m_builder.get(),
								sequence.value,
								0,
								"slice.ptr"
							);
						return sequence.value;
					}
					if (sequence.address)
					{
						LLVMValueRef loaded = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							SliceStructType(),
							sequence.address,
							"slice.load"
						);
						return LLVM().LLVMBuildExtractValue(
							m_builder.get(),
							loaded,
							0,
							"slice.ptr"
						);
					}
					return nullptr;
				}
				if (sequence.type.kind == Type::Kind::Pointer)
					return sequence.value;
				if (sequence.type.kind == Type::Kind::DynamicArray)
					return sequence.address;
				if (sequence.type.kind == Type::Kind::Array)
				{
					LLVMValueRef array_address = sequence.address;
					if (!array_address && sequence.value)
					{
						array_address = CreateAlloca(sequence.type, "array.tmp");
						LLVM().LLVMBuildStore(m_builder.get(), sequence.value, array_address);
					}
					if (array_address)
					{
						LLVMValueRef zero = LLVM().LLVMConstInt(
							LLVM().LLVMInt64TypeInContext(m_context.get()),
							0,
							false
						);
						LLVMValueRef indices[] = {zero, zero};
						return LLVM().LLVMBuildGEP2(
							m_builder.get(),
							LowerType(sequence.type),
							array_address,
							indices,
							2,
							"array.data"
						);
					}
				}
				return nullptr;
			}

			LLVMValueRef SequenceLength(const Value& sequence)
			{
				if (sequence.type.kind == Type::Kind::Array)
					return LLVM().LLVMConstInt(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						sequence.type.array_length,
						false
					);
				if (sequence.type.kind == Type::Kind::Slice)
				{
					if (sequence.length)
						return sequence.length;
					if (sequence.value
					    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(sequence.value))
					           == LLVMStructTypeKind)
						return LLVM().LLVMBuildExtractValue(
							m_builder.get(),
							sequence.value,
							1,
							"slice.len"
						);
					if (sequence.address)
					{
						LLVMValueRef loaded = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							SliceStructType(),
							sequence.address,
							"slice.load"
						);
						return LLVM().LLVMBuildExtractValue(
							m_builder.get(),
							loaded,
							1,
							"slice.len"
						);
					}
					return nullptr;
				}
				return sequence.length;
			}

			Type ResolveStatementType(const Stmt& statement) const
			{
				const auto found = m_semantics.statement_types.find(&statement);
				return found == m_semantics.statement_types.end() ? Type::Error() : found->second;
			}

			void PushScope(SourceSpan span = {}, LLVMMetadataRef explicit_di_scope = nullptr)
			{
				LLVMMetadataRef di_scope = explicit_di_scope;
				if (!di_scope && m_di_builder)
				{
					LLVMMetadataRef parent = CurrentDIScope();
					if (parent)
					{
						const unsigned line =
							span.begin.line > 0 ? static_cast<unsigned>(span.begin.line)
							                    : m_current_function_line;
						const unsigned col =
							span.begin.column > 0 ? static_cast<unsigned>(span.begin.column) : 1u;
						di_scope = LLVM().LLVMDIBuilderCreateLexicalBlock(
							m_di_builder.get(),
							parent,
							m_di_file,
							line,
							col
						);
					}
				}
				m_scopes.push_back(Scope{span, {}, {}, di_scope});
			}
			void PopScope()
			{
				if (m_scopes.empty())
					return;
				std::vector<Cleanup> pending;
				if (!IsTerminated(m_builder.get()))
				{
					const auto& cleanups = m_scopes.back().cleanups;
					pending.assign(cleanups.rbegin(), cleanups.rend());
				}
				m_scopes.back().cleanups.clear();
				for (const Cleanup& cleanup: pending)
					EmitCleanup(cleanup);
				const SourceSpan popped_span = m_scopes.back().span;
				m_scopes.pop_back();
				if (m_di_builder && !m_scopes.empty())
					SetDebugLocation(popped_span);
			}

			const Local* LookupLocal(const std::string& name) const
			{
				for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
				{
					const auto found = scope->locals.find(name);
					if (found != scope->locals.end())
						return &found->second;
				}
				return nullptr;
			}

			void AddError(
				const SourceSpan&  span,
				const std::string& message,
				const std::string& detail = {}
			)
			{
				m_diagnostics.push_back(
					Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::CodeGenerator,
						span,
						message,
						detail,
					}
				);
			}

			const Module&                                      m_ast;
			const SemanticModel&                               m_semantics;
			LLVMCodegenOptions                                 m_options;
			ContextPtr                                         m_context;
			ModulePtr                                          m_module;
			BuilderPtr                                         m_builder;
			DIBuilderPtr                                       m_di_builder;
			LLVMMetadataRef                                    m_di_file               = nullptr;
			LLVMMetadataRef                                    m_di_compile_unit       = nullptr;
			LLVMMetadataRef                                    m_current_subprogram    = nullptr;
			unsigned                                           m_current_function_line = 1;
			std::unordered_map<std::string, LLVMMetadataRef>   m_di_types;
			TargetMachinePtr                                   m_target_machine;
			TargetDataPtr                                      m_target_data;
			std::string                                        m_triple;
			std::vector<Diagnostic>                            m_diagnostics;
			std::unordered_map<std::string, LLVMValueRef>      m_globals;
			std::unordered_map<std::string, LLVMValueRef>      m_global_initializers;
			std::unordered_map<std::string, std::uint64_t>     m_global_int_values;
			std::unordered_map<std::string, LLVMTypeRef>       m_struct_types;
			std::unordered_map<std::string, LLVMTypeRef>       m_union_types;
			std::unordered_map<std::string, LLVMValueRef>      m_functions;
			std::unordered_map<std::string, LLVMTypeRef>       m_function_types;
			std::vector<Scope>                                 m_scopes;
			std::vector<BranchTarget>                          m_break_targets;
			std::vector<BranchTarget>                          m_continue_targets;
			std::unordered_map<std::string, LLVMBasicBlockRef> m_label_blocks;
			std::unordered_map<std::string, std::size_t>       m_label_offsets;
			std::uint32_t                                      m_wrapping_depth   = 0;
			const FunctionSymbol*                              m_current_symbol   = nullptr;
			LLVMValueRef                                       m_current_function = nullptr;
			LLVMBasicBlockRef                                  m_entry_block      = nullptr;
			LLVMValueRef                                       m_host_write       = nullptr;
			LLVMTypeRef                                        m_host_write_type  = nullptr;
			LLVMValueRef                                       m_newline          = nullptr;
			LLVMValueRef                                       m_calloc           = nullptr;
			LLVMTypeRef                                        m_calloc_type      = nullptr;
			LLVMValueRef                                       m_free             = nullptr;
			LLVMTypeRef                                        m_free_type        = nullptr;
			LLVMValueRef                                       m_abort            = nullptr;
			LLVMTypeRef                                        m_abort_type       = nullptr;
			std::uint64_t                                      m_string_counter   = 0;
		};
	}  // namespace

	LLVMCodegenResult LLVMCodeGenerator::Generate(
		const Module&                     module,
		const SemanticModel&              semantics,
		const LLVMCodegenOptions&         options,
		const std::optional<std::string>& object_path
	)
	{
		std::string llvm_error;
		if (!LLVM().EnsureLoaded(llvm_error))
		{
			LLVMCodegenResult result;
			result.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::CodeGenerator,
					SourceSpan{},
					"failed to load LLVM",
					std::move(llvm_error),
				}
			);
			return result;
		}
		return Backend(module, semantics, options).Run(object_path);
	}
}  // namespace Rhenium
