#include "LLVMCodeGenerator.h"

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <limits>
#include <memory>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace Rhenium::Native
{
	namespace
	{
		struct ContextDisposer
		{
			void operator()(LLVMOpaqueContext* context) const { LLVMContextDispose(context); }
		};

		struct ModuleDisposer
		{
			void operator()(LLVMOpaqueModule* module) const { LLVMDisposeModule(module); }
		};

		struct BuilderDisposer
		{
			void operator()(LLVMOpaqueBuilder* builder) const { LLVMDisposeBuilder(builder); }
		};

		struct TargetMachineDisposer
		{
			void operator()(LLVMOpaqueTargetMachine* machine) const
			{
				LLVMDisposeTargetMachine(machine);
			}
		};

		struct TargetDataDisposer
		{
			void operator()(LLVMOpaqueTargetData* data) const { LLVMDisposeTargetData(data); }
		};

		using ContextPtr       = std::unique_ptr<LLVMOpaqueContext, ContextDisposer>;
		using ModulePtr        = std::unique_ptr<LLVMOpaqueModule, ModuleDisposer>;
		using BuilderPtr       = std::unique_ptr<LLVMOpaqueBuilder, BuilderDisposer>;
		using TargetMachinePtr = std::unique_ptr<LLVMOpaqueTargetMachine, TargetMachineDisposer>;
		using TargetDataPtr    = std::unique_ptr<LLVMOpaqueTargetData, TargetDataDisposer>;

		std::uint64_t ParseIntegerValue(std::string text)
		{
			text.erase(std::remove(text.begin(), text.end(), '_'), text.end());
			std::size_t suffix = text.size();
			if (text.size() >= 5
			    && (text.compare(text.size() - 5, 5, "usize") == 0
			        || text.compare(text.size() - 5, 5, "isize") == 0))
				suffix = text.size() - 5;
			else
			{
				for (std::size_t index = text.size(); index > 0; --index)
				{
					if ((text[index - 1] == 'u' || text[index - 1] == 'i') && index < text.size())
					{
						suffix = index - 1;
						break;
					}
				}
			}
			text.resize(suffix);
			try
			{
				return std::stoull(text, nullptr, 0);
			}
			catch (...)
			{
				return 0;
			}
		}

		int HexValue(char value)
		{
			if (value >= '0' && value <= '9')
				return value - '0';
			if (value >= 'a' && value <= 'f')
				return value - 'a' + 10;
			if (value >= 'A' && value <= 'F')
				return value - 'A' + 10;
			return 0;
		}

		std::vector<std::uint8_t> DecodeBytes(const std::string& literal)
		{
			std::vector<std::uint8_t> bytes;
			if (literal.size() < 2)
				return bytes;
			std::size_t       index = literal[0] == 'b' ? 2 : 1;
			const std::size_t end   = literal.size() - 1;
			while (index < end)
			{
				unsigned char value = static_cast<unsigned char>(literal[index++]);
				if (value == '\\' && index < end)
				{
					const char escape = literal[index++];
					switch (escape)
					{
						case '0': value = 0; break;
						case 'n': value = '\n'; break;
						case 'r': value = '\r'; break;
						case 't': value = '\t'; break;
						case '\\': value = '\\'; break;
						case '\'': value = '\''; break;
						case '"': value = '"'; break;
						case 'x':
							if (index + 1 < end)
							{
								value = static_cast<unsigned char>(
									(HexValue(literal[index]) << 4) | HexValue(literal[index + 1])
								);
								index += 2;
							}
							break;
						default: value = static_cast<unsigned char>(escape); break;
					}
				}
				bytes.push_back(value);
			}
			return bytes;
		}

		bool IsTerminated(LLVMBuilderRef builder)
		{
			LLVMBasicBlockRef block = LLVMGetInsertBlock(builder);
			return block != nullptr && LLVMGetBasicBlockTerminator(block) != nullptr;
		}

		class Backend
		{
		public:
			Backend(const Module& ast, const SemanticModel& semantics, LLVMCodegenOptions options)
				: m_ast(ast)
				, m_semantics(semantics)
				, m_options(std::move(options))
				, m_context(LLVMContextCreate())
				, m_module(LLVMModuleCreateWithNameInContext(
					  m_options.module_name.c_str(),
					  m_context.get()
				  ))
				, m_builder(LLVMCreateBuilderInContext(m_context.get()))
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
				DeclareGlobals();
				DeclareFunctions();
				if (!HasErrors(m_diagnostics))
				{
					EmitFunctions();
				}
				if (!HasErrors(m_diagnostics))
				{
					char* verification_message = nullptr;
					if (LLVMVerifyModule(
							m_module.get(),
							LLVMReturnStatusAction,
							&verification_message
						)
					    != 0)
					{
						AddError(
							SourceSpan{},
							"LLVM module verification failed",
							verification_message == nullptr ? std::string{}
															: std::string(verification_message)
						);
					}
					if (verification_message)
						LLVMDisposeMessage(verification_message);
				}
				if (!HasErrors(m_diagnostics))
				{
					char* ir = LLVMPrintModuleToString(m_module.get());
					if (ir)
					{
						result.llvm_ir = ir;
						LLVMDisposeMessage(ir);
					}
					if (object_path)
					{
						char*             error = nullptr;
						std::vector<char> writable_path(object_path->begin(), object_path->end());
						writable_path.push_back('\0');
						if (LLVMTargetMachineEmitToFile(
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
							LLVMDisposeMessage(error);
					}
				}
				result.target_triple = m_triple;
				result.diagnostics   = std::move(m_diagnostics);
				return result;
			}

		private:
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

			bool ConfigureTarget(LLVMCodegenResult& result)
			{
				if (LLVMInitializeNativeTarget() != 0 || LLVMInitializeNativeAsmPrinter() != 0
				    || LLVMInitializeNativeAsmParser() != 0)
				{
					AddError(SourceSpan{}, "failed to initialize LLVM native target");
					result.diagnostics = m_diagnostics;
					return false;
				}
				if (m_options.target_triple.empty())
				{
					char* default_triple = LLVMGetDefaultTargetTriple();
					m_triple =
						default_triple == nullptr ? std::string{} : std::string(default_triple);
					if (default_triple)
						LLVMDisposeMessage(default_triple);
				}
				else
				{
					m_triple = m_options.target_triple;
				}
				LLVMTargetRef target = nullptr;
				char*         error  = nullptr;
				if (LLVMGetTargetFromTriple(m_triple.c_str(), &target, &error) != 0)
				{
					AddError(
						SourceSpan{},
						"LLVM does not support target triple `" + m_triple + "`",
						error == nullptr ? std::string{} : std::string(error)
					);
					if (error)
						LLVMDisposeMessage(error);
					result.diagnostics = m_diagnostics;
					return false;
				}
				m_target_machine.reset(LLVMCreateTargetMachine(
					target,
					m_triple.c_str(),
					m_options.cpu.c_str(),
					m_options.features.c_str(),
					m_options.optimize ? LLVMCodeGenLevelAggressive : LLVMCodeGenLevelNone,
					LLVMRelocPIC,
					LLVMCodeModelDefault
				));
				if (!m_target_machine)
				{
					AddError(
						SourceSpan{},
						"LLVM failed to create target machine for `" + m_triple + "`"
					);
					result.diagnostics = m_diagnostics;
					return false;
				}
				LLVMSetTarget(m_module.get(), m_triple.c_str());
				m_target_data.reset(LLVMCreateTargetDataLayout(m_target_machine.get()));
				char* layout = LLVMCopyStringRepOfTargetData(m_target_data.get());
				if (layout)
				{
					LLVMSetDataLayout(m_module.get(), layout);
					LLVMDisposeMessage(layout);
				}
				return true;
			}

			LLVMTypeRef LowerType(const Type& type) const
			{
				switch (type.kind)
				{
					case Type::Kind::Void: return LLVMVoidTypeInContext(m_context.get());
					case Type::Kind::Bool: return LLVMInt1TypeInContext(m_context.get());
					case Type::Kind::Integer:
					case Type::Kind::Enum:
						return LLVMIntTypeInContext(m_context.get(), type.bit_width);
					case Type::Kind::Array:
						return LLVMArrayType2(LowerType(*type.element), type.array_length);
					case Type::Kind::Slice:
					case Type::Kind::Pointer: return LLVMPointerTypeInContext(m_context.get(), 0);
					case Type::Kind::UntypedInteger: return LLVMInt64TypeInContext(m_context.get());
					case Type::Kind::Error: return LLVMInt8TypeInContext(m_context.get());
				}
				return LLVMInt8TypeInContext(m_context.get());
			}

			void AddAttribute(LLVMValueRef function, unsigned index, const char* name)
			{
				const unsigned kind =
					LLVMGetEnumAttributeKindForName(name, std::char_traits<char>::length(name));
				if (kind != 0)
					LLVMAddAttributeAtIndex(
						function,
						index,
						LLVMCreateEnumAttribute(m_context.get(), kind, 0)
					);
			}

			void DeclareGlobals()
			{
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Global || !declaration->global)
						continue;
					const GlobalDecl& global = *declaration->global;
					const auto        symbol = m_semantics.globals.find(global.name);
					if (symbol == m_semantics.globals.end())
						continue;
					LLVMTypeRef  type  = LowerType(symbol->second.type);
					LLVMValueRef value = LLVMAddGlobal(m_module.get(), type, global.name.c_str());
					LLVMValueRef initializer = EmitConstant(*global.value, symbol->second.type);
					if (!initializer)
					{
						AddError(global.span, "global initializer is not a compile-time constant");
						initializer = LLVMConstNull(type);
					}
					LLVMSetInitializer(value, initializer);
					LLVMSetGlobalConstant(value, 1);
					LLVMSetLinkage(value, LLVMInternalLinkage);
					m_globals.emplace(global.name, value);
				}
			}

			LLVMValueRef EmitConstant(const Expr& expression, const Type& expected)
			{
				if (expression.kind == Expr::Kind::Integer)
					return LLVMConstInt(
						LowerType(expected),
						ParseIntegerValue(expression.text),
						false
					);
				if (expression.kind == Expr::Kind::Bool)
					return LLVMConstInt(LowerType(expected), expression.bool_value ? 1 : 0, false);
				if (expression.kind == Expr::Kind::ByteCharacter)
				{
					const std::vector<std::uint8_t> bytes = DecodeBytes(
						"b\"" + expression.text.substr(2, expression.text.size() - 3) + "\""
					);
					return LLVMConstInt(
						LowerType(expected),
						bytes.empty() ? 0 : bytes.front(),
						false
					);
				}
				if ((expression.kind == Expr::Kind::ByteString
				     || expression.kind == Expr::Kind::String)
				    && expected.kind == Type::Kind::Array && expected.element)
				{
					const std::vector<std::uint8_t> bytes = DecodeBytes(expression.text);
					std::vector<LLVMValueRef>       values;
					values.reserve(bytes.size());
					LLVMTypeRef element_type = LowerType(*expected.element);
					for (std::uint8_t byte: bytes)
						values.push_back(LLVMConstInt(element_type, byte, false));
					return LLVMConstArray2(element_type, values.data(), values.size());
				}
				if (expression.kind == Expr::Kind::Member
				    || expression.kind == Expr::Kind::EnumShorthand)
				{
					const ExpressionInfo* info = m_semantics.Get(&expression);
					if (info && info->interval.known)
						return LLVMConstInt(LowerType(expected), info->interval.lower, false);
				}
				return nullptr;
			}

			void DeclareFunctions()
			{
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function)
						continue;
					const FunctionDecl& function  = *declaration->function;
					const auto          symbol_it = m_semantics.functions.find(function.name);
					if (symbol_it == m_semantics.functions.end())
						continue;
					const FunctionSymbol&    symbol = symbol_it->second;
					std::vector<LLVMTypeRef> parameters;
					for (const ParameterSymbol& parameter: symbol.parameters)
					{
						if (parameter.out)
						{
							parameters.push_back(LLVMPointerTypeInContext(m_context.get(), 0));
						}
						else if (parameter.type.kind == Type::Kind::Slice)
						{
							parameters.push_back(LLVMPointerTypeInContext(m_context.get(), 0));
							parameters.push_back(LLVMInt64TypeInContext(m_context.get()));
						}
						else
						{
							parameters.push_back(LowerType(parameter.type));
						}
					}
					LLVMTypeRef function_type = LLVMFunctionType(
						LowerType(symbol.return_type),
						parameters.data(),
						parameters.size(),
						false
					);
					LLVMValueRef value =
						LLVMAddFunction(m_module.get(), function.name.c_str(), function_type);
					m_functions.emplace(function.name, value);
					m_function_types.emplace(function.name, function_type);
					unsigned llvm_index = 0;
					for (const ParameterSymbol& parameter: symbol.parameters)
					{
						LLVMValueRef argument = LLVMGetParam(value, llvm_index);
						LLVMSetValueName2(argument, parameter.name.c_str(), parameter.name.size());
						if (parameter.noalias)
							AddAttribute(value, llvm_index + 1, "noalias");
						if (parameter.type.kind == Type::Kind::Slice && parameter.type.is_const)
							AddAttribute(value, llvm_index + 1, "readonly");
						++llvm_index;
						if (parameter.type.kind == Type::Kind::Slice && !parameter.out)
						{
							LLVMValueRef      length      = LLVMGetParam(value, llvm_index);
							const std::string length_name = parameter.name + ".len";
							LLVMSetValueName2(length, length_name.c_str(), length_name.size());
							++llvm_index;
						}
					}
					if (function.is_inline)
						AddAttribute(value, LLVMAttributeFunctionIndex, "alwaysinline");
				}
			}

			void EmitFunctions()
			{
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function
					    || declaration->function->is_extern)
						continue;
					EmitFunction(*declaration->function);
				}
			}

			void EmitFunction(const FunctionDecl& function)
			{
				const auto symbol_it = m_semantics.functions.find(function.name);
				const auto value_it  = m_functions.find(function.name);
				if (symbol_it == m_semantics.functions.end() || value_it == m_functions.end())
					return;
				m_current_symbol   = &symbol_it->second;
				m_current_function = value_it->second;
				m_entry_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "entry");
				LLVMPositionBuilderAtEnd(m_builder.get(), m_entry_block);
				m_scopes.clear();
				m_break_targets.clear();
				m_continue_targets.clear();
				PushScope();

				unsigned llvm_index = 0;
				for (const ParameterSymbol& parameter: m_current_symbol->parameters)
				{
					Local local;
					local.type     = parameter.type;
					local.is_const = !parameter.out;
					if (parameter.out)
					{
						local.address  = LLVMGetParam(m_current_function, llvm_index++);
						local.is_const = false;
					}
					else if (parameter.type.kind == Type::Kind::Slice)
					{
						local.pointer = LLVMGetParam(m_current_function, llvm_index++);
						local.length  = LLVMGetParam(m_current_function, llvm_index++);
					}
					else
					{
						LLVMValueRef argument = LLVMGetParam(m_current_function, llvm_index++);
						local.address         = CreateAlloca(parameter.type, parameter.name);
						LLVMBuildStore(m_builder.get(), argument, local.address);
					}
					m_scopes.back().emplace(parameter.name, local);
				}

				if (function.body)
					EmitStatement(*function.body);
				if (!IsTerminated(m_builder.get()))
				{
					if (m_current_symbol->return_type.kind == Type::Kind::Void)
						LLVMBuildRetVoid(m_builder.get());
					else
						LLVMBuildUnreachable(m_builder.get());
				}
				PopScope();
				m_current_symbol   = nullptr;
				m_current_function = nullptr;
				m_entry_block      = nullptr;
			}

			LLVMValueRef CreateAlloca(const Type& type, const std::string& name)
			{
				BuilderPtr   alloca_builder(LLVMCreateBuilderInContext(m_context.get()));
				LLVMValueRef first = LLVMGetFirstInstruction(m_entry_block);
				if (first)
					LLVMPositionBuilderBefore(alloca_builder.get(), first);
				else
					LLVMPositionBuilderAtEnd(alloca_builder.get(), m_entry_block);
				return LLVMBuildAlloca(alloca_builder.get(), LowerType(type), name.c_str());
			}

			void EmitStatement(const Stmt& statement)
			{
				if (IsTerminated(m_builder.get()))
					return;
				switch (statement.kind)
				{
					case Stmt::Kind::Block:
						PushScope();
						for (const auto& child: statement.statements)
						{
							EmitStatement(*child);
							if (IsTerminated(m_builder.get()))
								break;
						}
						PopScope();
						break;
					case Stmt::Kind::Variable:
						{
							Type  type = ResolveStatementType(statement);
							Local local;
							local.type     = type;
							local.is_const = statement.is_const;
							local.address  = CreateAlloca(type, statement.name);
							if (statement.expression)
							{
								Value initializer = EmitExpression(*statement.expression);
								if (initializer.value)
									LLVMBuildStore(
										m_builder.get(),
										initializer.value,
										local.address
									);
							}
							else
								LLVMBuildStore(
									m_builder.get(),
									LLVMConstNull(LowerType(type)),
									local.address
								);
							m_scopes.back()[statement.name] = local;
							break;
						}
					case Stmt::Kind::Expression:
						if (statement.expression)
							EmitExpression(*statement.expression);
						break;
					case Stmt::Kind::Assignment:
						{
							LLVMValueRef address = EmitAddress(*statement.condition);
							Value        right   = EmitExpression(*statement.expression);
							if (!address || !right.value)
								break;
							LLVMValueRef value = right.value;
							if (statement.operation != "=")
							{
								const ExpressionInfo* target_info =
									m_semantics.Get(statement.condition.get());
								LLVMValueRef left = LLVMBuildLoad2(
									m_builder.get(),
									LowerType(target_info->type),
									address,
									"assign.old"
								);
								value = EmitIntegerOperation(
									statement.operation.substr(0, statement.operation.size() - 1),
									left,
									value,
									target_info->type,
									"assign.value"
								);
							}
							LLVMBuildStore(m_builder.get(), value, address);
							break;
						}
					case Stmt::Kind::Return:
						if (statement.expression)
						{
							Value value = EmitExpression(*statement.expression);
							if (value.value)
								LLVMBuildRet(m_builder.get(), value.value);
						}
						else
							LLVMBuildRetVoid(m_builder.get());
						break;
					case Stmt::Kind::If: EmitIf(statement); break;
					case Stmt::Kind::While: EmitWhile(statement); break;
					case Stmt::Kind::For: EmitFor(statement); break;
					case Stmt::Kind::Guard: EmitGuard(statement); break;
					case Stmt::Kind::Break:
						if (!m_break_targets.empty())
							LLVMBuildBr(m_builder.get(), m_break_targets.back());
						break;
					case Stmt::Kind::Continue:
						if (!m_continue_targets.empty())
							LLVMBuildBr(m_builder.get(), m_continue_targets.back());
						break;
				}
			}

			void EmitIf(const Stmt& statement)
			{
				Value             condition = EmitExpression(*statement.condition);
				LLVMBasicBlockRef then_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "if.then");
				LLVMBasicBlockRef else_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "if.else");
				LLVMBasicBlockRef merge_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "if.end");
				LLVMBuildCondBr(m_builder.get(), condition.value, then_block, else_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), then_block);
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				if (!IsTerminated(m_builder.get()))
					LLVMBuildBr(m_builder.get(), merge_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), else_block);
				if (statement.else_branch)
					EmitStatement(*statement.else_branch);
				if (!IsTerminated(m_builder.get()))
					LLVMBuildBr(m_builder.get(), merge_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
			}

			void EmitWhile(const Stmt& statement)
			{
				LLVMBasicBlockRef condition_block = LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.cond"
				);
				LLVMBasicBlockRef body_block = LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.body"
				);
				LLVMBasicBlockRef end_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "while.end");
				LLVMBuildBr(m_builder.get(), condition_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
				Value condition = EmitExpression(*statement.condition);
				LLVMBuildCondBr(m_builder.get(), condition.value, body_block, end_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				m_break_targets.push_back(end_block);
				m_continue_targets.push_back(condition_block);
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				if (!IsTerminated(m_builder.get()))
					LLVMBuildBr(m_builder.get(), condition_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
			}

			void EmitFor(const Stmt& statement)
			{
				Value        sequence = EmitExpression(*statement.expression);
				LLVMValueRef length   = SequenceLength(sequence);
				LLVMValueRef pointer  = SequencePointer(sequence);
				if (!length || !pointer)
					return;
				const Type   element_type = *sequence.type.element;
				LLVMValueRef index_address =
					CreateAlloca(Type::Integer(64, false, "usize"), statement.name + ".index");
				LLVMBuildStore(
					m_builder.get(),
					LLVMConstInt(LLVMInt64TypeInContext(m_context.get()), 0, false),
					index_address
				);
				LLVMBasicBlockRef condition_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "for.cond");
				LLVMBasicBlockRef body_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "for.body");
				LLVMBasicBlockRef latch_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "for.latch");
				LLVMBasicBlockRef end_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "for.end");
				LLVMBuildBr(m_builder.get(), condition_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
				LLVMValueRef index = LLVMBuildLoad2(
					m_builder.get(),
					LLVMInt64TypeInContext(m_context.get()),
					index_address,
					"for.index"
				);
				LLVMValueRef test =
					LLVMBuildICmp(m_builder.get(), LLVMIntULT, index, length, "for.test");
				LLVMBuildCondBr(m_builder.get(), test, body_block, end_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				LLVMValueRef element_address = LLVMBuildGEP2(
					m_builder.get(),
					LowerType(element_type),
					pointer,
					&index,
					1,
					"for.element"
				);
				PushScope();
				m_scopes.back()[statement.name] =
					Local{element_type, element_address, nullptr, nullptr, true};
				m_break_targets.push_back(end_block);
				m_continue_targets.push_back(latch_block);
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				PopScope();
				if (!IsTerminated(m_builder.get()))
					LLVMBuildBr(m_builder.get(), latch_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), latch_block);
				LLVMValueRef old_index = LLVMBuildLoad2(
					m_builder.get(),
					LLVMInt64TypeInContext(m_context.get()),
					index_address,
					"for.old"
				);
				LLVMValueRef next = LLVMBuildAdd(
					m_builder.get(),
					old_index,
					LLVMConstInt(LLVMInt64TypeInContext(m_context.get()), 1, false),
					"for.next"
				);
				LLVMBuildStore(m_builder.get(), next, index_address);
				LLVMBuildBr(m_builder.get(), condition_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
			}

			void EmitGuard(const Stmt& statement)
			{
				Value             condition  = EmitExpression(*statement.condition);
				LLVMBasicBlockRef pass_block = LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"guard.pass"
				);
				LLVMBasicBlockRef fail_block = LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"guard.fail"
				);
				LLVMBuildCondBr(m_builder.get(), condition.value, pass_block, fail_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), fail_block);
				if (statement.else_branch)
					EmitStatement(*statement.else_branch);
				if (!IsTerminated(m_builder.get()))
					LLVMBuildUnreachable(m_builder.get());
				LLVMPositionBuilderAtEnd(m_builder.get(), pass_block);
			}

			Value EmitExpression(const Expr& expression)
			{
				const ExpressionInfo* info = m_semantics.Get(&expression);
				Value                 result;
				result.type = info ? info->type : Type::Error();
				switch (expression.kind)
				{
					case Expr::Kind::Integer:
						result.value = LLVMConstInt(
							LowerType(result.type),
							ParseIntegerValue(expression.text),
							false
						);
						break;
					case Expr::Kind::Bool:
						result.value = LLVMConstInt(
							LLVMInt1TypeInContext(m_context.get()),
							expression.bool_value ? 1 : 0,
							false
						);
						break;
					case Expr::Kind::ByteCharacter:
						{
							std::vector<std::uint8_t> bytes = DecodeBytes(
								"b\"" + expression.text.substr(2, expression.text.size() - 3) + "\""
							);
							result.value = LLVMConstInt(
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
							if (expression.text == "&")
							{
								result.value = EmitAddress(*expression.first);
								break;
							}
							if (expression.text == "*")
							{
								Value pointer  = EmitExpression(*expression.first);
								result.address = pointer.value;
								result.value   = LLVMBuildLoad2(
                                    m_builder.get(),
                                    LowerType(result.type),
                                    result.address,
                                    "deref"
                                );
								break;
							}
							Value operand = EmitExpression(*expression.first);
							if (expression.text == "!")
								result.value = LLVMBuildNot(m_builder.get(), operand.value, "not");
							else if (expression.text == "~")
								result.value =
									LLVMBuildNot(m_builder.get(), operand.value, "bitnot");
							else if (expression.text == "-")
								result.value = LLVMBuildNeg(m_builder.get(), operand.value, "neg");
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
							    && expression.first->text == "bits")
								return EmitBits(expression, result.type);
							result.address = EmitAddress(expression);
							result.value   = LLVMBuildLoad2(
                                m_builder.get(),
                                LowerType(result.type),
                                result.address,
                                "index.value"
                            );
							break;
						}
					case Expr::Kind::Range: break;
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
						result.value  = local->pointer;
						result.length = local->length;
					}
					else if (type.kind == Type::Kind::Array)
					{
						result.length = LLVMConstInt(
							LLVMInt64TypeInContext(m_context.get()),
							type.array_length,
							false
						);
					}
					else if (local->address)
					{
						result.value = LLVMBuildLoad2(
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
						result.length = LLVMConstInt(
							LLVMInt64TypeInContext(m_context.get()),
							type.array_length,
							false
						);
					else
						result.value = LLVMBuildLoad2(
							m_builder.get(),
							LowerType(type),
							result.address,
							expression.text.c_str()
						);
				}
				return result;
			}

			Value EmitMember(const Expr& expression, const Type& type)
			{
				Value result;
				result.type                = type;
				const ExpressionInfo* info = m_semantics.Get(&expression);
				if ((type.kind == Type::Kind::Enum || type.IsConcreteInteger()) && info
				    && info->interval.known && expression.text != "len"
				    && expression.text != "bits")
				{
					result.value = LLVMConstInt(LowerType(type), info->interval.lower, false);
					return result;
				}
				if (expression.text == "len")
				{
					Value sequence = EmitExpression(*expression.first);
					result.value   = SequenceLength(sequence);
					return result;
				}
				if (expression.text == "bits")
					return EmitExpression(*expression.first);
				return result;
			}

			Value EmitString(const Expr& expression, const Type& type)
			{
				const std::vector<std::uint8_t> bytes     = DecodeBytes(expression.text);
				LLVMTypeRef                     byte_type = LLVMInt8TypeInContext(m_context.get());
				std::vector<LLVMValueRef>       values;
				values.reserve(bytes.size());
				for (std::uint8_t byte: bytes)
					values.push_back(LLVMConstInt(byte_type, byte, false));
				LLVMTypeRef  array_type  = LLVMArrayType2(byte_type, values.size());
				LLVMValueRef initializer = LLVMConstArray2(byte_type, values.data(), values.size());
				const std::string name   = ".rhenium.bytes." + std::to_string(m_string_counter++);
				LLVMValueRef      global = LLVMAddGlobal(m_module.get(), array_type, name.c_str());
				LLVMSetInitializer(global, initializer);
				LLVMSetGlobalConstant(global, 1);
				LLVMSetLinkage(global, LLVMPrivateLinkage);
				LLVMSetUnnamedAddress(global, LLVMGlobalUnnamedAddr);
				Value result;
				result.type    = type;
				result.address = global;
				result.length =
					LLVMConstInt(LLVMInt64TypeInContext(m_context.get()), values.size(), false);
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
				if (expression.text == "==")
					result.value =
						LLVMBuildICmp(m_builder.get(), LLVMIntEQ, left.value, right.value, "eq");
				else if (expression.text == "!=")
					result.value =
						LLVMBuildICmp(m_builder.get(), LLVMIntNE, left.value, right.value, "ne");
				else if (expression.text == "<")
					result.value = LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSLT : LLVMIntULT,
						left.value,
						right.value,
						"lt"
					);
				else if (expression.text == "<=")
					result.value = LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSLE : LLVMIntULE,
						left.value,
						right.value,
						"le"
					);
				else if (expression.text == ">")
					result.value = LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSGT : LLVMIntUGT,
						left.value,
						right.value,
						"gt"
					);
				else if (expression.text == ">=")
					result.value = LLVMBuildICmp(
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

			LLVMValueRef EmitIntegerOperation(
				const std::string& operation,
				LLVMValueRef       left,
				LLVMValueRef       right,
				const Type&        type,
				const char*        name
			)
			{
				if (operation == "+")
					return LLVMBuildAdd(m_builder.get(), left, right, name);
				if (operation == "-")
					return LLVMBuildSub(m_builder.get(), left, right, name);
				if (operation == "*")
					return LLVMBuildMul(m_builder.get(), left, right, name);
				if (operation == "/")
				{
					if (!type.is_signed)
						return LLVMBuildUDiv(m_builder.get(), left, right, name);
					LLVMTypeRef wide_type =
						LLVMIntTypeInContext(m_context.get(), type.bit_width + 1);
					LLVMValueRef wide_left =
						LLVMBuildSExt(m_builder.get(), left, wide_type, "sdiv.left");
					LLVMValueRef wide_right =
						LLVMBuildSExt(m_builder.get(), right, wide_type, "sdiv.right");
					LLVMValueRef quotient =
						LLVMBuildSDiv(m_builder.get(), wide_left, wide_right, "sdiv.wide");
					return LLVMBuildTrunc(m_builder.get(), quotient, LowerType(type), name);
				}
				if (operation == "%")
				{
					if (!type.is_signed)
						return LLVMBuildURem(m_builder.get(), left, right, name);
					LLVMTypeRef wide_type =
						LLVMIntTypeInContext(m_context.get(), type.bit_width + 1);
					LLVMValueRef wide_left =
						LLVMBuildSExt(m_builder.get(), left, wide_type, "srem.left");
					LLVMValueRef wide_right =
						LLVMBuildSExt(m_builder.get(), right, wide_type, "srem.right");
					LLVMValueRef remainder =
						LLVMBuildSRem(m_builder.get(), wide_left, wide_right, "srem.wide");
					return LLVMBuildTrunc(m_builder.get(), remainder, LowerType(type), name);
				}
				if (operation == "&")
					return LLVMBuildAnd(m_builder.get(), left, right, name);
				if (operation == "|")
					return LLVMBuildOr(m_builder.get(), left, right, name);
				if (operation == "^")
					return LLVMBuildXor(m_builder.get(), left, right, name);
				if (operation == "<<")
				{
					if (LLVMTypeOf(right) != LowerType(type))
						right = LLVMBuildIntCast2(
							m_builder.get(),
							right,
							LowerType(type),
							false,
							"shift.amount"
						);
					return LLVMBuildShl(m_builder.get(), left, right, name);
				}
				if (operation == ">>")
				{
					if (LLVMTypeOf(right) != LowerType(type))
						right = LLVMBuildIntCast2(
							m_builder.get(),
							right,
							LowerType(type),
							false,
							"shift.amount"
						);
					return type.is_signed ? LLVMBuildAShr(m_builder.get(), left, right, name)
					                      : LLVMBuildLShr(m_builder.get(), left, right, name);
				}
				return nullptr;
			}

			Value EmitShortCircuit(const Expr& expression)
			{
				Value             left   = EmitExpression(*expression.first);
				LLVMBasicBlockRef origin = LLVMGetInsertBlock(m_builder.get());
				LLVMBasicBlockRef rhs_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "logic.rhs");
				LLVMBasicBlockRef merge_block =
					LLVMAppendBasicBlockInContext(m_context.get(), m_current_function, "logic.end");
				const bool is_and = expression.text == "&&";
				if (is_and)
					LLVMBuildCondBr(m_builder.get(), left.value, rhs_block, merge_block);
				else
					LLVMBuildCondBr(m_builder.get(), left.value, merge_block, rhs_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), rhs_block);
				Value             right   = EmitExpression(*expression.second);
				LLVMBasicBlockRef rhs_end = LLVMGetInsertBlock(m_builder.get());
				LLVMBuildBr(m_builder.get(), merge_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef phi =
					LLVMBuildPhi(m_builder.get(), LLVMInt1TypeInContext(m_context.get()), "logic");
				LLVMValueRef shortcut =
					LLVMConstInt(LLVMInt1TypeInContext(m_context.get()), is_and ? 0 : 1, false);
				LLVMValueRef      values[] = {shortcut, right.value};
				LLVMBasicBlockRef blocks[] = {origin, rhs_end};
				LLVMAddIncoming(phi, values, blocks, 2);
				return Value{Type::Bool(), phi, nullptr, nullptr};
			}

			Value EmitConditional(const Expr& expression, const Type& type)
			{
				Value             condition  = EmitExpression(*expression.first);
				LLVMBasicBlockRef then_block = LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.then"
				);
				LLVMBasicBlockRef else_block = LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.else"
				);
				LLVMBasicBlockRef merge_block = LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.end"
				);
				LLVMBuildCondBr(m_builder.get(), condition.value, then_block, else_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), then_block);
				Value             then_value = EmitExpression(*expression.second);
				LLVMBasicBlockRef then_end   = LLVMGetInsertBlock(m_builder.get());
				LLVMBuildBr(m_builder.get(), merge_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), else_block);
				Value             else_value = EmitExpression(*expression.third);
				LLVMBasicBlockRef else_end   = LLVMGetInsertBlock(m_builder.get());
				LLVMBuildBr(m_builder.get(), merge_block);
				LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef      phi = LLVMBuildPhi(m_builder.get(), LowerType(type), "select");
				LLVMValueRef      values[] = {then_value.value, else_value.value};
				LLVMBasicBlockRef blocks[] = {then_end, else_end};
				LLVMAddIncoming(phi, values, blocks, 2);
				return Value{type, phi, nullptr, nullptr};
			}

			Value EmitCall(const Expr& expression, const Type& type)
			{
				Value result;
				result.type             = type;
				const std::string& name = expression.first->text;
				if (m_semantics.functions.count(name) == 0)
				{
					Value source = EmitExpression(*expression.arguments.front());
					if (type == Type::Bool() && source.type != Type::Bool())
					{
						result.value = LLVMBuildICmp(
							m_builder.get(),
							LLVMIntNE,
							source.value,
							LLVMConstNull(LowerType(source.type)),
							"to.bool"
						);
					}
					else if (source.type == Type::Bool() && type != Type::Bool())
					{
						result.value = LLVMBuildZExt(
							m_builder.get(),
							source.value,
							LowerType(type),
							"from.bool"
						);
					}
					else
					{
						result.value = LLVMBuildIntCast2(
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
				std::vector<LLVMValueRef> arguments;
				for (std::size_t index = 0; index < symbol.parameters.size(); ++index)
				{
					const ParameterSymbol& parameter = symbol.parameters[index];
					if (parameter.out)
					{
						arguments.push_back(EmitAddress(*expression.arguments[index]));
					}
					else if (parameter.type.kind == Type::Kind::Slice)
					{
						Value sequence = EmitExpression(*expression.arguments[index]);
						arguments.push_back(SequencePointer(sequence));
						arguments.push_back(SequenceLength(sequence));
					}
					else
					{
						arguments.push_back(EmitExpression(*expression.arguments[index]).value);
					}
				}
				result.value = LLVMBuildCall2(
					m_builder.get(),
					m_function_types.at(name),
					m_functions.at(name),
					arguments.data(),
					arguments.size(),
					type.kind == Type::Kind::Void ? "" : "call"
				);
				return result;
			}

			Value EmitBits(const Expr& expression, const Type& type)
			{
				Value               source  = EmitExpression(*expression.first->first);
				const Expr&         range   = *expression.second;
				const std::uint64_t begin   = ParseIntegerValue(range.first->text);
				LLVMValueRef        shifted = source.value;
				if (begin != 0)
					shifted = LLVMBuildLShr(
						m_builder.get(),
						source.value,
						LLVMConstInt(LowerType(source.type), begin, false),
						"bits.shift"
					);
				Value result;
				result.type  = type;
				result.value = LLVMBuildTrunc(m_builder.get(), shifted, LowerType(type), "bits");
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
				if (expression.kind != Expr::Kind::Index)
					return nullptr;
				Value sequence = EmitExpression(*expression.first);
				Value index    = EmitExpression(*expression.second);
				if (!sequence.type.element)
					return nullptr;
				LLVMValueRef index_value = index.value;
				LLVMTypeRef  usize_type  = LLVMInt64TypeInContext(m_context.get());
				if (index_value && LLVMGetTypeKind(LLVMTypeOf(index_value)) == LLVMIntegerTypeKind
				    && LLVMGetIntTypeWidth(LLVMTypeOf(index_value)) != 64)
					index_value = LLVMBuildIntCast2(
						m_builder.get(),
						index_value,
						usize_type,
						false,
						"index.usize"
					);
				if (sequence.type.kind == Type::Kind::Array)
				{
					LLVMValueRef zero =
						LLVMConstInt(LLVMInt64TypeInContext(m_context.get()), 0, false);
					LLVMValueRef indices[] = {zero, index_value};
					return LLVMBuildGEP2(
						m_builder.get(),
						LowerType(sequence.type),
						sequence.address,
						indices,
						2,
						"index.address"
					);
				}
				LLVMValueRef pointer = SequencePointer(sequence);
				return LLVMBuildGEP2(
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
				if (sequence.type.kind == Type::Kind::Slice
				    || sequence.type.kind == Type::Kind::Pointer)
					return sequence.value;
				if (sequence.type.kind == Type::Kind::Array && sequence.address)
				{
					LLVMValueRef zero =
						LLVMConstInt(LLVMInt64TypeInContext(m_context.get()), 0, false);
					LLVMValueRef indices[] = {zero, zero};
					return LLVMBuildGEP2(
						m_builder.get(),
						LowerType(sequence.type),
						sequence.address,
						indices,
						2,
						"array.data"
					);
				}
				return nullptr;
			}

			LLVMValueRef SequenceLength(const Value& sequence) const
			{
				if (sequence.type.kind == Type::Kind::Array)
					return LLVMConstInt(
						LLVMInt64TypeInContext(m_context.get()),
						sequence.type.array_length,
						false
					);
				return sequence.length;
			}

			Type ResolveStatementType(const Stmt& statement) const
			{
				if (statement.expression)
				{
					const ExpressionInfo* value = m_semantics.Get(statement.expression.get());
					if (value && value->type.kind != Type::Kind::UntypedInteger)
						return value->type;
				}
				if (statement.type.kind == TypeSyntax::Kind::Named)
				{
					if (statement.type.name == "bool")
						return Type::Bool();
					if (statement.type.name == "usize")
						return Type::Integer(64, false, "usize");
					if (statement.type.name == "isize")
						return Type::Integer(64, true, "isize");
					const auto enumeration = m_semantics.enums.find(statement.type.name);
					if (enumeration != m_semantics.enums.end())
						return enumeration->second.type;
					if (statement.type.name.size() > 1)
					{
						try
						{
							return Type::Integer(
								std::stoul(statement.type.name.substr(1)),
								statement.type.name[0] == 'i',
								statement.type.name
							);
						}
						catch (...)
						{}
					}
				}
				return Type::Error();
			}

			void PushScope() { m_scopes.emplace_back(); }
			void PopScope() { m_scopes.pop_back(); }

			const Local* LookupLocal(const std::string& name) const
			{
				for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
				{
					const auto found = scope->find(name);
					if (found != scope->end())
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

			const Module&                                       m_ast;
			const SemanticModel&                                m_semantics;
			LLVMCodegenOptions                                  m_options;
			ContextPtr                                          m_context;
			ModulePtr                                           m_module;
			BuilderPtr                                          m_builder;
			TargetMachinePtr                                    m_target_machine;
			TargetDataPtr                                       m_target_data;
			std::string                                         m_triple;
			std::vector<Diagnostic>                             m_diagnostics;
			std::unordered_map<std::string, LLVMValueRef>       m_globals;
			std::unordered_map<std::string, LLVMValueRef>       m_functions;
			std::unordered_map<std::string, LLVMTypeRef>        m_function_types;
			std::vector<std::unordered_map<std::string, Local>> m_scopes;
			std::vector<LLVMBasicBlockRef>                      m_break_targets;
			std::vector<LLVMBasicBlockRef>                      m_continue_targets;
			const FunctionSymbol*                               m_current_symbol   = nullptr;
			LLVMValueRef                                        m_current_function = nullptr;
			LLVMBasicBlockRef                                   m_entry_block      = nullptr;
			std::uint64_t                                       m_string_counter   = 0;
		};
	}  // namespace

	LLVMCodegenResult LLVMCodeGenerator::Generate(
		const Module&                     module,
		const SemanticModel&              semantics,
		const LLVMCodegenOptions&         options,
		const std::optional<std::string>& object_path
	)
	{
		return Backend(module, semantics, options).Run(object_path);
	}
}  // namespace Rhenium::Native
