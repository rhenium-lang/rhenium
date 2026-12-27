#pragma once

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/DebugInfo.h>
#include <llvm-c/Error.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>

#include <mutex>
#include <string>

#define RHENIUM_LLVM_C_API_FUNCTIONS(X)                                                           \
	X(LLVMAddAttributeAtIndex)                                                                     \
	X(LLVMAddCallSiteAttribute)                                                                    \
	X(LLVMAddFunction)                                                                             \
	X(LLVMAddGlobal)                                                                               \
	X(LLVMAddIncoming)                                                                             \
	X(LLVMAddModuleFlag)                                                                           \
	X(LLVMABISizeOfType)                                                                           \
	X(LLVMAppendBasicBlockInContext)                                                               \
	X(LLVMArrayType2)                                                                              \
	X(LLVMBuildAShr)                                                                               \
	X(LLVMBuildAdd)                                                                                \
	X(LLVMBuildAlloca)                                                                             \
	X(LLVMBuildAnd)                                                                                \
	X(LLVMBuildBitCast)                                                                            \
	X(LLVMBuildBr)                                                                                 \
	X(LLVMBuildCall2)                                                                              \
	X(LLVMBuildCondBr)                                                                             \
	X(LLVMBuildExtractValue)                                                                       \
	X(LLVMBuildFAdd)                                                                               \
	X(LLVMBuildFCmp)                                                                               \
	X(LLVMBuildFDiv)                                                                               \
	X(LLVMBuildFMul)                                                                               \
	X(LLVMBuildFNeg)                                                                               \
	X(LLVMBuildFPExt)                                                                              \
	X(LLVMBuildFPToSI)                                                                             \
	X(LLVMBuildFPToUI)                                                                             \
	X(LLVMBuildFPTrunc)                                                                            \
	X(LLVMBuildFSub)                                                                               \
	X(LLVMBuildGEP2)                                                                               \
	X(LLVMBuildICmp)                                                                               \
	X(LLVMBuildInsertValue)                                                                        \
	X(LLVMBuildIntCast2)                                                                           \
	X(LLVMBuildLShr)                                                                               \
	X(LLVMBuildLoad2)                                                                              \
	X(LLVMBuildMul)                                                                                \
	X(LLVMBuildNeg)                                                                                \
	X(LLVMBuildNot)                                                                                \
	X(LLVMBuildOr)                                                                                 \
	X(LLVMBuildPhi)                                                                                \
	X(LLVMBuildRet)                                                                                \
	X(LLVMBuildRetVoid)                                                                            \
	X(LLVMBuildSDiv)                                                                               \
	X(LLVMBuildSExt)                                                                               \
	X(LLVMBuildSIToFP)                                                                             \
	X(LLVMBuildSRem)                                                                               \
	X(LLVMBuildShl)                                                                                \
	X(LLVMBuildStore)                                                                              \
	X(LLVMBuildStructGEP2)                                                                         \
	X(LLVMBuildSub)                                                                                \
	X(LLVMBuildTrunc)                                                                              \
	X(LLVMBuildUDiv)                                                                               \
	X(LLVMBuildUIToFP)                                                                             \
	X(LLVMBuildURem)                                                                               \
	X(LLVMBuildUnreachable)                                                                        \
	X(LLVMBuildXor)                                                                                \
	X(LLVMBuildZExt)                                                                               \
	X(LLVMByteOrder)                                                                               \
	X(LLVMConstArray2)                                                                             \
	X(LLVMConstInt)                                                                                \
	X(LLVMConstNamedStruct)                                                                        \
	X(LLVMConstRealOfStringAndSize)                                                                \
	X(LLVMConstStructInContext)                                                                    \
	X(LLVMConstNeg)                                                                                \
	X(LLVMConstNot)                                                                                \
	X(LLVMConstNull)                                                                               \
	X(LLVMContextCreate)                                                                           \
	X(LLVMContextDispose)                                                                          \
	X(LLVMCopyStringRepOfTargetData)                                                               \
	X(LLVMCreateBuilderInContext)                                                                  \
	X(LLVMCreateDIBuilder)                                                                         \
	X(LLVMCreateEnumAttribute)                                                                     \
	X(LLVMCreatePassBuilderOptions)                                                                \
	X(LLVMCreateTargetDataLayout)                                                                  \
	X(LLVMCreateTargetMachine)                                                                     \
	X(LLVMDebugMetadataVersion)                                                                    \
	X(LLVMDIBuilderCreateArrayType)                                                                \
	X(LLVMDIBuilderCreateAutoVariable)                                                             \
	X(LLVMDIBuilderCreateBasicType)                                                                \
	X(LLVMDIBuilderCreateCompileUnit)                                                              \
	X(LLVMDIBuilderCreateDebugLocation)                                                            \
	X(LLVMDIBuilderCreateEnumerationType)                                                          \
	X(LLVMDIBuilderCreateEnumerator)                                                               \
	X(LLVMDIBuilderCreateExpression)                                                               \
	X(LLVMDIBuilderCreateFile)                                                                     \
	X(LLVMDIBuilderCreateFunction)                                                                 \
	X(LLVMDIBuilderCreateLexicalBlock)                                                             \
	X(LLVMDIBuilderCreateMemberType)                                                               \
	X(LLVMDIBuilderCreateParameterVariable)                                                        \
	X(LLVMDIBuilderCreatePointerType)                                                              \
	X(LLVMDIBuilderCreateReplaceableCompositeType)                                                 \
	X(LLVMDIBuilderCreateStructType)                                                               \
	X(LLVMDIBuilderCreateSubroutineType)                                                           \
	X(LLVMDIBuilderFinalize)                                                                       \
	X(LLVMDIBuilderGetOrCreateSubrange)                                                            \
	X(LLVMDIBuilderInsertDbgValueRecordAtEnd)                                                      \
	X(LLVMDIBuilderInsertDeclareRecordAtEnd)                                                       \
	X(LLVMDisposeBuilder)                                                                          \
	X(LLVMDisposeDIBuilder)                                                                        \
	X(LLVMDisposeErrorMessage)                                                                     \
	X(LLVMDisposeMessage)                                                                          \
	X(LLVMDisposeModule)                                                                           \
	X(LLVMDisposePassBuilderOptions)                                                               \
	X(LLVMDisposeTargetData)                                                                       \
	X(LLVMDisposeTargetMachine)                                                                    \
	X(LLVMDoubleTypeInContext)                                                                     \
	X(LLVMFloatTypeInContext)                                                                      \
	X(LLVMFP128TypeInContext)                                                                      \
	X(LLVMFunctionType)                                                                            \
	X(LLVMGetBasicBlockTerminator)                                                                 \
	X(LLVMGetDefaultTargetTriple)                                                                  \
	X(LLVMGetEnumAttributeKindForName)                                                             \
	X(LLVMGetErrorMessage)                                                                         \
	X(LLVMGetFirstInstruction)                                                                     \
	X(LLVMGetHostCPUFeatures)                                                                      \
	X(LLVMGetHostCPUName)                                                                          \
	X(LLVMGetInsertBlock)                                                                          \
	X(LLVMGetIntTypeWidth)                                                                         \
	X(LLVMGetNamedFunction)                                                                        \
	X(LLVMGetParam)                                                                                \
	X(LLVMGetTargetFromTriple)                                                                     \
	X(LLVMGetTypeKind)                                                                             \
	X(LLVMGetUndef)                                                                                \
	X(LLVMHalfTypeInContext)                                                                       \
	X(LLVMInt1TypeInContext)                                                                       \
	X(LLVMInt64TypeInContext)                                                                      \
	X(LLVMInt8TypeInContext)                                                                       \
	X(LLVMIntTypeInContext)                                                                        \
	X(LLVMIsAInstruction)                                                                          \
	X(LLVMMetadataReplaceAllUsesWith)                                                              \
	X(LLVMModuleCreateWithNameInContext)                                                           \
	X(LLVMPointerTypeInContext)                                                                    \
	X(LLVMPositionBuilderAtEnd)                                                                    \
	X(LLVMPositionBuilderBefore)                                                                   \
	X(LLVMPointerSize)                                                                             \
	X(LLVMPrintModuleToString)                                                                     \
	X(LLVMRunPasses)                                                                               \
	X(LLVMSetAlignment)                                                                            \
	X(LLVMSetCurrentDebugLocation2)                                                                \
	X(LLVMSetDataLayout)                                                                           \
	X(LLVMSetGlobalConstant)                                                                       \
	X(LLVMSetInitializer)                                                                          \
	X(LLVMSetLinkage)                                                                              \
	X(LLVMSetNSW)                                                                                  \
	X(LLVMSetNUW)                                                                                  \
	X(LLVMSetSubprogram)                                                                           \
	X(LLVMSetTarget)                                                                               \
	X(LLVMSetUnnamedAddress)                                                                       \
	X(LLVMSetValueName2)                                                                           \
	X(LLVMStructCreateNamed)                                                                       \
	X(LLVMStructSetBody)                                                                           \
	X(LLVMStructTypeInContext)                                                                     \
	X(LLVMTargetMachineEmitToFile)                                                                 \
	X(LLVMTypeOf)                                                                                  \
	X(LLVMValueAsMetadata)                                                                         \
	X(LLVMVectorType)                                                                              \
	X(LLVMVerifyModule)                                                                            \
	X(LLVMVoidTypeInContext)                                                                       \
	X(LLVMInitializeX86TargetInfo)                                                                 \
	X(LLVMInitializeX86Target)                                                                     \
	X(LLVMInitializeX86TargetMC)                                                                   \
	X(LLVMInitializeX86AsmPrinter)                                                                 \
	X(LLVMInitializeX86AsmParser)                                                                  \
	X(LLVMInitializeAArch64TargetInfo)                                                             \
	X(LLVMInitializeAArch64Target)                                                                 \
	X(LLVMInitializeAArch64TargetMC)                                                               \
	X(LLVMInitializeAArch64AsmPrinter)                                                             \
	X(LLVMInitializeAArch64AsmParser)

namespace Rhenium
{
	class DynamicLLVMApi
	{
	public:
		bool EnsureLoaded(std::string& error);
		void InitializeTargets();

#define RHENIUM_DECLARE_LLVM_FUNCTION(name) decltype(&::name) name = nullptr;
		RHENIUM_LLVM_C_API_FUNCTIONS(RHENIUM_DECLARE_LLVM_FUNCTION)
#undef RHENIUM_DECLARE_LLVM_FUNCTION

	private:
		void Load();

		void*          m_library = nullptr;
		std::once_flag m_load_once;
		std::once_flag m_target_once;
		std::string    m_load_error;
	};

	DynamicLLVMApi& LLVM();
}  // namespace Rhenium
