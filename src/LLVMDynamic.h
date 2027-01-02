#pragma once

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/DebugInfo.h>
#include <llvm-c/Error.h>
#include <llvm-c/ErrorHandling.h>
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
	X(LLVMAddTargetDependentFunctionAttr)                                                          \
	X(LLVMABIAlignmentOfType)                                                                      \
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
	X(LLVMBuildExactUDiv)                                                                          \
	X(LLVMBuildExtractElement)                                                                     \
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
	X(LLVMBuildInBoundsGEP2)                                                                       \
	X(LLVMBuildInsertElement)                                                                      \
	X(LLVMBuildInsertValue)                                                                        \
	X(LLVMBuildIntCast2)                                                                           \
	X(LLVMBuildLShr)                                                                               \
	X(LLVMBuildLoad2)                                                                              \
	X(LLVMBuildMemMove)                                                                            \
	X(LLVMBuildMemSet)                                                                             \
	X(LLVMBuildMul)                                                                                \
	X(LLVMBuildNeg)                                                                                \
	X(LLVMBuildNot)                                                                                \
	X(LLVMBuildOr)                                                                                 \
	X(LLVMBuildPhi)                                                                                \
	X(LLVMBuildPtrToInt)                                                                           \
	X(LLVMBuildRet)                                                                                \
	X(LLVMBuildRetVoid)                                                                            \
	X(LLVMBuildSDiv)                                                                               \
	X(LLVMBuildSelect)                                                                             \
	X(LLVMBuildSExt)                                                                               \
	X(LLVMBuildShuffleVector)                                                                      \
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
	X(LLVMConstIntGetSExtValue)                                                                    \
	X(LLVMConstIntGetZExtValue)                                                                    \
	X(LLVMConstNamedStruct)                                                                        \
	X(LLVMConstRealOfStringAndSize)                                                                \
	X(LLVMConstStructInContext)                                                                    \
	X(LLVMConstNeg)                                                                                \
	X(LLVMConstNot)                                                                                \
	X(LLVMConstNull)                                                                               \
	X(LLVMConstVector)                                                                             \
	X(LLVMContextCreate)                                                                           \
	X(LLVMContextDispose)                                                                          \
	X(LLVMContextSetDiagnosticHandler)                                                             \
	X(LLVMCopyStringRepOfTargetData)                                                               \
	X(LLVMCountIncoming)                                                                           \
	X(LLVMCreateBuilderInContext)                                                                  \
	X(LLVMCreateDIBuilder)                                                                         \
	X(LLVMCreateEnumAttribute)                                                                     \
	X(LLVMCreatePassBuilderOptions)                                                                \
	X(LLVMCreateStringAttribute)                                                                   \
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
	X(LLVMDIBuilderCreateVectorType)                                                               \
	X(LLVMDIBuilderFinalize)                                                                       \
	X(LLVMDIBuilderGetOrCreateSubrange)                                                            \
	X(LLVMDIBuilderInsertDbgValueRecordAtEnd)                                                      \
	X(LLVMDIBuilderInsertDeclareRecordAtEnd)                                                       \
	X(LLVMDisposeBuilder)                                                                          \
	X(LLVMDisposeDIBuilder)                                                                        \
	X(LLVMDisposeErrorMessage)                                                                     \
	X(LLVMDisposeMemoryBuffer)                                                                     \
	X(LLVMDisposeMessage)                                                                          \
	X(LLVMDisposeModule)                                                                           \
	X(LLVMDisposePassBuilderOptions)                                                               \
	X(LLVMDisposeTargetData)                                                                       \
	X(LLVMDisposeTargetMachine)                                                                    \
	X(LLVMDoubleTypeInContext)                                                                     \
	X(LLVMFloatTypeInContext)                                                                      \
	X(LLVMFP128TypeInContext)                                                                      \
	X(LLVMFunctionType)                                                                            \
	X(LLVMGetAggregateElement)                                                                     \
	X(LLVMGetArrayLength2)                                                                         \
	X(LLVMGetBasicBlockTerminator)                                                                 \
	X(LLVMGetBufferSize)                                                                           \
	X(LLVMGetBufferStart)                                                                          \
	X(LLVMGetDefaultTargetTriple)                                                                  \
	X(LLVMGetDiagInfoDescription)                                                                  \
	X(LLVMGetDiagInfoSeverity)                                                                     \
	X(LLVMGetEnumAttributeKindForName)                                                             \
	X(LLVMGetErrorMessage)                                                                         \
	X(LLVMGetFirstBasicBlock)                                                                      \
	X(LLVMGetFirstFunction)                                                                        \
	X(LLVMGetFirstInstruction)                                                                     \
	X(LLVMGetFirstUse)                                                                             \
	X(LLVMGetFunctionCallConv)                                                                     \
	X(LLVMGetHostCPUFeatures)                                                                      \
	X(LLVMGetHostCPUName)                                                                          \
	X(LLVMGetIncomingBlock)                                                                        \
	X(LLVMGetIncomingValue)                                                                        \
	X(LLVMGetInlineAsm)                                                                            \
	X(LLVMGetInsertBlock)                                                                          \
	X(LLVMGetInstructionOpcode)                                                                    \
	X(LLVMGetInstructionParent)                                                                    \
	X(LLVMGetIntTypeWidth)                                                                         \
	X(LLVMGetIntrinsicDeclaration)                                                                 \
	X(LLVMGetMDKindIDInContext)                                                                    \
	X(LLVMGetNamedFunction)                                                                        \
	X(LLVMGetNamedGlobal)                                                                          \
	X(LLVMGetNextBasicBlock)                                                                       \
	X(LLVMGetNextFunction)                                                                         \
	X(LLVMGetNextInstruction)                                                                      \
	X(LLVMGetNextUse)                                                                              \
	X(LLVMGetNSW)                                                                                  \
	X(LLVMGetNUW)                                                                                  \
	X(LLVMGetNumOperands)                                                                          \
	X(LLVMGetNumSuccessors)                                                                        \
	X(LLVMGetOperand)                                                                              \
	X(LLVMGetParam)                                                                                \
	X(LLVMGetPoison)                                                                               \
	X(LLVMGetSuccessor)                                                                            \
	X(LLVMGetTargetFromTriple)                                                                     \
	X(LLVMGetTargetName)                                                                           \
	X(LLVMGetTypeKind)                                                                             \
	X(LLVMGetUndef)                                                                                \
	X(LLVMGetUser)                                                                                 \
	X(LLVMGetVersion)                                                                              \
	X(LLVMHalfTypeInContext)                                                                       \
	X(LLVMInstallFatalErrorHandler)                                                                \
	X(LLVMInstructionEraseFromParent)                                                              \
	X(LLVMInt1TypeInContext)                                                                       \
	X(LLVMInt64TypeInContext)                                                                      \
	X(LLVMInt8TypeInContext)                                                                       \
	X(LLVMIntTypeInContext)                                                                        \
	X(LLVMIsAConstantInt)                                                                          \
	X(LLVMIsAInstruction)                                                                          \
	X(LLVMIsAPHINode)                                                                              \
	X(LLVMIsNull)                                                                                  \
	X(LLVMLookupIntrinsicID)                                                                       \
	X(LLVMMDNodeInContext2)                                                                        \
	X(LLVMMDStringInContext2)                                                                      \
	X(LLVMMetadataAsValue)                                                                         \
	X(LLVMMetadataReplaceAllUsesWith)                                                              \
	X(LLVMModuleCreateWithNameInContext)                                                           \
	X(LLVMNormalizeTargetTriple)                                                                   \
	X(LLVMPointerTypeInContext)                                                                    \
	X(LLVMPositionBuilderAtEnd)                                                                    \
	X(LLVMPositionBuilderBefore)                                                                   \
	X(LLVMPointerSize)                                                                             \
	X(LLVMPrintModuleToString)                                                                     \
	X(LLVMReplaceAllUsesWith)                                                                      \
	X(LLVMResetFatalErrorHandler)                                                                  \
	X(LLVMRunPasses)                                                                               \
	X(LLVMSetAlignment)                                                                            \
	X(LLVMSetCurrentDebugLocation2)                                                                \
	X(LLVMSetDataLayout)                                                                           \
	X(LLVMSetFunctionCallConv)                                                                     \
	X(LLVMSetGlobalConstant)                                                                       \
	X(LLVMSetInitializer)                                                                          \
	X(LLVMSetInstructionCallConv)                                                                  \
	X(LLVMSetLinkage)                                                                              \
	X(LLVMSetMetadata)                                                                             \
	X(LLVMSetNSW)                                                                                  \
	X(LLVMSetNUW)                                                                                  \
	X(LLVMSetSubprogram)                                                                           \
	X(LLVMSetTarget)                                                                               \
	X(LLVMSetUnnamedAddress)                                                                       \
	X(LLVMSetValueName2)                                                                           \
	X(LLVMSetVolatile)                                                                             \
	X(LLVMStructCreateNamed)                                                                       \
	X(LLVMStructSetBody)                                                                           \
	X(LLVMStructTypeInContext)                                                                     \
	X(LLVMTargetMachineEmitToFile)                                                                 \
	X(LLVMTargetMachineEmitToMemoryBuffer)                                                         \
	X(LLVMTemporaryMDNode)                                                                         \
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

#define RHENIUM_LLVM_OPTIONAL_RISCV_FUNCTIONS(X)                                                  \
	X(LLVMInitializeRISCVTargetInfo)                                                               \
	X(LLVMInitializeRISCVTarget)                                                                   \
	X(LLVMInitializeRISCVTargetMC)                                                                 \
	X(LLVMInitializeRISCVAsmPrinter)                                                               \
	X(LLVMInitializeRISCVAsmParser)

#define RHENIUM_LLVM_OPTIONAL_WEBASSEMBLY_FUNCTIONS(X)                                             \
	X(LLVMInitializeWebAssemblyTargetInfo)                                                         \
	X(LLVMInitializeWebAssemblyTarget)                                                             \
	X(LLVMInitializeWebAssemblyTargetMC)                                                           \
	X(LLVMInitializeWebAssemblyAsmPrinter)                                                         \
	X(LLVMInitializeWebAssemblyAsmParser)

// LLVM 20+ / 21+ optional GEP no-wrap flag C API functions (`LLVMGEPFlagInBounds = 1`, `NUW = 4`).
#define RHENIUM_LLVM_OPTIONAL_GEP_NOWRAP_FUNCTIONS(X)                                              \
	X(LLVMBuildGEPWithNoWrapFlags)                                                                 \
	X(LLVMGEPSetNoWrapFlags)

namespace Rhenium
{
	class DynamicLLVMApi
	{
	public:
		bool EnsureLoaded(std::string& error);
		bool IsLoaded() const;
		void InitializeTargets();
		bool HasRISCVTarget() const;
		bool HasWebAssemblyTarget() const;
		void RegisterFatalErrorHandler(LLVMFatalErrorHandler handler);
		void ClearFatalErrorHandler();

#ifdef RHENIUM_STATIC_LLVM
#define RHENIUM_DECLARE_LLVM_FUNCTION(name) decltype(&::name) name = &::name;
#else
#define RHENIUM_DECLARE_LLVM_FUNCTION(name) decltype(&::name) name = nullptr;
#endif
		RHENIUM_LLVM_C_API_FUNCTIONS(RHENIUM_DECLARE_LLVM_FUNCTION)
#undef RHENIUM_DECLARE_LLVM_FUNCTION

#if defined(RHENIUM_STATIC_LLVM) && defined(RHENIUM_LLVM_HAS_RISCV)
#define RHENIUM_DECLARE_RISCV_FUNCTION(name) void (*name)(void) = &::name;
#else
#define RHENIUM_DECLARE_RISCV_FUNCTION(name) void (*name)(void) = nullptr;
#endif
		RHENIUM_LLVM_OPTIONAL_RISCV_FUNCTIONS(RHENIUM_DECLARE_RISCV_FUNCTION)
#undef RHENIUM_DECLARE_RISCV_FUNCTION

#if defined(RHENIUM_STATIC_LLVM) && defined(RHENIUM_LLVM_HAS_WEBASSEMBLY)
#define RHENIUM_DECLARE_WEBASSEMBLY_FUNCTION(name) void (*name)(void) = &::name;
#else
#define RHENIUM_DECLARE_WEBASSEMBLY_FUNCTION(name) void (*name)(void) = nullptr;
#endif
		RHENIUM_LLVM_OPTIONAL_WEBASSEMBLY_FUNCTIONS(RHENIUM_DECLARE_WEBASSEMBLY_FUNCTION)
#undef RHENIUM_DECLARE_WEBASSEMBLY_FUNCTION

		using BuildGEPWithNoWrapFlagsFn = LLVMValueRef (*)(
			LLVMBuilderRef,
			LLVMTypeRef,
			LLVMValueRef,
			LLVMValueRef*,
			unsigned,
			const char*,
			unsigned
		);
		using GEPSetNoWrapFlagsFn = void (*)(LLVMValueRef, unsigned);
#ifdef RHENIUM_STATIC_LLVM
		BuildGEPWithNoWrapFlagsFn LLVMBuildGEPWithNoWrapFlags = &::LLVMBuildGEPWithNoWrapFlags;
		GEPSetNoWrapFlagsFn       LLVMGEPSetNoWrapFlags       = &::LLVMGEPSetNoWrapFlags;
#else
		BuildGEPWithNoWrapFlagsFn LLVMBuildGEPWithNoWrapFlags = nullptr;
		GEPSetNoWrapFlagsFn       LLVMGEPSetNoWrapFlags       = nullptr;
#endif

	private:
#ifndef RHENIUM_STATIC_LLVM
		void Load();

		void*          m_library = nullptr;
		std::once_flag m_load_once;
		std::string    m_load_error;
#endif
		std::once_flag        m_target_once;
		std::mutex            m_fatal_mutex;
		LLVMFatalErrorHandler m_pending_fatal_handler = nullptr;
		bool                  m_fatal_installed       = false;
	};

	DynamicLLVMApi& LLVM();
}  // namespace Rhenium
