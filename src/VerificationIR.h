#pragma once

#include "Source.h"

#include <cstdint>
#include <limits>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	struct Module;
	struct SemanticModel;

	template<typename Tag>
	struct VerificationId
	{
		std::uint32_t value = std::numeric_limits<std::uint32_t>::max();

		static constexpr VerificationId Invalid() { return {}; }
		static constexpr VerificationId FromIndex(std::uint32_t index)
		{
			return VerificationId{index};
		}

		constexpr bool IsValid() const
		{
			return value != std::numeric_limits<std::uint32_t>::max();
		}
		constexpr explicit operator bool() const { return IsValid(); }
		constexpr bool operator==(VerificationId other) const { return value == other.value; }
		constexpr bool operator!=(VerificationId other) const { return value != other.value; }
		constexpr bool operator<(VerificationId other) const { return value < other.value; }
	};

	struct FunctionIdTag;
	struct SymbolIdTag;
	struct BlockIdTag;
	struct ValueIdTag;
	struct PlaceIdTag;
	struct RegionIdTag;
	struct TypeIdTag;
	struct StringIdTag;
	struct OriginIdTag;
	struct InstructionIdTag;

	using FunctionId    = VerificationId<FunctionIdTag>;
	using SymbolId      = VerificationId<SymbolIdTag>;
	using BlockId       = VerificationId<BlockIdTag>;
	using ValueId       = VerificationId<ValueIdTag>;
	using PlaceId       = VerificationId<PlaceIdTag>;
	using RegionId      = VerificationId<RegionIdTag>;
	using VerificationTypeId = VerificationId<TypeIdTag>;
	using VerificationStringId = VerificationId<StringIdTag>;
	using OriginId      = VerificationId<OriginIdTag>;
	using InstructionId = VerificationId<InstructionIdTag>;

	enum class VerificationTypeKind : std::uint8_t
	{
		Error,
		UntypedInteger,
		UntypedFloat,
		Void,
		Bool,
		Integer,
		Float,
		Vector,
		VectorMask,
		Array,
		DynamicArray,
		Slice,
		Pointer,
		Enum,
		Struct,
		Union,
	};

	struct VerificationType
	{
		VerificationTypeKind kind         = VerificationTypeKind::Error;
		VerificationTypeId   element;
		VerificationStringId name;
		std::uint64_t         array_length = 0;
		std::uint64_t         byte_size    = 0;
		std::uint32_t         bit_width    = 0;
		bool                  is_signed    = false;
		bool                  is_const     = false;
		bool                  is_secret    = false;

		bool operator==(const VerificationType& other) const
		{
			return kind == other.kind && element == other.element && name == other.name
			    && array_length == other.array_length && byte_size == other.byte_size
			    && bit_width == other.bit_width && is_signed == other.is_signed
			    && is_const == other.is_const && is_secret == other.is_secret;
		}
	};

	enum class OriginKind : std::uint8_t
	{
		Module,
		Function,
		Global,
		Contract,
		Statement,
		Expression,
		Synthesized,
	};

	struct VerificationOrigin
	{
		SourceSpan span;
		OriginId   parent;
		OriginKind kind = OriginKind::Synthesized;
	};

	enum class VerificationSymbolKind : std::uint8_t
	{
		Parameter,
		Local,
		RangeVariable,
		Global,
		EntrySnapshot,
		Quantifier,
	};

	struct VerificationSymbol
	{
		VerificationStringId name;
		VerificationTypeId   type;
		OriginId             origin;
		PlaceId              place;
		PlaceId              snapshot_of;
		VerificationSymbolKind kind = VerificationSymbolKind::Local;
		bool                    is_mutable = false;
		bool                    noalias    = false;
		bool                    out        = false;
	};

	enum class VerificationPlaceKind : std::uint8_t
	{
		Scalar,
		Aggregate,
		Slice,
		Pointer,
	};

	struct VerificationPlace
	{
		SymbolId              symbol;
		VerificationTypeId    type;
		RegionId              region;
		OriginId              origin;
		PlaceId               parent;
		std::uint32_t         field_index = std::numeric_limits<std::uint32_t>::max();
		VerificationPlaceKind kind        = VerificationPlaceKind::Scalar;
		bool                  is_mutable  = false;
	};

	enum class VerificationRegionKind : std::uint8_t
	{
		None,
		Global,
		Parameter,
		Automatic,
		Unknown,
	};

	struct VerificationRegion
	{
		VerificationRegionKind kind                    = VerificationRegionKind::None;
		SymbolId               root;
		RegionId               parent;
		OriginId               origin;
		bool                   has_const_element_range = false;
		std::uint64_t          const_element_min_mag   = 0;
		bool                   const_element_min_neg   = false;
		std::uint64_t          const_element_max_mag   = 0;
		bool                   const_element_max_neg   = false;
	};

	enum class VerificationEffectKind : std::uint8_t
	{
		ReadRegion,
		WritePlace,
		WriteRegion,
		Observable,
		UnknownWrite,
	};

	struct VerificationEffect
	{
		VerificationEffectKind kind = VerificationEffectKind::UnknownWrite;
		PlaceId                place;
		RegionId               region;
	};

	// Checked and wrapping arithmetic deliberately have different operation
	// kinds.  Arithmetic mode is therefore local, immutable IR data rather than
	// mutable prover state.
	enum class VerificationOperation : std::uint8_t
	{
		Invalid,
		Parameter,
		IntegerConstant,
		FloatConstant,
		BoolConstant,
		NullConstant,
		ByteStringConstant,
		StringConstant,
		Load,
		Store,
		AllocateAutomatic,
		AllocationFailed,
		Length,
		Index,
		SubSlice,
		BitExtract,
		Member,
		Convert,
		FloatingConvert,
		FloatToInt,
		FloatingIsFinite,
		FloatingTrunc,
		FloatingFloor,
		FloatingCeil,
		FloatingRound,
		RawPointer,
		WideLoad,
		WideStore,
		CountTrailingZeros,
		CountLeadingZeros,
		PopCount,
		ByteSwap,
		BitReverse,
		RotateLeft,
		RotateRight,
		BitExtractBits,
		BitDeposit,
		CarrylessMul,
		AddWithCarry,
		SubWithBorrow,
		MulWide,
		MulHigh,
		ConstantTimeSelect,
		Prefetch,
		CpuHas,
		Declassify,
		SimdMismatch16,
		VectorSplat,
		VectorConstruct,
		VectorExtract,
		VectorInsert,
		VectorLoad,
		VectorStore,
		VectorSaturatingAdd,
		VectorSaturatingSub,
		VectorMin,
		VectorMax,
		VectorAbs,
		VectorAbsDiff,
		VectorAvg,
		VectorFma,
		VectorCast,
		VectorWidenLo,
		VectorWidenHi,
		VectorNarrowSat,
		VectorNarrowTrunc,
		VectorBitcast,
		VectorSelect,
		VectorMoveMask,
		VectorAny,
		VectorAll,
		VectorMaskFirst,
		VectorMaskFromBits,
		VectorShuffle,
		VectorTableLookup,
		VectorZipLo,
		VectorZipHi,
		VectorUnzipLo,
		VectorUnzipHi,
		VectorShiftLanesLeft,
		VectorShiftLanesRight,
		VectorHorizontalSum,
		VectorHorizontalSumWide,
		VectorHorizontalMin,
		VectorHorizontalMax,
		VectorSad,
		VectorDot,
		FloatingNegate,
		FloatingAdd,
		FloatingSubtract,
		FloatingMultiply,
		FloatingDivide,
		FloatingEqual,
		FloatingNotEqual,
		FloatingLess,
		FloatingLessEqual,
		FloatingGreater,
		FloatingGreaterEqual,
		LogicalNot,
		BitNot,
		CheckedNegate,
		WrappingNegate,
		CheckedAdd,
		WrappingAdd,
		CheckedSubtract,
		WrappingSubtract,
		CheckedMultiply,
		WrappingMultiply,
		Divide,
		Remainder,
		BitAnd,
		BitOr,
		BitXor,
		CheckedShiftLeft,
		WrappingShiftLeft,
		ShiftRight,
		Equal,
		NotEqual,
		Less,
		LessEqual,
		Greater,
		GreaterEqual,
		SpecCall,
		LemmaCall,
		Forall,
		Call,
		Phi,
		Assume,
		Assert,
		EnsuresCheck,
		ReturnResult,
		EnsuresClause,
		TerminationCheck,
		LoopInvariant,
		RangeHasNext,
		RangeElement,
		LookupTable,
		ConstructAggregate,
		ConstructUnion,
		UnionTag,
		UnionPayload,
		StructInvariant,
		RefinementCheck,
		Discard,
		SimdMismatch32,
	};

	enum class VerificationInvariantRole : std::uint8_t
	{
		None,
		Assume,
		Entry,
		BackEdge,
		ContinueEdge,
		StructCheck,
		RefinementCheck,
	};

	struct VerificationValue
	{
		VerificationTypeId type;
		InstructionId      definition;
		OriginId           origin;
	};

	struct VerificationPhiInput
	{
		BlockId predecessor;
		ValueId value;
	};

	struct VerificationInstruction
	{
		VerificationOperation operation = VerificationOperation::Invalid;
		BlockId               block;
		InstructionId         next;
		ValueId               result;
		VerificationTypeId     type;
		OriginId               origin;
		PlaceId                place;
		RegionId               region;
		FunctionId             callee;
		BlockId                sub_block;
		VerificationStringId   member;
		std::uint32_t          first_operand   = 0;
		std::uint32_t          operand_count   = 0;
		std::uint32_t          first_phi_input = 0;
		std::uint32_t          phi_input_count = 0;
		std::uint32_t          first_effect    = 0;
		std::uint32_t          effect_count    = 0;
		std::uint64_t          immediate       = 0;
		VerificationInvariantRole invariant_role = VerificationInvariantRole::None;
		bool                   in_wrapping            = false;
		bool                   in_unsafe              = false;
		bool                   is_augmented_assignment = false;
		bool                   immediate_negative     = false;
	};

	enum class VerificationEdgeKind : std::uint8_t
	{
		Normal,
		True,
		False,
		Case,
		Default,
		Break,
		Continue,
		Goto,
	};

	struct VerificationEdge
	{
		BlockId             from;
		BlockId             to;
		ValueId             condition;
		OriginId            origin;
		VerificationEdgeKind kind                = VerificationEdgeKind::Normal;
		std::uint64_t        case_lower          = 0;
		std::uint64_t        case_upper          = 0;
		bool                 case_lower_negative = false;
		bool                 case_upper_negative = false;
	};

	enum class VerificationTerminatorKind : std::uint8_t
	{
		Invalid,
		Jump,
		Branch,
		Switch,
		Return,
		Unreachable,
	};

	struct VerificationTerminator
	{
		VerificationTerminatorKind kind = VerificationTerminatorKind::Invalid;
		ValueId                    value;
		OriginId                   origin;
		std::uint32_t              first_edge = 0;
		std::uint32_t              edge_count = 0;
		bool                       diagnose_impossible = false;
	};

	struct VerificationBlock
	{
		VerificationStringId name;
		OriginId             origin;
		InstructionId        first_instruction;
		InstructionId        last_instruction;
		VerificationTerminator terminator;
	};

	struct VerificationString
	{
		std::uint32_t offset = 0;
		std::uint32_t length = 0;
	};

	struct VerificationEnum
	{
		VerificationStringId name;
		VerificationTypeId   type;
		OriginId             origin;
		std::uint32_t        first_case = 0;
		std::uint32_t        case_count = 0;
	};

	struct VerificationFunction
	{
		FunctionId             id;
		VerificationStringId   name;
		VerificationTypeId     return_type;
		OriginId               origin;
		BlockId                entry;
		BlockId                ensures_block;
		std::vector<VerificationSymbol>      symbols;
		std::vector<VerificationPlace>       places;
		std::vector<VerificationRegion>      regions;
		std::vector<VerificationBlock>       blocks;
		std::vector<VerificationInstruction> instructions;
		std::vector<VerificationValue>       values;
		std::vector<ValueId>                  operands;
		std::vector<VerificationPhiInput>    phi_inputs;
		std::vector<VerificationEffect>      effects;
		std::vector<VerificationEdge>        edges;
		std::vector<PlaceId>                 address_taken_places;
		std::vector<std::pair<RegionId, RegionId>> region_alias_edges;
		std::vector<RegionId>                unknown_alias_regions;
		std::vector<bool>                    out_param_fields_known;
		std::vector<std::uint64_t>           out_param_written_masks;
		std::vector<std::string>             target_features;
		bool                                  is_extern = false;
		bool                                  is_imported = false;
		bool                                  is_export = false;
		bool                                  is_spec = false;
		bool                                  is_lemma = false;
		bool                                  is_global_initializer = false;
		bool                                  is_contract_pure = false;
		bool                                  has_explicit_ensures = false;
		bool                                  has_explicit_modifies = false;
		std::vector<std::uint8_t>             modifies_params;

		bool ModifiesParam(std::size_t index) const
		{
			return !has_explicit_modifies
			    || (index < modifies_params.size() && modifies_params[index] != 0);
		}
	};

	struct VerificationModule
	{
		VerificationStringId             name;
		OriginId                        origin;
		std::vector<char>                string_bytes;
		std::vector<VerificationString>  strings;
		std::vector<VerificationType>    types;
		std::vector<VerificationOrigin>  origins;
		std::vector<VerificationEnum>    enums;
		std::vector<std::uint64_t>       enum_case_values;
		std::vector<VerificationFunction> functions;

		std::string_view String(VerificationStringId id) const;
	};

	struct VerificationBuildResult
	{
		VerificationModule     module;
		std::vector<Diagnostic> diagnostics;
	};

	struct VerificationIRIssue
	{
		SourceSpan  span;
		std::string message;
	};

	VerificationBuildResult BuildVerificationIR(const Module& module, const SemanticModel& model);
	std::vector<VerificationIRIssue> VerifyVerificationIR(const VerificationModule& module);
	std::string DumpVerificationIR(const VerificationModule& module);
}  // namespace Rhenium
