#pragma once

#include "AST.h"
#include "ModuleInterface.h"
#include "Source.h"
#include "VerificationProver.h"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace Rhenium
{
	struct Type
	{
		enum class Kind
		{
			Error,
			UntypedInteger,
			UntypedFloat,
			Null,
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

		Kind                  kind         = Kind::Error;
		std::uint32_t         bit_width    = 0;
		bool                  is_signed    = false;
		bool                  is_const     = false;
		bool                  is_secret    = false;
		std::uint64_t         array_length = 0;
		std::string           name;
		std::string           refinement;
		std::shared_ptr<Type> element;

		Type WithoutRefinement() const
		{
			Type copy = *this;
			copy.refinement.clear();
			return copy;
		}

		Type WithSecret(bool secret_flag) const
		{
			Type copy = *this;
			copy.is_secret = secret_flag;
			return copy;
		}

		Type WithoutSecret() const { return WithSecret(false); }

		static Type Error();
		static Type UntypedInteger();
		static Type UntypedFloat();
		static Type Null();
		static Type Void();
		static Type Bool();
		static Type Integer(std::uint32_t width, bool is_signed, std::string name = {});
		static Type Float(std::uint32_t width);
		static Type Vector(Type element, std::uint64_t lanes);
		static Type VectorMask(std::uint64_t lanes);
		static Type Array(Type element, std::uint64_t length);
		static Type DynamicArray(Type element);
		static Type Slice(Type element, bool is_const);
		static Type Pointer(Type element, bool is_const);
		static Type Enumeration(std::string name, Type underlying);
		static Type Structure(std::string name);
		static Type TaggedUnion(std::string name);

		static std::optional<Type> ParseBuiltinVectorTypeName(std::string_view name);

		bool IsError() const { return kind == Kind::Error; }
		bool IsInteger() const { return kind == Kind::Integer || kind == Kind::UntypedInteger; }
		bool IsConcreteInteger() const { return kind == Kind::Integer; }
		bool IsFloat() const { return kind == Kind::Float || kind == Kind::UntypedFloat; }
		bool IsConcreteFloat() const { return kind == Kind::Float; }
		bool IsUnsignedInteger() const { return kind == Kind::Integer && !is_signed; }
		bool IsVector() const { return kind == Kind::Vector; }
		bool IsVectorMask() const { return kind == Kind::VectorMask; }
		bool IsIntegerVector() const
		{
			return kind == Kind::Vector && element && element->IsConcreteInteger();
		}
		bool IsFloatVector() const
		{
			return kind == Kind::Vector && element && element->IsConcreteFloat();
		}
		bool IsSequence() const
		{
			return kind == Kind::Array || kind == Kind::DynamicArray || kind == Kind::Slice;
		}
		std::string ToString() const;
		bool        operator==(const Type& other) const;
		bool        operator!=(const Type& other) const { return !(*this == other); }
	};

	struct Interval
	{
		bool          known = false;
		std::uint64_t lower = 0;
		std::uint64_t upper = 0;

		static Interval Unknown() { return {}; }
		static Interval Exact(std::uint64_t value) { return Interval{true, value, value}; }
	};

	struct SignedConstant
	{
		bool         known = false;
		std::int64_t value = 0;

		static SignedConstant Unknown() { return {}; }
		static SignedConstant Exact(std::int64_t value) { return SignedConstant{true, value}; }
	};

	struct ExpressionInfo
	{
		Type           type;
		Interval       interval;
		SignedConstant signed_constant;
		const void*         symbol        = nullptr;
		std::optional<bool> comptime_bool = std::nullopt;
		bool                is_wrapping     = false;
		bool                is_lvalue          = false;
		bool                is_mutable         = false;
		bool                is_builtin_call    = false;
		bool                is_type_conversion = false;
	};

	struct ParameterSymbol
	{
		std::string   name;
		Type          type;
		const void*   symbol                 = nullptr;
		bool          noalias                = false;
		bool          out                    = false;
		bool          is_consume             = false;
		bool          is_const               = false;
		bool          out_fields_known       = false;
		std::uint64_t out_written_field_mask = ~std::uint64_t{0};
	};

	struct FunctionSymbol
	{
		enum class ContractPurity : std::uint8_t
		{
			Unknown,
			Checking,
			Pure,
			Impure,
		};

		const FunctionDecl*          declaration = nullptr;
		std::string                  name;
		Type                         return_type;
		std::vector<ParameterSymbol> parameters;
		const void*                  result_symbol   = nullptr;
		bool                         is_pub          = false;
		bool                         is_must_use     = false;
		bool                         is_imported     = false;
		bool                         is_extern       = false;
		bool                         is_unsafe       = false;
		bool                         is_spec         = false;
		bool                         is_lemma        = false;
		ExportLinkage                export_linkage  = ExportLinkage::None;
		std::string                  origin_module;
		std::string                  link_name;
		ContractPurity               contract_purity = ContractPurity::Unknown;
		bool                         has_modifies    = false;
		std::vector<std::uint8_t>    modifies_params;
		bool                         has_reads       = false;
		std::vector<std::uint8_t>    reads_params;
		std::unordered_set<const void*> reads_globals;
		std::vector<std::string>        target_features;
		bool                            has_decreases = false;

		bool ModifiesParam(std::size_t index) const
		{
			return index < modifies_params.size() && modifies_params[index] != 0;
		}
		bool ReadsParam(std::size_t index) const
		{
			return !has_reads || (index < reads_params.size() && reads_params[index] != 0);
		}
	};

	struct GlobalSymbol
	{
		const GlobalDecl* declaration = nullptr;
		std::string       name;
		Type              type;
		const void*       symbol      = nullptr;
		bool              is_pub      = false;
		bool              is_imported = false;
		std::string       origin_module;
		std::string       link_name;
	};

	struct EnumSymbol
	{
		const EnumDecl*                                declaration = nullptr;
		std::string                                    name;
		Type                                           type;
		std::unordered_map<std::string, std::uint64_t> cases;
		bool                                           is_pub      = false;
		bool                                           is_must_use = false;
		bool                                           is_imported = false;
		std::string                                    origin_module;
	};

	struct StructFieldSymbol
	{
		std::string   name;
		Type          type;
		std::uint32_t index    = 0;
		std::uint64_t offset   = 0;
		bool          is_const = false;
	};

	struct StructSymbol
	{
		const StructDecl*                             declaration = nullptr;
		std::string                                   name;
		Type                                          type;
		std::vector<StructFieldSymbol>                fields;
		std::unordered_map<std::string, std::uint32_t> field_indices;
		std::uint64_t                                 size                = 0;
		std::uint64_t                                 align               = 0;
		bool                                          layout_valid        = false;
		bool                                          has_invariants      = false;
		bool                                          contains_invariants = false;
		bool                                          contains_secret     = false;
		bool                                          is_consume          = false;
		bool                                          is_opaque           = false;
		bool                                          is_pub              = false;
		bool                                          is_must_use         = false;
		bool                                          is_imported         = false;
		std::string                                   origin_module;
	};

	struct UnionVariantSymbol
	{
		std::string   name;
		Type          type;
		std::uint32_t tag = 0;
	};

	struct UnionSymbol
	{
		const UnionDecl*                              declaration = nullptr;
		std::string                                   name;
		Type                                          type;
		std::vector<UnionVariantSymbol>               variants;
		std::unordered_map<std::string, std::uint32_t> variant_indices;
		std::uint32_t                                 tag_bit_width       = 8;
		std::uint64_t                                 payload_size        = 0;
		std::uint64_t                                 payload_align       = 1;
		std::uint64_t                                 payload_offset      = 0;
		std::uint64_t                                 size                = 0;
		std::uint64_t                                 align               = 1;
		bool                                          layout_valid        = false;
		bool                                          contains_invariants = false;
		bool                                          contains_consume    = false;
		bool                                          contains_secret     = false;
		bool                                          is_pub              = false;
		bool                                          is_must_use         = false;
		bool                                          is_imported         = false;
		std::string                                   origin_module;
	};

	struct TypeAliasSymbol
	{
		const TypeAliasDecl* declaration = nullptr;
		std::string          name;
		Type                 base_type;
		Type                 resolved_type;
		std::string          parent_refinement;
		bool                 has_predicate = false;
		bool                 is_must_use   = false;
		bool                 is_pub        = false;
		bool                 is_imported   = false;
		std::string          origin_module;
		std::uint8_t         resolve_state = 0;
	};

	struct UnionMatchArmInfo
	{
		std::uint32_t tag            = 0;
		bool          has_payload    = false;
		std::string   binding_name;
		const void*   binding_symbol = nullptr;
		Type          payload_type;
	};

	struct CheckOptions
	{
		bool                                  forbid_abort_alloc = false;
		std::optional<std::uint64_t>          max_stack_bytes;
		std::unordered_map<std::string, bool> cfg_flags;
		std::vector<std::string>              target_features;
	};

	struct SemanticModel
	{
		std::unordered_map<const Expr*, ExpressionInfo> expressions;
		std::unordered_map<const Stmt*, Type>           statement_types;
		std::unordered_map<const Stmt*, const Stmt*>    jump_targets;
		std::unordered_map<const Stmt*, std::vector<std::optional<UnionMatchArmInfo>>>
		                                                union_match_arms;
		std::unordered_map<std::string, FunctionSymbol> functions;
		std::unordered_map<std::string, std::uint64_t>  function_stack_bytes;
		std::unordered_map<std::string, GlobalSymbol>   globals;
		std::unordered_map<std::string, EnumSymbol>     enums;
		std::unordered_map<std::string, StructSymbol>   structs;
		std::unordered_map<std::string, UnionSymbol>    unions;
		std::unordered_map<std::string, TypeAliasSymbol> type_aliases;
		std::unordered_map<std::string, std::string>    import_aliases;
		std::unordered_map<const Expr*, std::string>    resolved_calls;
		std::unordered_map<const Expr*, std::string>    resolved_globals;
		std::vector<std::shared_ptr<LoadedModuleInterface>> imported_modules;
		std::vector<Diagnostic>                         diagnostics;
		ProofCertificate                                proof_certificate;
		KernelVerifyResult                              kernel_result;
		std::vector<FunctionProofExplain>               proof_function_reports;
		bool                                            type_checked   = false;
		bool                                            proof_checked  = false;
		bool                                            proof_complete = false;

		const ExpressionInfo* Get(const Expr* expression) const;
		ExpressionInfo*       Get(const Expr* expression);
	};

	inline bool IsUnshadowedBuiltinCall(
		const SemanticModel& model,
		const Expr*          expr,
		std::string_view     builtin_name
	)
	{
		if (!expr || expr->kind != Expr::Kind::Call || !expr->first
		    || expr->first->kind != Expr::Kind::Name || expr->first->text != builtin_name)
			return false;
		const ExpressionInfo* info = model.Get(expr);
		return info && info->is_builtin_call;
	}

	class TypeChecker
	{
	public:
		SemanticModel Check(
			const Module&                                       module,
			std::vector<std::shared_ptr<LoadedModuleInterface>> imports = {},
			const CheckOptions&                                 options = {}
		);

	private:
		struct Variable
		{
			Type                type;
			const void*         symbol        = nullptr;
			bool                is_mutable    = false;
			std::uint32_t       decl_scope    = 0;
			std::optional<bool> comptime_bool = std::nullopt;
		};

		struct LifetimeEdge
		{
			const void*   dst          = nullptr;
			const void*   src          = nullptr;
			std::uint32_t floor_depth  = 0;
			SourceSpan    span;
			bool          is_return    = false;
			bool          through_view = false;
		};

		struct OriginEdge
		{
			const void*   dst                   = nullptr;
			const void*   src                   = nullptr;
			std::uint32_t order                 = 0;
			bool          is_store_into_storage = false;
			bool          is_store_through      = false;
			std::uint32_t defer_scope_depth     = 0;
		};

		struct FrameAccess
		{
			std::vector<const void*> direct_roots;
			std::uint32_t            decl_order           = 0;
			std::uint32_t            order                = 0;
			std::uint32_t            defer_scope_depth    = 0;
			SourceSpan               span;
			bool                     is_defer             = false;
			bool                     is_write             = false;
			bool                     requires_out_or_view = false;
			bool                     through_view         = false;
		};

		struct DisjointCallRecord
		{
			const Expr*           call              = nullptr;
			const FunctionSymbol* function          = nullptr;
			std::uint32_t         order             = 0;
			std::uint32_t         defer_scope_depth = 0;
			bool                  is_defer          = false;
		};

		enum class LinearState : std::uint8_t
		{
			Live,
			Deferred,
			Consumed,
			Borrowed,
			SinkParam,
		};

		struct LinearBinding
		{
			std::string   name;
			Type          type;
			SourceSpan    span;
			std::uint32_t decl_scope  = 0;
			std::uint32_t defer_scope = 0;
			LinearState   state       = LinearState::Live;
		};

		struct GotoLinearSnapshot
		{
			const Stmt*                                    target = nullptr;
			SourceSpan                                     span;
			std::string                                    label_name;
			std::unordered_map<const void*, LinearBinding> states;
		};

		struct ConstExtentValue
		{
			std::uint64_t value     = 0;
			std::uint32_t bit_width = 0;  // 0 = untyped ideal integer
			bool          is_signed = false;
		};

		Type                           ResolveType(const TypeSyntax& syntax);
		Type                           ResolveTypeAlias(const std::string& key);
		Type                           ResolveLocalType(const Stmt& statement);
		std::optional<ConstExtentValue> EvaluateConstExtentTyped(
			const Expr&                      expr,
			std::unordered_set<const void*>& visiting,
			bool                             allow_locals = true
		);
		std::optional<std::uint64_t> EvaluateConstExtent(
			const Expr&                      expr,
			std::unordered_set<const void*>& visiting
		);
		void           ComputeInferredGlobalReads();
		void           DeclareTopLevel(
			const Module&      module,
			const std::string& import_alias  = {},
			const std::string& origin_module = {}
		);
		void           ValidatePublicVisibility(const Module& module);
		void           ComputeContractPurity();
		bool           ComputeContractPurity(FunctionSymbol& function);
		bool           ContractExpressionsArePure(const Expr* expression);
		bool           ContractStatementsArePure(const Stmt* statement);
		void           CheckFunction(
			const FunctionDecl& function,
			const std::string&  symbol_key = {}
		);
		void           CollectJumps(const Stmt& statement, bool label_allowed);
		void           ValidateJumps(const FunctionDecl& function);
		void           CheckStatement(const Stmt& statement);
		ExpressionInfo CheckExpression(const Expr& expression, const Type* expected = nullptr);
		ExpressionInfo CheckCall(const Expr& expression, const Type* expected);
		ExpressionInfo CheckBinary(const Expr& expression, const Type* expected);
		ExpressionInfo CheckMember(const Expr& expression, const Type* expected);
		ExpressionInfo CheckCompoundLiteral(const Expr& expression, const Type* expected);
		void           CheckStructInvariants(
			const Module&      module,
			const std::string& import_alias = {}
		);
		void           CheckTypeAliases(
			const Module&      module,
			const std::string& import_alias = {}
		);
		void           ValidateOldSubtree(const Expr* expression);
		bool           TypeContainsInvariants(const Type& type) const;
		bool           TypeContainsNonZeroEnum(const Type& type) const;
		bool           TypeHasRefinementPredicate(const Type& type) const;
		bool           TypeIsMustUse(const Type& type) const;
		bool           TypeContainsSlice(const Type& type) const;
		bool           TypeContainsSliceThroughPointers(const Type& type) const;
		bool           TypeContainsSliceOrPointer(const Type& type) const;
		bool           TypeContainsMutableViewOrPointer(const Type& type) const;
		bool           TypeContainsConsume(const Type& type) const;
		bool           TypeContainsSecret(const Type& type) const;
		bool           TypeContainsFloat(const Type& type) const;
		bool           TypeContainsRefinementPredicate(const Type& type) const;
		bool           TypesMatchRefinementCompat(
			const Type& value_type,
			const Type& target_type,
			bool        allow_weaken_readonly
		) const;
		void           RegisterLinearBinding(
			const void*       symbol,
			std::string       name,
			Type              type,
			SourceSpan        span,
			std::uint32_t     decl_scope,
			LinearState       initial_state
		);
		void           ConsumeLinearExpr(const Expr& expression);
		void           CheckLinearExitScope(
			std::uint32_t     scope_depth,
			const SourceSpan& span,
			const char*       context
		);
		void           CheckLinearReturn(const SourceSpan& span);
		void           CheckLinearLoopExit(
			std::uint32_t     loop_scope_depth,
			const SourceSpan& span,
			const char*       keyword
		);
		std::uint32_t  CurrentScopeDepth() const;
		void           CollectExprLifetimeSources(
			const Expr&               expression,
			std::vector<const void*>& sources,
			std::uint32_t&            floor_depth
		) const;
		void           RecordViewFlow(
			const void*       dst,
			const Expr&       source_expr,
			const SourceSpan& span,
			bool              is_return,
			bool              through_view = false
		);
		void           RecordOriginFlow(
			const void* dst_root,
			const Expr* source_expr,
			const Expr* target_expr           = nullptr,
			bool        through_view          = false,
			bool        is_store_into_storage = false
		);
		void           RecordSliceOriginFlow(const void* dst_root, const Expr* source_expr);
		void           PoisonSliceOrigin(const void* dst_root);
		void           RecordFrameAccess(
			const Expr*       target_expr,
			const SourceSpan& span,
			bool              is_write,
			bool              requires_out_or_view = false,
			bool              through_view         = false
		);
		void           ValidateLifetimes();
		void           ValidateFrames();
		void           SpecializeIdealFloat(const Expr& expression, const Type& target);
		struct ConstantRange
		{
			std::uint64_t lower          = 0;
			std::uint64_t upper          = 0;
			bool          lower_negative = false;
			bool          upper_negative = false;
		};

		ExpressionInfo               CheckLookupTable(const Expr& expression, const Type* expected);
		std::optional<ConstantRange> CheckConstantPattern(
			const Expr&        expression,
			const Type*        expected,
			const std::string& context
		);
		bool MakeAssignable(
			const Expr&        expression,
			ExpressionInfo&    value,
			const Type&        target,
			const std::string& context
		);
		bool SpecializeIdealInteger(
			const Expr&        expression,
			const Type&        target,
			const std::string& context
		);
		bool RequireConcreteInteger(
			const Expr&        expression,
			ExpressionInfo&    value,
			const std::string& context
		);
		bool ValidateGlobalConstant(
			const Expr&                            expression,
			const std::unordered_set<std::string>& initialized_globals
		);
		void CheckCallDisjointness(
			const Expr&                                                          call,
			const FunctionSymbol&                                                function,
			const std::unordered_map<const void*, std::unordered_set<const void*>>*
				override_origins = nullptr,
			const std::unordered_map<const void*, std::unordered_set<const void*>>*
				override_slice_origins = nullptr
		);
		void ValidateBackedgeDisjointness();
		void ValidateLinearGotos();
		void AnalyzeStackBudgets(const Module& module);
		void AnalyzeTerminationCycles(const Module& module);
		void AddError(
			const SourceSpan&  span,
			const std::string& message,
			const std::string& detail = {}
		);
		const Variable* LookupVariable(const std::string& name) const;
		void            PushScope();
		void            PopScope();

		SemanticModel                                          m_model;
		CheckOptions                                           m_check_options;
		std::vector<std::unordered_map<std::string, Variable>> m_scopes;
		std::unordered_map<const void*, std::uint32_t>         m_var_decl_scope;
		std::unordered_map<const void*, std::uint32_t>         m_var_decl_order;
		std::unordered_set<const void*>                        m_local_arrays;
		std::unordered_map<const void*, std::uint32_t>         m_var_lifetime;
		std::unordered_map<const void*, std::uint32_t>         m_var_min_pointee_scope;
		std::unordered_map<const void*, std::uint32_t>         m_var_min_pointee_order;
		std::vector<LifetimeEdge>                              m_lifetime_edges;
		std::vector<OriginEdge>                                m_origin_edges;
		std::vector<OriginEdge>                                m_slice_origin_edges;
		std::vector<FrameAccess>                               m_frame_accesses;
		std::vector<DisjointCallRecord>                        m_disjoint_calls;
		std::unordered_set<const Expr*>                        m_reported_disjoint_calls;
		std::unordered_map<const Stmt*, std::uint32_t>         m_label_order;
		std::vector<std::pair<const Stmt*, std::uint32_t>>     m_goto_orders;
		std::vector<std::pair<std::uint32_t, std::uint32_t>>   m_backedge_ranges;
		std::vector<std::pair<std::uint32_t, std::uint32_t>>   m_backward_goto_ranges;
		std::unordered_map<const Stmt*, std::unordered_map<const void*, LinearBinding>>
		                                                       m_label_linear_states;
		std::vector<GotoLinearSnapshot>                        m_goto_linear_snapshots;
		std::uint32_t                                          m_stmt_order = 0;
		std::unordered_map<std::string, std::string>           m_module_canonical_to_alias;
		std::unordered_map<const void*, LinearBinding>         m_linear_states;
		std::vector<std::uint32_t>                             m_loop_scope_depths;
		std::vector<std::unordered_map<const void*, LinearBinding>> m_loop_entry_states;
		std::vector<std::vector<std::unordered_map<const void*, LinearBinding>>>
		                                                       m_loop_break_states;
		std::vector<const Stmt*>                               m_labels;
		std::vector<const Stmt*>                               m_gotos;
		const FunctionSymbol*                                  m_current_function = nullptr;
		std::string                                            m_current_import_alias;
		std::uint32_t                                          m_loop_depth       = 0;
		std::uint32_t                                          m_wrapping_depth   = 0;
		std::uint32_t                                          m_unsafe_depth     = 0;
		std::uint32_t                                          m_contract_depth   = 0;
		std::uint32_t                                          m_ensures_depth    = 0;
		std::uint32_t                                          m_assert_depth     = 0;
		std::uint32_t                                          m_old_depth        = 0;
		std::uint32_t                                          m_defer_depth      = 0;
		std::uint32_t                                          m_defer_scope_depth = 0;
		std::uint32_t                                          m_defer_loop_depth  = 0;
		std::unordered_set<const void*>                        m_allowed_modifies;
		std::unordered_set<const void*>                        m_allowed_reads;
		std::unordered_map<const void*, std::unordered_set<const void*>> m_view_param_origins;
		std::unordered_map<const void*, std::unordered_set<const void*>> m_slice_origins;
		std::unordered_set<const void*>                        m_view_container_symbols;
		std::unordered_set<const void*>                        m_address_taken_symbols;
		std::unordered_set<std::string>                        m_active_target_features;
		std::unordered_set<std::string>                        m_base_target_features;
		std::size_t                                            m_check_depth             = 0;
		bool                                                   m_depth_error_reported    = false;
		bool                                                   m_enforce_modifies        = false;
		bool                                                   m_enforce_reads           = false;
		bool                                                   m_in_plain_assign_target  = false;
		bool                                                   m_in_lemma                = false;
		bool                                                   m_in_expression_stmt      = false;
		bool                                                   m_linear_terminated       = false;
		bool                                                   m_checking_assignment_lhs = false;
		bool                                                   m_in_global_extent_eval   = false;
	};

	class Prover
	{
	public:
		void Prove(
			const Module&       module,
			SemanticModel&      model,
			const ProofOptions& options = {}
		);
	};
}  // namespace Rhenium
