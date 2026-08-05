#pragma once

#include "AST.h"
#include "Source.h"

#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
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
			Void,
			Bool,
			Integer,
			Array,
			DynamicArray,
			Slice,
			Pointer,
			Enum,
		};

		Kind                  kind         = Kind::Error;
		std::uint32_t         bit_width    = 0;
		bool                  is_signed    = false;
		bool                  is_const     = false;
		std::uint64_t         array_length = 0;
		std::string           name;
		std::shared_ptr<Type> element;

		static Type Error();
		static Type UntypedInteger();
		static Type Void();
		static Type Bool();
		static Type Integer(std::uint32_t width, bool is_signed, std::string name = {});
		static Type Array(Type element, std::uint64_t length);
		static Type DynamicArray(Type element);
		static Type Slice(Type element, bool is_const);
		static Type Pointer(Type element, bool is_const);
		static Type Enumeration(std::string name, Type underlying);

		bool IsError() const { return kind == Kind::Error; }
		bool IsInteger() const { return kind == Kind::Integer || kind == Kind::UntypedInteger; }
		bool IsConcreteInteger() const { return kind == Kind::Integer; }
		bool IsUnsignedInteger() const { return kind == Kind::Integer && !is_signed; }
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

	struct ExpressionInfo
	{
		Type        type;
		Interval    interval;
		const void* symbol      = nullptr;
		bool        is_wrapping = false;
		bool        is_lvalue   = false;
		bool        is_mutable  = false;
	};

	struct ParameterSymbol
	{
		std::string name;
		Type        type;
		const void* symbol  = nullptr;
		bool        noalias = false;
		bool        out     = false;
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
		bool                         is_extern       = false;
		bool                         is_export       = false;
		ContractPurity               contract_purity = ContractPurity::Unknown;
	};

	struct GlobalSymbol
	{
		const GlobalDecl* declaration = nullptr;
		std::string       name;
		Type              type;
		const void*       symbol = nullptr;
	};

	struct EnumSymbol
	{
		const EnumDecl*                                declaration = nullptr;
		std::string                                    name;
		Type                                           type;
		std::unordered_map<std::string, std::uint64_t> cases;
	};

	struct SemanticModel
	{
		std::unordered_map<const Expr*, ExpressionInfo> expressions;
		std::unordered_map<const Stmt*, Type>           statement_types;
		std::unordered_map<const Stmt*, const Stmt*>    jump_targets;
		std::unordered_map<std::string, FunctionSymbol> functions;
		std::unordered_map<std::string, GlobalSymbol>   globals;
		std::unordered_map<std::string, EnumSymbol>     enums;
		std::vector<Diagnostic>                         diagnostics;
		bool                                            type_checked   = false;
		bool                                            proof_checked  = false;
		bool                                            proof_complete = false;
		// Phase-1 migration telemetry.  The AST prover remains authoritative
		// until every program in the old sound subset agrees with the
		// VerificationIR prover.
		bool        verification_ir_checked          = false;
		bool        verification_ir_supported        = false;
		bool        verification_ir_complete         = false;
		bool        verification_ir_parity           = false;
		std::size_t verification_ir_unresolved_count = 0;
		std::vector<Diagnostic> verification_ir_diagnostics;

		const ExpressionInfo* Get(const Expr* expression) const;
		ExpressionInfo*       Get(const Expr* expression);
	};

	class TypeChecker
	{
	public:
		SemanticModel Check(const Module& module);

	private:
		struct Variable
		{
			Type        type;
			const void* symbol     = nullptr;
			bool        is_mutable = false;
		};

		Type           ResolveType(const TypeSyntax& syntax);
		Type           ResolveLocalType(const Stmt& statement);
		void           DeclareTopLevel(const Module& module);
		void           ComputeContractPurity();
		bool           ComputeContractPurity(FunctionSymbol& function);
		bool           ContractExpressionsArePure(const Expr* expression);
		bool           ContractStatementsArePure(const Stmt* statement);
		void           CheckFunction(const FunctionDecl& function);
		void           CollectJumps(const Stmt& statement, bool label_allowed);
		void           ValidateJumps(const FunctionDecl& function);
		void           CheckStatement(const Stmt& statement);
		ExpressionInfo CheckExpression(const Expr& expression, const Type* expected = nullptr);
		ExpressionInfo CheckCall(const Expr& expression, const Type* expected);
		ExpressionInfo CheckBinary(const Expr& expression);
		ExpressionInfo CheckMember(const Expr& expression, const Type* expected);
		ExpressionInfo CheckLookupTable(const Expr& expression, const Type* expected);
		std::optional<std::pair<std::uint64_t, std::uint64_t>> CheckConstantPattern(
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
		void CheckCallDisjointness(const Expr& call, const FunctionSymbol& function);
		void AddError(
			const SourceSpan&  span,
			const std::string& message,
			const std::string& detail = {}
		);
		const Variable* LookupVariable(const std::string& name) const;
		void            PushScope();
		void            PopScope();

		SemanticModel                                          m_model;
		std::vector<std::unordered_map<std::string, Variable>> m_scopes;
		std::vector<const Stmt*>                               m_labels;
		std::vector<const Stmt*>                               m_gotos;
		const FunctionSymbol*                                  m_current_function = nullptr;
		std::uint32_t                                          m_loop_depth       = 0;
		std::uint32_t                                          m_wrapping_depth   = 0;
		std::uint32_t                                          m_contract_depth   = 0;
	};

	class Prover
	{
	public:
		void Prove(const Module& module, SemanticModel& model);

	private:
		using TermId = std::uint32_t;

		enum class TermOperation : std::uint8_t
		{
			Invalid,
			Symbol,
			Constant,
			Length,
			Convert,
			Negate,
			BitNot,
			Add,
			Subtract,
			Multiply,
			Divide,
			Remainder,
			BitAnd,
			BitOr,
			BitXor,
			ShiftLeft,
			ShiftRight,
		};

		struct ProofTerm
		{
			TermOperation operation   = TermOperation::Invalid;
			TermId        left        = 0;
			TermId        right       = 0;
			const void*   symbol      = nullptr;
			std::uint64_t value       = 0;
			std::uint64_t type_tag    = 0;
			bool          is_wrapping = false;

			bool operator==(const ProofTerm& other) const
			{
				return operation == other.operation && left == other.left && right == other.right
				    && symbol == other.symbol && value == other.value && type_tag == other.type_tag
				    && is_wrapping == other.is_wrapping;
			}
		};

		struct ProofTermHash
		{
			std::size_t operator()(const ProofTerm& term) const;
		};

		struct Facts
		{
			std::unordered_map<TermId, Interval>      intervals;
			std::unordered_map<TermId, TermId>        less_than_length;
			std::vector<std::pair<TermId, TermId>>    less_equal;
			std::unordered_map<TermId, std::uint64_t> minimum_lengths;
			std::unordered_map<TermId, Interval>      length_intervals;
			std::unordered_map<TermId, TermId>        length_sources;
			std::vector<TermId>                       nonzero;
		};

		struct ResultFlow
		{
			Facts               facts;
			Interval            result;
			std::vector<TermId> result_upper_bounds;
			bool                has_result        = false;
			bool                falls_through     = true;
			bool                summary_supported = true;
		};

		struct InferredResult
		{
			Interval            interval;
			std::vector<TermId> upper_bounds;
		};

		struct LoopProofContext
		{
			const Expr*          invariant         = nullptr;
			bool                 check_on_continue = true;
			std::optional<Facts> break_exit;
			std::optional<Facts> continue_back_edge;
		};

		void           ProveFunction(const FunctionDecl& function);
		void           ProveStatement(const Stmt& statement, Facts& facts);
		void           ProveExpression(const Expr& expression, Facts& facts);
		void           DiagnoseImpossibleConditionTerms(const Expr& condition, const Facts& facts);
		Interval       Evaluate(const Expr& expression, const Facts& facts) const;
		InferredResult InferCallResult(const Expr& call, const Facts& facts) const;
		ResultFlow     InferResultFlow(
				const Stmt&                statement,
				const Facts&               facts,
				const std::vector<TermId>& result_bound_candidates
			) const;
		Facts JoinFacts(Facts left, const Facts& right) const;
		void  MergeEdgeFacts(std::optional<Facts>& edge, const Facts& facts) const;
		bool  FactsEqual(const Facts& left, const Facts& right) const;
		Facts WidenFacts(const Facts& previous, Facts next) const;
		void  MergeGotoEdge(const Stmt& jump, const Facts& facts);
		void  ReduceFacts(Facts& facts) const;
		Facts BindCallFacts(
			const FunctionDecl& callee,
			const Expr&         call,
			const Facts&        caller_facts
		) const;
		Interval EvaluateLength(TermId sequence, const Facts& facts) const;
		void     RefineTrue(const Expr& condition, Facts& facts) const;
		void     RefineFalse(const Expr& condition, Facts& facts) const;
		void     RefineComparison(
				const Expr&        left,
				const Expr&        right,
				const std::string& operation,
				Facts&             facts
			) const;
		bool     ProvesBinaryResultFits(const Expr& expression, const Facts& facts) const;
		bool     ProvesLessEqual(const Expr& left, const Expr& right, const Facts& facts) const;
		bool     ProvesTermLessEqual(TermId left, TermId right, const Facts& facts) const;
		Interval EvaluateTerm(TermId term, const Facts& facts) const;
		bool     ProvesConversionPreservesValue(const Expr& expression, const Facts& facts) const;
		bool ProvesConversionProducesValidEnum(const Expr& expression, const Facts& facts) const;
		bool IsKnownNonzero(const Expr& expression, const Facts& facts) const;
		void ForgetAssigned(
			Facts&             facts,
			const void* const* symbols,
			std::size_t        symbol_count
		) const;
		void ForgetLoopAssigned(
			Facts&             facts,
			const void* const* symbols,
			std::size_t        symbol_count,
			const Stmt*        body,
			const Stmt*        iteration,
			const Expr*        condition
		) const;
		bool   ProveCondition(const Expr& condition, const Facts& facts) const;
		bool   ProveIndex(const Expr& expression, const Facts& facts) const;
		bool   ProvesTermBelowLength(TermId index, TermId sequence, const Facts& facts) const;
		TermId TermFor(const Expr& expression) const;
		TermId SymbolTerm(const void* symbol, const Type& type) const;
		TermId InternTerm(const ProofTerm& term) const;
		bool   TermDependsOn(TermId term, const void* symbol) const;
		void   Obligation(
			  const SourceSpan&  span,
			  const std::string& message,
			  const std::string& detail = {}
		  );

		SemanticModel*                                               m_model = nullptr;
		std::unordered_map<const Stmt*, Facts>                       m_goto_edges;
		std::vector<LoopProofContext>                                m_loop_contexts;
		mutable std::vector<ProofTerm>                               m_terms;
		mutable std::unordered_map<ProofTerm, TermId, ProofTermHash> m_term_ids;
		mutable std::vector<const FunctionDecl*>                     m_result_summary_stack;
		std::size_t                                                  m_unresolved_count   = 0;
		std::size_t                                                  m_goto_iteration     = 0;
		std::uint32_t                                                m_wrapping_depth     = 0;
		bool                                                         m_goto_edges_changed = false;
		bool                                                         m_emit_obligations   = true;
	};
}  // namespace Rhenium
