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
		Type     type;
		Interval interval;
		bool     is_lvalue  = false;
		bool     is_mutable = false;
	};

	struct ParameterSymbol
	{
		std::string name;
		Type        type;
		bool        noalias = false;
		bool        out     = false;
	};

	struct FunctionSymbol
	{
		const FunctionDecl*          declaration = nullptr;
		std::string                  name;
		Type                         return_type;
		std::vector<ParameterSymbol> parameters;
		bool                         is_extern = false;
		bool                         is_export = false;
	};

	struct GlobalSymbol
	{
		const GlobalDecl* declaration = nullptr;
		std::string       name;
		Type              type;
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
		std::unordered_map<std::string, FunctionSymbol> functions;
		std::unordered_map<std::string, GlobalSymbol>   globals;
		std::unordered_map<std::string, EnumSymbol>     enums;
		std::vector<Diagnostic>                         diagnostics;
		bool                                            type_checked   = false;
		bool                                            proof_checked  = false;
		bool                                            proof_complete = false;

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
			Type type;
			bool is_mutable = false;
		};

		Type           ResolveType(const TypeSyntax& syntax);
		Type           ResolveLocalType(const Stmt& statement);
		void           DeclareTopLevel(const Module& module);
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
	};

	class Prover
	{
	public:
		void Prove(const Module& module, SemanticModel& model);

	private:
		struct Facts
		{
			std::unordered_map<std::string, Interval>        intervals;
			std::unordered_map<std::string, std::string>     less_than_length;
			std::vector<std::pair<std::string, std::string>> less_equal;
			std::unordered_map<std::string, std::uint64_t>   minimum_lengths;
			std::unordered_map<std::string, Interval>        length_intervals;
			std::unordered_map<std::string, std::string>     length_sources;
			std::vector<std::string>                         nonzero;
		};

		void     ProveFunction(const FunctionDecl& function);
		void     ProveStatement(const Stmt& statement, Facts& facts);
		void     ProveExpression(const Expr& expression, Facts& facts);
		void     DiagnoseImpossibleConditionTerms(const Expr& condition, const Facts& facts);
		Interval Evaluate(const Expr& expression, const Facts& facts) const;
		Interval EvaluateLength(const std::string& path, const Facts& facts) const;
		Interval EvaluateContract(
			const Expr&         expression,
			const Facts&        facts,
			const FunctionDecl& callee,
			const Expr&         call
		) const;
		void RefineTrue(const Expr& condition, Facts& facts) const;
		void RefineFalse(const Expr& condition, Facts& facts) const;
		void RefineComparison(
			const Expr&        left,
			const Expr&        right,
			const std::string& operation,
			Facts&             facts
		) const;
		bool ProvesBinaryResultFits(const Expr& expression, const Facts& facts) const;
		bool ProvesLessEqual(const Expr& left, const Expr& right, const Facts& facts) const;
		bool ProvesPathLessEqual(
			std::string_view left,
			std::string_view right,
			const Facts&     facts
		) const;
		bool ProvesConversionPreservesValue(const Expr& expression, const Facts& facts) const;
		bool ProvesConversionProducesValidEnum(const Expr& expression, const Facts& facts) const;
		bool IsKnownNonzero(const Expr& expression, const Facts& facts) const;
		void ForgetAssigned(
			Facts&                  facts,
			const std::string_view* names,
			std::size_t             name_count
		) const;
		bool ProveCondition(
			const Expr&         condition,
			const Facts&        facts,
			const FunctionDecl* callee = nullptr,
			const Expr*         call   = nullptr
		) const;
		bool        ProveIndex(const Expr& expression, const Facts& facts) const;
		std::string ExpressionPath(const Expr& expression) const;
		void        Obligation(
				   const SourceSpan&  span,
				   const std::string& message,
				   const std::string& detail = {}
			   );

		SemanticModel*                m_model = nullptr;
		Facts                         m_jump_facts;
		std::vector<std::string_view> m_targeted_labels;
		std::vector<const Expr*>      m_loop_invariants;
		std::size_t                   m_unresolved_count = 0;
		std::uint32_t                 m_wrapping_depth   = 0;
	};
}  // namespace Rhenium
