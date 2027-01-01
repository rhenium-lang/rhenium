#pragma once

#include "Source.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace Rhenium
{
	struct DocRange
	{
		std::uint32_t begin = 0;
		std::uint32_t end   = 0;

		constexpr bool Empty() const noexcept { return begin == end; }
	};

	static_assert(sizeof(DocRange) == 8);

	struct Expr;

	struct TypeSyntax
	{
		enum class Kind
		{
			Named,
			Array,
			Slice,
			Pointer,
		};

		Kind                        kind = Kind::Named;
		SourceSpan                  span;
		std::string                 name;
		std::uint64_t               array_length = 0;
		bool                        is_const     = false;
		bool                        is_secret    = false;
		std::unique_ptr<TypeSyntax> element;
		std::unique_ptr<Expr>       array_length_expr;

		TypeSyntax();
		~TypeSyntax();
		TypeSyntax(TypeSyntax&&) noexcept;
		TypeSyntax& operator=(TypeSyntax&&) noexcept;
		TypeSyntax(const TypeSyntax&)            = delete;
		TypeSyntax& operator=(const TypeSyntax&) = delete;

		static TypeSyntax Named(std::string_view name, SourceSpan span)
		{
			TypeSyntax type;
			type.kind = Kind::Named;
			type.name.assign(name);
			type.span = span;
			return type;
		}
	};

	struct Expr
	{
		enum class Kind
		{
			Integer,
			Float,
			Bool,
			Null,
			String,
			ByteString,
			ByteCharacter,
			Name,
			EnumShorthand,
			Unary,
			Binary,
			Conditional,
			Call,
			Index,
			Member,
			Range,
			Lut,
			Sizeof,
			Alignof,
			Old,
			Forall,
			CompoundLiteral,
		};

		struct InitializerItem
		{
			SourceSpan            span;
			SourceSpan            name_span;
			std::string           field_name;
			std::unique_ptr<Expr> value;
		};

		Kind                               kind = Kind::Integer;
		SourceSpan                         span;
		SourceSpan                         name_span;
		std::string                        text;
		std::uint64_t                      integer_value         = 0;
		std::uint32_t                      integer_suffix_offset = 0;
		bool                               integer_literal_valid = false;
		bool                               bool_value = false;
		std::unique_ptr<Expr>              first;
		std::unique_ptr<Expr>              second;
		std::unique_ptr<Expr>              third;
		std::unique_ptr<TypeSyntax>        type_operand;
		std::vector<std::unique_ptr<Expr>> arguments;
		std::vector<InitializerItem>       initializers;

		Expr() = default;
		Expr(Kind kind, SourceSpan span)
			: kind(kind)
			, span(span)
		{}

		std::string_view IntegerSuffix() const
		{
			return kind == Kind::Integer && integer_suffix_offset <= text.size()
			         ? std::string_view(text).substr(integer_suffix_offset)
			         : std::string_view{};
		}
	};

	inline TypeSyntax::TypeSyntax()                                 = default;
	inline TypeSyntax::~TypeSyntax()                                = default;
	inline TypeSyntax::TypeSyntax(TypeSyntax&&) noexcept            = default;
	inline TypeSyntax& TypeSyntax::operator=(TypeSyntax&&) noexcept = default;

	struct Stmt
	{
		enum class Kind
		{
			Block,
			Variable,
			Expression,
			Assignment,
			Return,
			If,
			While,
			RangeFor,
			CFor,
			Match,
			Break,
			Continue,
			Goto,
			Label,
			Wrapping,
			Unsafe,
			Defer,
			Assert,
		};

		Kind                               kind = Kind::Block;
		SourceSpan                         span;
		SourceSpan                         name_span;
		std::string                        name;
		std::string                        operation;
		TypeSyntax                         type;
		bool                               is_const = false;
		std::unique_ptr<Expr>              array_extent;
		std::unique_ptr<Expr>              expression;
		std::unique_ptr<Expr>              condition;
		std::vector<std::unique_ptr<Expr>> invariants;
		std::unique_ptr<Expr>              decreases;
		std::unique_ptr<Stmt>              initializer;
		std::unique_ptr<Stmt>              iteration;
		std::unique_ptr<Stmt>              then_branch;
		std::unique_ptr<Stmt>              else_branch;
		std::vector<std::unique_ptr<Stmt>> statements;
		std::vector<std::unique_ptr<Expr>> patterns;
		std::vector<std::unique_ptr<Stmt>> arms;
		bool                               no_unroll  = false;
		mutable bool                       exhaustive = false;

		Stmt() = default;
		explicit Stmt(Kind kind)
			: kind(kind)
		{}
	};

	struct Parameter
	{
		SourceSpan    span;
		SourceSpan    name_span;
		std::string   name;
		TypeSyntax    type;
		bool          noalias                = false;
		bool          out                    = false;
		bool          is_consume             = false;
		bool          out_fields_known       = false;
		std::uint64_t out_written_field_mask = ~std::uint64_t{0};
	};

	enum class ExportLinkage : std::uint8_t
	{
		None,
		C,
		Cxx,
	};

	struct FunctionDecl
	{
		SourceSpan                         span;
		SourceSpan                         name_span;
		std::string                        name;
		TypeSyntax                         return_type;
		std::vector<Parameter>             parameters;
		std::vector<std::unique_ptr<Expr>> contracts;
		std::vector<std::unique_ptr<Expr>> ensures;
		std::vector<std::unique_ptr<Expr>> modifies;
		std::vector<std::unique_ptr<Expr>> reads;
		std::vector<std::string>           target_features;
		std::unique_ptr<Expr>              decreases;
		std::optional<std::uint64_t>       stack_limit;
		std::uint64_t                      computed_stack_bytes = 0;
		std::unique_ptr<Stmt>              body;
		ExportLinkage                      export_linkage = ExportLinkage::None;
		bool                               has_modifies   = false;
		bool                               has_reads      = false;
		bool                               is_pub         = false;
		bool                               is_must_use    = false;
		bool                               is_inline      = false;
		bool                               is_noinline    = false;
		bool                               is_cold        = false;
		bool                               is_extern      = false;
		bool                               is_unsafe      = false;
		bool                               is_spec        = false;
		bool                               is_lemma       = false;
	};

	struct EnumCase
	{
		SourceSpan            span;
		SourceSpan            name_span;
		DocRange              doc;
		std::string           name;
		std::unique_ptr<Expr> value;
	};

	struct EnumDecl
	{
		SourceSpan            span;
		SourceSpan            name_span;
		std::string           name;
		TypeSyntax            underlying_type;
		std::vector<EnumCase> cases;
		bool                  is_pub      = false;
		bool                  is_must_use = false;
	};

	struct StructField
	{
		SourceSpan  span;
		SourceSpan  name_span;
		DocRange    doc;
		std::string name;
		TypeSyntax  type;
		bool        is_const = false;
	};

	struct StructDecl
	{
		SourceSpan                         span;
		SourceSpan                         name_span;
		std::string                        name;
		std::vector<StructField>           fields;
		std::vector<std::unique_ptr<Expr>> invariants;
		bool                               is_consume  = false;
		bool                               is_opaque   = false;
		bool                               is_pub      = false;
		bool                               is_must_use = false;
	};

	struct UnionVariant
	{
		SourceSpan  span;
		SourceSpan  name_span;
		DocRange    doc;
		std::string name;
		TypeSyntax  type;
	};

	struct UnionDecl
	{
		SourceSpan                span;
		SourceSpan                name_span;
		std::string               name;
		std::vector<UnionVariant> variants;
		bool                      is_pub      = false;
		bool                      is_must_use = false;
	};

	struct TypeAliasDecl
	{
		SourceSpan            span;
		SourceSpan            name_span;
		std::string           name;
		TypeSyntax            base_type;
		std::unique_ptr<Expr> predicate;
		bool                  is_pub      = false;
		bool                  is_must_use = false;
	};

	struct GlobalDecl
	{
		SourceSpan            span;
		SourceSpan            name_span;
		std::string           name;
		TypeSyntax            type;
		std::unique_ptr<Expr> value;
		bool                  is_pub = false;
	};

	struct Decl
	{
		enum class Kind
		{
			Function,
			Enum,
			Struct,
			Union,
			TypeAlias,
			Global,
		};

		Kind                           kind = Kind::Function;
		SourceSpan                     span;
		DocRange                       doc;
		std::unique_ptr<FunctionDecl>  function;
		std::unique_ptr<EnumDecl>      enumeration;
		std::unique_ptr<StructDecl>    structure;
		std::unique_ptr<UnionDecl>     tagged_union;
		std::unique_ptr<TypeAliasDecl> type_alias;
		std::unique_ptr<GlobalDecl>    global;
	};

	struct ImportDecl
	{
		SourceSpan  span;
		SourceSpan  module_span;
		SourceSpan  alias_span;
		std::string module_name;
		std::string alias;
		bool        has_explicit_alias = false;
	};

	struct Module
	{
		std::string                        name;
		SourceSpan                         span;
		DocRange                           doc;
		std::vector<ImportDecl>            imports;
		std::vector<std::unique_ptr<Decl>> declarations;
	};
}  // namespace Rhenium
