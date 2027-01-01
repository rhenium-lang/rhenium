#include "Parser.h"

#include "DocComments.h"
#include "Literals.h"

#include <algorithm>
#include <iterator>

namespace Rhenium
{
	namespace
	{
		void ApplyLeadingConst(TypeSyntax& type)
		{
			// Match ParseType(leading_const): attach `const` to the innermost Slice or
			// Pointer (never inside an Array element, where `is_const` is discarded).
			TypeSyntax* target    = nullptr;
			TypeSyntax* qualified = &type;
			while (qualified)
			{
				if (qualified->kind == TypeSyntax::Kind::Slice
				    || qualified->kind == TypeSyntax::Kind::Pointer)
					target = qualified;
				if (!qualified->element || qualified->element->kind == TypeSyntax::Kind::Named)
					break;
				qualified = qualified->element.get();
			}
			if (target)
				target->is_const = true;
			else
				type.is_const = true;
		}

		constexpr std::size_t kMaxParseNestingDepth = 256;

		struct NestingGuard
		{
			std::size_t& depth;

			explicit NestingGuard(std::size_t& depth_ref)
				: depth(depth_ref)
			{
				++depth;
			}

			~NestingGuard() { --depth; }
		};

		struct StructLiteralGuard
		{
			bool& flag;
			bool  previous;

			StructLiteralGuard(bool& flag_ref, bool value)
				: flag(flag_ref)
				, previous(flag_ref)
			{
				flag = value;
			}

			~StructLiteralGuard() { flag = previous; }
		};
	}  // namespace

	Parser::Parser(std::string_view source)
		: m_source(source)
		, m_lexer(source)
		, m_current(m_lexer.Next())
	{}

	const Token& Parser::Current() const { return m_current; }

	const Token& Parser::Previous() const { return m_previous; }

	bool Parser::AtEnd() const { return Current().kind == TokenKind::End; }

	bool Parser::Check(TokenKind kind) const { return Current().kind == kind; }

	bool Parser::Match(TokenKind kind)
	{
		if (!Check(kind))
		{
			return false;
		}
		Advance();
		return true;
	}

	Token Parser::Advance()
	{
		m_previous = m_current;
		if (!AtEnd())
			m_current = m_lexer.Next();
		++m_consumed_tokens;
		return m_previous;
	}

	std::optional<Token> Parser::Expect(TokenKind kind, std::string_view message)
	{
		if (Check(kind))
		{
			return Advance();
		}
		Error(Current(), message, std::string("found `") + TokenKindName(Current().kind) + "`");
		return std::nullopt;
	}

	void Parser::Error(const Token& token, std::string_view message, std::string detail)
	{
		m_diagnostics.push_back(
			Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Parser,
				token.span,
				std::string(message),
				std::move(detail),
			}
		);
	}

	bool Parser::ReportNestingLimitExceeded(const Token& token)
	{
		if (!m_nesting_error_reported)
		{
			m_nesting_error_reported = true;
			Error(
				token,
				"nesting depth exceeds compiler limit of " + std::to_string(kMaxParseNestingDepth),
				"simplify deeply nested expressions, types, or blocks"
			);
		}
		return false;
	}

	void Parser::SynchronizeDeclaration()
	{
		while (!AtEnd())
		{
			if (Previous().kind == TokenKind::Semicolon)
			{
				return;
			}
			switch (Current().kind)
			{
				case TokenKind::KwModule:
				case TokenKind::KwImport:
				case TokenKind::KwPub:
				case TokenKind::KwMustUse:
				case TokenKind::KwExport:
				case TokenKind::KwInline:
				case TokenKind::KwExtern:
				case TokenKind::KwUnsafe:
				case TokenKind::KwEnum:
				case TokenKind::KwConsume:
				case TokenKind::KwStruct:
				case TokenKind::KwUnion:
				case TokenKind::KwType:
				case TokenKind::KwConst:
				case TokenKind::Identifier: return;
				default: Advance(); break;
			}
		}
	}

	ParseResult Parser::ParseModule()
	{
		auto module        = std::make_unique<Module>();
		module->span.begin = Current().span.begin;
		module->doc        = FindLeadingDocumentation(Current(), DocKind::Module, m_source);
		if (Match(TokenKind::KwModule))
		{
			std::optional<Token> component =
				Expect(TokenKind::Identifier, "expected a module name");
			if (component)
			{
				module->name = component->text;
				while (Match(TokenKind::Dot))
				{
					component =
						Expect(TokenKind::Identifier, "expected a module-name component after `.`");
					if (!component)
					{
						break;
					}
					module->name += '.';
					module->name += component->text;
				}
			}
			Expect(TokenKind::Semicolon, "expected `;` after module declaration");
		}

		while (Match(TokenKind::KwImport))
		{
			const SourceSpan import_begin = Previous().span;
			ImportDecl       imp;
			imp.span.begin = import_begin.begin;
			std::optional<Token> component =
				Expect(TokenKind::Identifier, "expected a module name after `import`");
			if (component)
			{
				imp.module_name = component->text;
				imp.module_span = component->span;
				imp.alias       = component->text;
				imp.alias_span  = component->span;
				while (Match(TokenKind::Dot))
				{
					component =
						Expect(TokenKind::Identifier, "expected a module-name component after `.`");
					if (!component)
						break;
					imp.module_name += '.';
					imp.module_name += component->text;
					imp.module_span = SourceSpan::Join(imp.module_span, component->span);
					imp.alias       = component->text;
					imp.alias_span  = component->span;
				}
			}
			if (Check(TokenKind::Identifier) && Current().text == "as")
			{
				Advance();
				std::optional<Token> alias_tok =
					Expect(TokenKind::Identifier, "expected import alias after `as`");
				if (alias_tok)
				{
					imp.alias              = alias_tok->text;
					imp.alias_span         = alias_tok->span;
					imp.has_explicit_alias = true;
				}
			}
			std::optional<Token> end =
				Expect(TokenKind::Semicolon, "expected `;` after import declaration");
			imp.span.end = end ? end->span.end : Previous().span.end;
			if (!imp.module_name.empty())
				module->imports.push_back(std::move(imp));
		}

		while (!AtEnd())
		{
			const std::size_t     before      = m_consumed_tokens;
			const DocRange        decl_doc    = FindLeadingDocumentation(Current(), DocKind::Item, m_source);
			std::unique_ptr<Decl> declaration = ParseDeclaration();
			if (declaration)
			{
				declaration->doc = decl_doc;
				module->declarations.push_back(std::move(declaration));
			}
			else
			{
				SynchronizeDeclaration();
			}
			if (m_consumed_tokens == before)
			{
				Advance();
			}
		}
		module->span.end                    = Current().span.end;
		std::vector<Diagnostic> diagnostics = m_lexer.TakeDiagnostics();
		diagnostics.insert(
			diagnostics.end(),
			std::make_move_iterator(m_diagnostics.begin()),
			std::make_move_iterator(m_diagnostics.end())
		);
		std::stable_sort(
			diagnostics.begin(),
			diagnostics.end(),
			[](const Diagnostic& a, const Diagnostic& b)
			{ return a.span.begin.offset < b.span.begin.offset; }
		);
		return ParseResult{std::move(module), std::move(diagnostics)};
	}

	std::unique_ptr<Decl> Parser::ParseDeclaration()
	{
		if (Check(TokenKind::KwImport))
		{
			Error(
				Current(),
				"`import` declarations must appear at the top of the module before declarations"
			);
			Advance();
			return nullptr;
		}
		const SourceSpan         decl_begin     = Current().span;
		ExportLinkage            export_linkage = ExportLinkage::None;
		bool                     is_pub         = false;
		bool                     is_must_use    = false;
		bool                     is_inline      = false;
		bool                     is_noinline    = false;
		bool                     is_cold        = false;
		bool                     is_extern      = false;
		bool                     is_unsafe      = false;
		bool                     is_spec        = false;
		bool                     is_lemma       = false;
		std::vector<std::string> target_features;
		auto is_contextual_func_modifier = [&](std::string_view keyword) -> bool
		{
			if (!Check(TokenKind::Identifier) || Current().text != keyword)
				return false;
			Lexer       lookahead = m_lexer;
			const Token t1        = lookahead.Next();
			switch (t1.kind)
			{
				case TokenKind::KwPub:
				case TokenKind::KwMustUse:
				case TokenKind::KwExport:
				case TokenKind::KwInline:
				case TokenKind::KwExtern:
				case TokenKind::KwUnsafe:
				case TokenKind::KwSpec:
				case TokenKind::KwLemma:
				case TokenKind::KwTargetFeature:
				case TokenKind::KwConst:
				case TokenKind::KwSecret:
				case TokenKind::KwEnum:
				case TokenKind::KwConsume:
				case TokenKind::KwStruct:
				case TokenKind::KwUnion:
				case TokenKind::KwType: return true;
				case TokenKind::Identifier:
					// `cold foo(` treats `cold` as the return type of `foo`;
					// `cold u32 foo(` or `cold u8[] foo(` treats `cold` as a modifier.
					return lookahead.Next().kind != TokenKind::LeftParen;
				default: return false;
			}
		};
		bool                     consumed_modifier;
		do
		{
			consumed_modifier = false;
			if (Match(TokenKind::KwPub))
			{
				if (is_pub)
					Error(Previous(), "duplicate `pub` modifier");
				is_pub            = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwMustUse))
			{
				if (is_must_use)
					Error(Previous(), "duplicate `must_use` modifier");
				is_must_use       = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwExport))
			{
				if (export_linkage != ExportLinkage::None)
					Error(Previous(), "duplicate `export` modifier");
				export_linkage = ExportLinkage::C;
				if (Check(TokenKind::Identifier) && Current().text == "c")
				{
					Advance();
					if (Match(TokenKind::PlusPlus))
						export_linkage = ExportLinkage::Cxx;
					else if (Match(TokenKind::Plus))
						Error(Current(), "expected second `+` in `export c++`");
				}
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwInline))
			{
				is_inline         = true;
				consumed_modifier = true;
			}
			else if (is_contextual_func_modifier("noinline"))
			{
				const Token kw = Advance();
				if (is_noinline)
					Error(kw, "duplicate `noinline` modifier");
				is_noinline       = true;
				consumed_modifier = true;
			}
			else if (is_contextual_func_modifier("cold"))
			{
				const Token kw = Advance();
				if (is_cold)
					Error(kw, "duplicate `cold` modifier");
				is_cold           = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwExtern))
			{
				is_extern         = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwUnsafe))
			{
				is_unsafe         = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwSpec))
			{
				is_spec           = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwLemma))
			{
				is_lemma          = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwTargetFeature))
			{
				const Token kw = Previous();
				Expect(TokenKind::LeftParen, "expected `(` after `target_feature`");
				std::optional<Token> spec = Expect(
					TokenKind::String,
					"expected a string literal feature list inside `target_feature(...)`"
				);
				Expect(TokenKind::RightParen, "expected `)` after `target_feature(...)`");
				if (spec)
				{
					const DecodedByteLiteral decoded = DecodeByteLiteral(spec->text);
					if (!decoded.valid)
					{
						Error(
							*spec,
							"invalid escape sequence in `target_feature(...)`",
							decoded.error
						);
					}
					else
					{
						std::string text(decoded.bytes.begin(), decoded.bytes.end());
						std::size_t pos   = 0;
						bool        added = false;
						while (pos <= text.size())
						{
							const std::size_t comma = text.find(',', pos);
							const std::size_t end =
								comma == std::string::npos ? text.size() : comma;
							std::size_t lo = pos;
							std::size_t hi = end;
							while (lo < hi && (text[lo] == ' ' || text[lo] == '\t'))
								++lo;
							while (hi > lo && (text[hi - 1] == ' ' || text[hi - 1] == '\t'))
								--hi;
							if (hi > lo)
							{
								target_features.push_back(text.substr(lo, hi - lo));
								added = true;
							}
							if (comma == std::string::npos)
								break;
							pos = comma + 1;
						}
						if (!added)
							Error(kw, "`target_feature(...)` requires at least one feature name");
					}
				}
				consumed_modifier = true;
			}
		}
		while (consumed_modifier);

		if (is_lemma)
		{
			const SourceSpan lemma_begin = Previous().span;
			if (is_spec)
				Error(Previous(), "a declaration cannot be both `spec` and `lemma`");
			if (is_must_use)
				Error(Previous(), "`must_use` cannot be applied to a `lemma`");
			if (export_linkage != ExportLinkage::None || is_inline || is_noinline || is_cold
			    || is_extern || is_unsafe || !target_features.empty())
				Error(
					Previous(),
					"`lemma` cannot be combined with `export`, `inline`, `noinline`, `cold`, "
					"`extern`, `unsafe`, or `target_feature`"
				);
			std::optional<Token> name =
				Expect(TokenKind::Identifier, "expected lemma name after `lemma`");
			if (!name)
				return nullptr;
			TypeSyntax void_type = TypeSyntax::Named("void", lemma_begin);
			return ParseFunctionDeclaration(
				ExportLinkage::None,
				is_pub,
				false,
				false,
				false,
				false,
				false,
				false,
				false,
				true,
				{},
				decl_begin,
				std::move(void_type),
				*name
			);
		}

		if (Match(TokenKind::KwEnum))
		{
			if (export_linkage != ExportLinkage::None || is_inline || is_noinline || is_cold
			    || is_extern || is_unsafe || is_spec || !target_features.empty())
				Error(Previous(), "function modifiers cannot be applied to an enum");
			return ParseEnumDeclaration(is_pub, is_must_use, decl_begin);
		}
		if (Match(TokenKind::KwConsume))
		{
			if (export_linkage != ExportLinkage::None || is_inline || is_noinline || is_cold
			    || is_extern || is_unsafe || is_spec || !target_features.empty())
				Error(Previous(), "function modifiers cannot be applied to a struct");
			if (!Match(TokenKind::KwStruct))
			{
				Error(Current(), "expected `struct` after `consume`");
				return nullptr;
			}
			return ParseStructDeclaration(true, false, is_pub, is_must_use, decl_begin);
		}
		if (Match(TokenKind::KwStruct))
		{
			if (export_linkage != ExportLinkage::None || is_inline || is_noinline || is_cold
			    || is_unsafe || is_spec || !target_features.empty())
				Error(Previous(), "function modifiers cannot be applied to a struct");
			return ParseStructDeclaration(false, is_extern, is_pub, is_must_use, decl_begin);
		}
		if (Match(TokenKind::KwUnion))
		{
			if (export_linkage != ExportLinkage::None || is_inline || is_noinline || is_cold
			    || is_extern || is_unsafe || is_spec || !target_features.empty())
				Error(Previous(), "function modifiers cannot be applied to a union");
			return ParseUnionDeclaration(is_pub, is_must_use, decl_begin);
		}
		if (Match(TokenKind::KwType))
		{
			if (export_linkage != ExportLinkage::None || is_inline || is_noinline || is_cold
			    || is_extern || is_unsafe || is_spec || !target_features.empty())
				Error(Previous(), "function modifiers cannot be applied to a `type` declaration");
			return ParseTypeAliasDeclaration(is_pub, is_must_use, decl_begin);
		}

		const SourceSpan begin          = decl_begin;
		bool             leading_const  = false;
		bool             leading_secret = false;
		while (Check(TokenKind::KwConst) || Check(TokenKind::KwSecret))
		{
			if (Match(TokenKind::KwConst))
				leading_const = true;
			else if (Match(TokenKind::KwSecret))
				leading_secret = true;
		}
		if (Check(TokenKind::Identifier))
		{
			TypeSyntax           type = ParseType(false, nullptr, leading_secret);
			std::optional<Token> name =
				Expect(TokenKind::Identifier, "expected declaration name after type");
			if (!name)
				return nullptr;

			if (Check(TokenKind::LeftParen))
			{
				if (leading_const)
					ApplyLeadingConst(type);
				if (is_inline && is_noinline)
					Error(*name, "`inline` and `noinline` cannot be combined");
				if (is_inline && is_cold)
					Error(*name, "`inline` and `cold` cannot be combined");
				if (is_spec
				    && (export_linkage != ExportLinkage::None || is_inline || is_noinline
				        || is_cold || is_extern || is_unsafe || !target_features.empty()))
					Error(
						*name,
						"`spec` cannot be combined with `export`, `inline`, `noinline`, `cold`, "
						"`extern`, `unsafe`, or `target_feature`"
					);
				return ParseFunctionDeclaration(
					export_linkage,
					is_pub,
					is_must_use,
					is_inline,
					is_noinline,
					is_cold,
					is_extern,
					is_unsafe,
					is_spec,
					false,
					std::move(target_features),
					begin,
					std::move(type),
					*name
				);
			}

			if (leading_const)
			{
				if (export_linkage != ExportLinkage::None || is_inline || is_noinline || is_cold
				    || is_extern || is_unsafe || is_spec || is_must_use || !target_features.empty())
					Error(*name, "function modifiers cannot be applied to a global constant");
				return ParseGlobalDeclaration(is_pub, begin, std::move(type), *name);
			}

			Error(Current(), "expected `(` after function name");
			return nullptr;
		}
		if (is_pub || is_must_use || export_linkage != ExportLinkage::None || is_inline
		    || is_noinline || is_cold || is_extern || is_unsafe || is_spec
		    || !target_features.empty())
		{
			Error(Current(), "declaration modifier must be followed by a declaration");
			return nullptr;
		}
		Error(Current(), "expected a declaration");
		return nullptr;
	}

	std::unique_ptr<Decl> Parser::ParseEnumDeclaration(
		bool       is_pub,
		bool       is_must_use,
		SourceSpan begin
	)
	{
		auto                 enumeration = std::make_unique<EnumDecl>();
		enumeration->is_pub              = is_pub;
		enumeration->is_must_use         = is_must_use;
		std::optional<Token> name        = Expect(TokenKind::Identifier, "expected enum name");
		enumeration->name                = name ? name->text : "<error>";
		enumeration->name_span           = name ? name->span : Current().span;
		if (Match(TokenKind::Colon))
		{
			enumeration->underlying_type = ParseType();
		}
		else
		{
			enumeration->underlying_type =
				TypeSyntax::Named("u32", name ? name->span : Current().span);
		}
		Expect(TokenKind::LeftBrace, "expected `{` before enum cases");
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const DocRange       case_doc = FindLeadingDocumentation(Current(), DocKind::Item, m_source);
			std::optional<Token> case_name =
				Expect(TokenKind::Identifier, "expected enum case name");
			EnumCase item;
			item.span.begin = case_name ? case_name->span.begin : Current().span.begin;
			item.doc        = case_doc;
			item.name       = case_name ? case_name->text : "<error>";
			item.name_span  = case_name ? case_name->span : Current().span;
			if (Match(TokenKind::Equal))
			{
				item.value = ParseExpression();
			}
			item.span.end = item.value ? item.value->span.end : Previous().span.end;
			enumeration->cases.push_back(std::move(item));
			if (!Match(TokenKind::Comma) && !Match(TokenKind::Semicolon)
			    && !Check(TokenKind::RightBrace))
			{
				Error(Current(), "expected `,` or `}` after enum case");
				Advance();
			}
		}
		std::optional<Token> close =
			Expect(TokenKind::RightBrace, "expected `}` after enum declaration");
		if (enumeration->cases.empty())
			Error(close ? *close : Current(), "enum declaration must contain at least one case");
		Match(TokenKind::Semicolon);
		enumeration->span        = SourceSpan::Join(begin, close ? close->span : Previous().span);
		auto declaration         = std::make_unique<Decl>();
		declaration->kind        = Decl::Kind::Enum;
		declaration->span        = enumeration->span;
		declaration->enumeration = std::move(enumeration);
		return declaration;
	}

	std::unique_ptr<Decl> Parser::ParseStructDeclaration(
		bool       is_consume,
		bool       is_opaque,
		bool       is_pub,
		bool       is_must_use,
		SourceSpan begin
	)
	{
		auto                 structure = std::make_unique<StructDecl>();
		structure->is_consume          = is_consume;
		structure->is_opaque           = is_opaque;
		structure->is_pub              = is_pub;
		structure->is_must_use         = is_must_use;
		std::optional<Token> name      = Expect(TokenKind::Identifier, "expected struct name");
		structure->name                = name ? name->text : "<error>";
		structure->name_span           = name ? name->span : Current().span;
		if (is_opaque)
		{
			std::optional<Token> end =
				Expect(TokenKind::Semicolon, "expected `;` after opaque `extern struct` declaration");
			structure->span      = SourceSpan::Join(begin, end ? end->span : Previous().span);
			auto declaration     = std::make_unique<Decl>();
			declaration->kind    = Decl::Kind::Struct;
			declaration->span    = structure->span;
			declaration->structure = std::move(structure);
			return declaration;
		}
		if (!Expect(TokenKind::LeftBrace, "expected `{` before struct body"))
		{
			structure->span      = SourceSpan::Join(begin, Previous().span);
			auto declaration     = std::make_unique<Decl>();
			declaration->kind    = Decl::Kind::Struct;
			declaration->span    = structure->span;
			declaration->structure = std::move(structure);
			return declaration;
		}
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const std::size_t before = m_consumed_tokens;
			if (Match(TokenKind::KwInvariant))
			{
				std::unique_ptr<Expr> invariant = ParseExpression();
				Expect(TokenKind::Semicolon, "expected `;` after struct invariant");
				if (invariant)
					structure->invariants.push_back(std::move(invariant));
				if (m_consumed_tokens == before)
					Advance();
				continue;
			}
			const DocRange   field_doc     = FindLeadingDocumentation(Current(), DocKind::Item, m_source);
			const SourceSpan field_begin   = Current().span;
			const bool       leading_const = Match(TokenKind::KwConst);
			StructField      field;
			field.doc  = field_doc;
			field.type = ParseType(leading_const, nullptr);
			const bool view_or_pointer = field.type.kind == TypeSyntax::Kind::Slice
			                          || field.type.kind == TypeSyntax::Kind::Pointer;
			field.is_const = leading_const && !view_or_pointer;
			std::optional<Token> field_name =
				Expect(TokenKind::Identifier, "expected struct field name");
			field.name      = field_name ? field_name->text : "<error>";
			field.name_span = field_name ? field_name->span : Current().span;
			std::optional<Token> end =
				Expect(TokenKind::Semicolon, "expected `;` after struct field");
			field.span = SourceSpan::Join(field_begin, end ? end->span : Previous().span);
			structure->fields.push_back(std::move(field));
			if (m_consumed_tokens == before)
				Advance();
		}
		std::optional<Token> close =
			Expect(TokenKind::RightBrace, "expected `}` after struct declaration");
		Match(TokenKind::Semicolon);
		structure->span      = SourceSpan::Join(begin, close ? close->span : Previous().span);
		auto declaration     = std::make_unique<Decl>();
		declaration->kind    = Decl::Kind::Struct;
		declaration->span    = structure->span;
		declaration->structure = std::move(structure);
		return declaration;
	}

	std::unique_ptr<Decl> Parser::ParseUnionDeclaration(
		bool       is_pub,
		bool       is_must_use,
		SourceSpan begin
	)
	{
		auto                 tagged_union = std::make_unique<UnionDecl>();
		tagged_union->is_pub              = is_pub;
		tagged_union->is_must_use         = is_must_use;
		std::optional<Token> name         = Expect(TokenKind::Identifier, "expected union name");
		tagged_union->name                = name ? name->text : "<error>";
		tagged_union->name_span           = name ? name->span : Current().span;
		if (!Expect(TokenKind::LeftBrace, "expected `{` before union body"))
		{
			tagged_union->span        = SourceSpan::Join(begin, Previous().span);
			auto declaration          = std::make_unique<Decl>();
			declaration->kind         = Decl::Kind::Union;
			declaration->span         = tagged_union->span;
			declaration->tagged_union = std::move(tagged_union);
			return declaration;
		}
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const std::size_t before        = m_consumed_tokens;
			const DocRange    variant_doc   = FindLeadingDocumentation(Current(), DocKind::Item, m_source);
			const SourceSpan  variant_begin = Current().span;
			const bool        leading_const = Match(TokenKind::KwConst);
			UnionVariant      variant;
			variant.doc  = variant_doc;
			variant.type = ParseType(leading_const, nullptr);
			std::optional<Token> variant_name =
				Expect(TokenKind::Identifier, "expected union variant name");
			variant.name      = variant_name ? variant_name->text : "<error>";
			variant.name_span = variant_name ? variant_name->span : Current().span;
			std::optional<Token> end =
				Expect(TokenKind::Semicolon, "expected `;` after union variant");
			variant.span = SourceSpan::Join(variant_begin, end ? end->span : Previous().span);
			tagged_union->variants.push_back(std::move(variant));
			if (m_consumed_tokens == before)
				Advance();
		}
		std::optional<Token> close =
			Expect(TokenKind::RightBrace, "expected `}` after union declaration");
		Match(TokenKind::Semicolon);
		tagged_union->span        = SourceSpan::Join(begin, close ? close->span : Previous().span);
		auto declaration          = std::make_unique<Decl>();
		declaration->kind         = Decl::Kind::Union;
		declaration->span         = tagged_union->span;
		declaration->tagged_union = std::move(tagged_union);
		return declaration;
	}

	std::unique_ptr<Decl> Parser::ParseTypeAliasDeclaration(
		bool       is_pub,
		bool       is_must_use,
		SourceSpan begin
	)
	{
		auto alias         = std::make_unique<TypeAliasDecl>();
		alias->is_pub      = is_pub;
		alias->is_must_use = is_must_use;
		std::optional<Token> name =
			Expect(TokenKind::Identifier, "expected type name after `type`");
		alias->name      = name ? std::string(name->text) : "<error>";
		alias->name_span = name ? name->span : Current().span;
		Expect(TokenKind::Equal, "expected `=` in `type` declaration");
		const bool leading_const = Match(TokenKind::KwConst);
		alias->base_type         = ParseType(leading_const, nullptr);
		if (Match(TokenKind::KwWhere))
		{
			std::unique_ptr<Expr> pred = ParsePatternExpression();
			if (pred && pred->kind == Expr::Kind::Range && pred->first && pred->second)
			{
				// Desugar `lo..=hi` -> `self >= lo && self <= hi` and `lo..hi` -> `self >= lo && self < hi`.
				const SourceSpan rspan     = pred->span;
				const bool       inclusive = pred->text == "..=";
				auto             self_a    = std::make_unique<Expr>(Expr::Kind::Name, rspan);
				self_a->text               = "self";
				auto ge                    = std::make_unique<Expr>(Expr::Kind::Binary, rspan);
				ge->text                   = ">=";
				ge->first                  = std::move(self_a);
				ge->second                 = std::move(pred->first);

				auto self_b = std::make_unique<Expr>(Expr::Kind::Name, rspan);
				self_b->text = "self";
				auto upper  = std::make_unique<Expr>(Expr::Kind::Binary, rspan);
				upper->text = inclusive ? "<=" : "<";
				upper->first = std::move(self_b);
				upper->second = std::move(pred->second);

				auto conj    = std::make_unique<Expr>(Expr::Kind::Binary, rspan);
				conj->text   = "&&";
				conj->first  = std::move(ge);
				conj->second = std::move(upper);
				alias->predicate = std::move(conj);
			}
			else
			{
				alias->predicate = std::move(pred);
			}
		}
		std::optional<Token> end =
			Expect(TokenKind::Semicolon, "expected `;` after `type` declaration");
		alias->span             = SourceSpan::Join(begin, end ? end->span : Previous().span);
		auto declaration        = std::make_unique<Decl>();
		declaration->kind       = Decl::Kind::TypeAlias;
		declaration->span       = alias->span;
		declaration->type_alias = std::move(alias);
		return declaration;
	}

	std::unique_ptr<Decl> Parser::ParseGlobalDeclaration(
		bool       is_pub,
		SourceSpan begin,
		TypeSyntax type,
		Token      name
	)
	{
		auto global       = std::make_unique<GlobalDecl>();
		global->is_pub    = is_pub;
		global->type      = std::move(type);
		global->name      = name.text;
		global->name_span = name.span;
		Expect(TokenKind::Equal, "expected `=` in global constant declaration");
		global->value = ParseExpression();
		std::optional<Token> end =
			Expect(TokenKind::Semicolon, "expected `;` after global constant");
		global->span        = SourceSpan::Join(begin, end ? end->span : Previous().span);
		auto declaration    = std::make_unique<Decl>();
		declaration->kind   = Decl::Kind::Global;
		declaration->span   = global->span;
		declaration->global = std::move(global);
		return declaration;
	}

	std::unique_ptr<Decl> Parser::ParseFunctionDeclaration(
		ExportLinkage            export_linkage,
		bool                     is_pub,
		bool                     is_must_use,
		bool                     is_inline,
		bool                     is_noinline,
		bool                     is_cold,
		bool                     is_extern,
		bool                     is_unsafe,
		bool                     is_spec,
		bool                     is_lemma,
		std::vector<std::string> target_features,
		SourceSpan               begin,
		TypeSyntax               return_type,
		Token                    name
	)
	{
		auto function             = std::make_unique<FunctionDecl>();
		function->is_pub          = is_pub;
		function->is_must_use     = is_must_use;
		function->export_linkage  = export_linkage;
		function->is_inline       = is_inline;
		function->is_noinline     = is_noinline;
		function->is_cold         = is_cold;
		function->is_extern       = is_extern;
		function->is_unsafe       = is_unsafe;
		function->is_spec         = is_spec;
		function->is_lemma        = is_lemma;
		function->target_features = std::move(target_features);

		function->return_type = std::move(return_type);
		function->name        = name.text;
		function->name_span   = name.span;

		Expect(TokenKind::LeftParen, "expected `(` after function name");
		if (!Check(TokenKind::RightParen))
		{
			do
			{
				function->parameters.push_back(ParseParameter());
			}
			while (Match(TokenKind::Comma) && !Check(TokenKind::RightParen));
		}
		Expect(TokenKind::RightParen, "expected `)` after function parameters");
		bool extern_terminator_consumed = false;
		auto is_function_clause         = [&]()
		{
			return Check(TokenKind::KwRequires) || Check(TokenKind::KwEnsures)
			    || Check(TokenKind::KwModifies) || Check(TokenKind::KwReads)
			    || Check(TokenKind::KwDecreases)
			    || (Check(TokenKind::Identifier) && Current().text == "stack_limit");
		};
		while (is_function_clause())
		{
			if (Match(TokenKind::KwRequires))
			{
				StructLiteralGuard guard(m_allow_struct_literal, false);
				function->contracts.push_back(ParseExpression());
			}
			else if (Match(TokenKind::KwEnsures))
			{
				StructLiteralGuard guard(m_allow_struct_literal, false);
				function->ensures.push_back(ParseExpression());
			}
			else if (Match(TokenKind::KwModifies) || Match(TokenKind::KwReads))
			{
				const bool is_modifies = Previous().kind == TokenKind::KwModifies;
				if (is_modifies)
					function->has_modifies = true;
				else
					function->has_reads = true;
				auto& targets = is_modifies ? function->modifies : function->reads;
				auto  is_stack_limit_clause = [&]() -> bool
				{
					if (!Check(TokenKind::Identifier) || Current().text != "stack_limit")
						return false;
					Lexer lookahead = m_lexer;
					return lookahead.Next().kind == TokenKind::Integer;
				};
				if (Check(TokenKind::Identifier) && !is_stack_limit_clause())
				{
					do
					{
						std::optional<Token> target =
							Expect(TokenKind::Identifier, "expected target name in frame clause");
						if (!target)
							break;
						auto expr       = std::make_unique<Expr>(Expr::Kind::Name, target->span);
						expr->name_span = target->span;
						expr->text      = std::string(target->text);
						targets.push_back(std::move(expr));
					}
					while (Match(TokenKind::Comma));
				}
			}
			else if (Match(TokenKind::KwDecreases))
			{
				const Token        kw = Previous();
				StructLiteralGuard guard(m_allow_struct_literal, false);
				auto               measure = ParseExpression();
				if (function->decreases)
					Error(kw, "duplicate `decreases` clause on function");
				else
					function->decreases = std::move(measure);
			}
			else if (Check(TokenKind::Identifier) && Current().text == "stack_limit")
			{
				const Token kw = Advance();
				std::optional<Token> limit_tok = Expect(
					TokenKind::Integer,
					"expected byte count integer literal after `stack_limit`"
				);
				if (limit_tok)
				{
					const ParsedIntegerLiteral parsed = ParseIntegerLiteral(limit_tok->text);
					if (!parsed.valid || parsed.numeric_length != limit_tok->text.size())
						Error(*limit_tok, "`stack_limit` must be an unsuffixed integer byte count");
					else if (function->stack_limit)
						Error(kw, "duplicate `stack_limit` clause on function");
					else
						function->stack_limit = parsed.value;
				}
			}
			const bool semicolon = Match(TokenKind::Semicolon);
			if (is_extern && semicolon && !is_function_clause())
			{
				extern_terminator_consumed = true;
				break;
			}
		}

		if (is_extern)
		{
			std::optional<Token> end = extern_terminator_consumed
			                             ? std::optional<Token>(Previous())
			                             : Expect(
											   TokenKind::Semicolon,
											   "expected `;` after extern function declaration"
										   );
			function->span           = SourceSpan::Join(begin, end ? end->span : Previous().span);
		}
		else
		{
			function->body = ParseBlock();
			function->span =
				SourceSpan::Join(begin, function->body ? function->body->span : Previous().span);
		}

		auto declaration      = std::make_unique<Decl>();
		declaration->kind     = Decl::Kind::Function;
		declaration->span     = function->span;
		declaration->function = std::move(function);
		return declaration;
	}

	TypeSyntax Parser::ParseType(
		bool                   leading_const,
		std::unique_ptr<Expr>* runtime_array_extent,
		bool                   leading_secret
	)
	{
		NestingGuard depth_guard(m_nesting_depth);
		if (m_nesting_depth > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(Current());
			return TypeSyntax::Named("<error>", Current().span);
		}
		while (Check(TokenKind::KwConst) || Check(TokenKind::KwSecret))
		{
			if (Match(TokenKind::KwConst))
				leading_const = true;
			else if (Match(TokenKind::KwSecret))
				leading_secret = true;
		}
		std::optional<Token> name = Expect(TokenKind::Identifier, "expected a type");
		std::string          type_name = name ? std::string(name->text) : "<error>";
		SourceSpan           type_span = name ? name->span : Current().span;
		if (name && Match(TokenKind::Dot))
		{
			std::optional<Token> member =
				Expect(TokenKind::Identifier, "expected imported type name after `.`");
			if (member)
			{
				type_name += '.';
				type_name += member->text;
				type_span = SourceSpan::Join(type_span, member->span);
			}
		}
		TypeSyntax type = TypeSyntax::Named(type_name, type_span);
		type.is_secret  = leading_secret;
		bool        pending_const      = leading_const;
		bool        saw_runtime_extent = false;
		std::size_t suffix_depth       = 0;
		while (Check(TokenKind::Star) || Check(TokenKind::LeftBracket))
		{
			const bool depth_exceeded = (m_nesting_depth + ++suffix_depth > kMaxParseNestingDepth);
			if (depth_exceeded)
				ReportNestingLimitExceeded(Current());
			if (saw_runtime_extent)
				Error(
					Current(),
					"a runtime-sized array must be the outermost type suffix",
					"write the runtime extent in the final `[...]` suffix"
				);
			if (Match(TokenKind::Star))
			{
				if (depth_exceeded)
					continue;
				TypeSyntax pointer;
				pointer.kind     = TypeSyntax::Kind::Pointer;
				pointer.is_const = pending_const;
				pending_const    = false;
				pointer.element  = std::make_unique<TypeSyntax>(std::move(type));
				pointer.span     = SourceSpan::Join(pointer.element->span, Previous().span);
				type             = std::move(pointer);
				continue;
			}

			Advance();  // `[`.
			const SourceSpan open = Previous().span;
			TypeSyntax       sequence;
			if (Match(TokenKind::RightBracket))
			{
				if (depth_exceeded)
					continue;
				sequence.kind     = TypeSyntax::Kind::Slice;
				sequence.is_const = pending_const;
				pending_const     = false;
				sequence.element  = std::make_unique<TypeSyntax>(std::move(type));
				sequence.span     = SourceSpan::Join(sequence.element->span, Previous().span);
				type              = std::move(sequence);
				continue;
			}

			bool literal_extent = false;
			if (Check(TokenKind::Integer))
			{
				// Fast path only for plain unsuffixed integer literals (e.g. `u8[64]`) or
				// invalid oversized unsuffixed literals (diagnosed here). Suffixed literals
				// (e.g. `u8[256u8]`, `u8[4i0]`) go through full expression type-checking so
				// suffix width and fit diagnostics are enforced consistently.
				const ParsedIntegerLiteral probe = ParseIntegerLiteral(Current().text);
				if (!probe.valid || probe.numeric_length == Current().text.size())
				{
					Lexer lookahead = m_lexer;
					literal_extent  = lookahead.Next().kind == TokenKind::RightBracket;
				}
			}
			std::unique_ptr<Expr> parsed_extent;
			if (literal_extent)
			{
				const Token                length = Advance();
				const ParsedIntegerLiteral parsed = ParseIntegerLiteral(length.text);
				if (!parsed.valid)
				{
					Error(length, "invalid array length", parsed.error);
					sequence.array_length = 0;
				}
				else
					sequence.array_length = parsed.value;
			}
			else
			{
				parsed_extent = ParseExpression();
			}
			std::optional<Token> close =
				Expect(TokenKind::RightBracket, "expected `]` after array length");
			const bool is_outermost = !Check(TokenKind::Star) && !Check(TokenKind::LeftBracket);
			if (parsed_extent)
			{
				if (runtime_array_extent == nullptr || !is_outermost)
				{
					// Non-literal extent in a type position or non-outermost dimension:
					// evaluated as a compile-time constant integer during semantic analysis
					// (e.g. `u8[N][2]` or `u8[(3)][2]`).
					sequence.array_length_expr = std::move(parsed_extent);
				}
				else if (*runtime_array_extent)
				{
					saw_runtime_extent = true;
					Error(
						Token{TokenKind::Identifier, parsed_extent->span, {}, {}},
						"only one runtime-sized array dimension is currently supported"
					);
				}
				else
				{
					saw_runtime_extent    = true;
					*runtime_array_extent = std::move(parsed_extent);
				}
			}
			sequence.kind    = TypeSyntax::Kind::Array;
			if (depth_exceeded)
				continue;
			sequence.element = std::make_unique<TypeSyntax>(std::move(type));
			sequence.span    = SourceSpan::Join(sequence.element->span, close ? close->span : open);
			type             = std::move(sequence);
		}
		type.is_const = type.is_const || pending_const;
		return type;
	}

	Parameter Parser::ParseParameter()
	{
		Parameter parameter;
		parameter.span.begin = Current().span.begin;
		bool consumed_qualifier;
		do
		{
			consumed_qualifier = false;
			if (Match(TokenKind::KwNoAlias))
			{
				parameter.noalias  = true;
				consumed_qualifier = true;
			}
			else if (Match(TokenKind::KwOut))
			{
				parameter.out      = true;
				consumed_qualifier = true;
			}
			else if (Match(TokenKind::KwConsume))
			{
				parameter.is_consume = true;
				consumed_qualifier   = true;
			}
		}
		while (consumed_qualifier);

		parameter.type            = ParseType();
		std::optional<Token> name = Expect(TokenKind::Identifier, "expected parameter name");
		parameter.name            = name ? name->text : "<error>";
		parameter.name_span       = name ? name->span : Current().span;
		parameter.span.end        = Previous().span.end;
		return parameter;
	}

	std::unique_ptr<Stmt> Parser::ParseBlock()
	{
		NestingGuard depth_guard(m_nesting_depth);
		if (m_nesting_depth > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(Current());
			auto empty = std::make_unique<Stmt>(Stmt::Kind::Block);
			empty->span = Current().span;
			return empty;
		}
		std::optional<Token> open  = Expect(TokenKind::LeftBrace, "expected `{` to start a block");
		auto                 block = std::make_unique<Stmt>(Stmt::Kind::Block);
		block->span.begin          = open ? open->span.begin : Current().span.begin;
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const std::size_t     before    = m_consumed_tokens;
			std::unique_ptr<Stmt> statement = ParseStatement();
			if (statement)
			{
				block->statements.push_back(std::move(statement));
			}
			if (m_consumed_tokens == before)
			{
				Advance();
			}
		}
		std::optional<Token> close = Expect(TokenKind::RightBrace, "expected `}` to close block");
		block->span.end            = close ? close->span.end : Previous().span.end;
		return block;
	}

	bool Parser::IsVariableDeclarationStart() const
	{
		if (!Check(TokenKind::Identifier))
			return false;
		Lexer lookahead = m_lexer;
		Token token     = lookahead.Next();
		if (token.kind == TokenKind::Dot)
		{
			token = lookahead.Next();
			if (token.kind != TokenKind::Identifier)
				return false;
			token = lookahead.Next();
		}
		for (;;)
		{
			if (token.kind == TokenKind::Star)
			{
				token = lookahead.Next();
				continue;
			}
			if (token.kind == TokenKind::LeftBracket)
			{
				std::size_t depth = 1;
				while (depth != 0)
				{
					token = lookahead.Next();
					if (token.kind == TokenKind::End)
						return false;
					if (token.kind == TokenKind::LeftBracket)
						++depth;
					else if (token.kind == TokenKind::RightBracket)
						--depth;
				}
				token = lookahead.Next();
				continue;
			}
			break;
		}
		if (token.kind != TokenKind::Identifier)
			return false;
		const Token after_name = lookahead.Next();
		return after_name.kind == TokenKind::Equal || after_name.kind == TokenKind::Semicolon
		    || after_name.kind == TokenKind::KwElse;
	}

	bool Parser::IsTypedCompoundLiteralStart() const
	{
		if (!m_allow_struct_literal || Current().kind != TokenKind::Identifier)
			return false;
		Lexer lookahead = m_lexer;
		Token token     = lookahead.Next();
		if (token.kind == TokenKind::Dot)
		{
			token = lookahead.Next();
			if (token.kind != TokenKind::Identifier)
				return false;
			token = lookahead.Next();
		}
		while (token.kind == TokenKind::LeftBracket)
		{
			unsigned depth = 1;
			token          = lookahead.Next();
			if (token.kind == TokenKind::RightBracket)
				return false;
			while (depth > 0)
			{
				if (token.kind == TokenKind::End || token.kind == TokenKind::Semicolon
				    || token.kind == TokenKind::LeftBrace || token.kind == TokenKind::RightBrace)
					return false;
				if (token.kind == TokenKind::LeftBracket)
					++depth;
				else if (token.kind == TokenKind::RightBracket)
					--depth;
				token = lookahead.Next();
			}
		}
		return token.kind == TokenKind::LeftBrace;
	}

	std::unique_ptr<Stmt> Parser::ParseStatement()
	{
		if (Match(TokenKind::KwConst))
			return ParseVariableStatement(true);
		if (Check(TokenKind::KwSecret) || IsVariableDeclarationStart())
			return ParseVariableStatement(false);
		if (Match(TokenKind::KwIf))
			return ParseIfStatement();
		if (Check(TokenKind::Identifier) && Current().text == "nounroll")
		{
			Lexer       lookahead = m_lexer;
			const Token next      = lookahead.Next();
			if (next.kind == TokenKind::KwWhile || next.kind == TokenKind::KwFor)
			{
				const SourceSpan      prefix_begin = Advance().span;
				std::unique_ptr<Stmt> loop;
				if (Match(TokenKind::KwWhile))
					loop = ParseWhileStatement();
				else
				{
					Advance();  // consume `for`
					loop = ParseForStatement();
				}
				if (loop)
				{
					loop->no_unroll = true;
					loop->span      = SourceSpan::Join(prefix_begin, loop->span);
				}
				return loop;
			}
		}
		if (Match(TokenKind::KwWhile))
			return ParseWhileStatement();
		if (Match(TokenKind::KwFor))
			return ParseForStatement();
		if (Match(TokenKind::KwMatch))
			return ParseMatchStatement();
		if (Match(TokenKind::KwReturn))
			return ParseReturnStatement();
		if (Match(TokenKind::KwGoto))
			return ParseGotoStatement();
		if (Match(TokenKind::KwWrapping))
			return ParseWrappingStatement();
		if (Match(TokenKind::KwUnsafe))
			return ParseUnsafeStatement();
		if (Match(TokenKind::KwDefer))
			return ParseDeferStatement();
		if (Match(TokenKind::KwAssert))
			return ParseAssertStatement();
		if (Match(TokenKind::KwBreak))
		{
			auto statement           = std::make_unique<Stmt>(Stmt::Kind::Break);
			statement->span.begin    = Previous().span.begin;
			std::optional<Token> end = Expect(TokenKind::Semicolon, "expected `;` after `break`");
			statement->span.end      = end ? end->span.end : Previous().span.end;
			return statement;
		}
		if (Match(TokenKind::KwContinue))
		{
			auto statement        = std::make_unique<Stmt>(Stmt::Kind::Continue);
			statement->span.begin = Previous().span.begin;
			std::optional<Token> end =
				Expect(TokenKind::Semicolon, "expected `;` after `continue`");
			statement->span.end = end ? end->span.end : Previous().span.end;
			return statement;
		}
		if (Check(TokenKind::LeftBrace))
			return ParseBlock();
		if (Match(TokenKind::Semicolon))
		{
			auto statement  = std::make_unique<Stmt>(Stmt::Kind::Expression);
			statement->span = Previous().span;
			return statement;
		}
		return ParseExpressionOrAssignmentStatement();
	}

	std::unique_ptr<Stmt> Parser::ParseVariableStatement(bool leading_const)
	{
		const SourceSpan begin          = leading_const ? Previous().span : Current().span;
		bool             leading_secret = false;
		while (Check(TokenKind::KwConst) || Check(TokenKind::KwSecret))
		{
			if (Match(TokenKind::KwConst))
				leading_const = true;
			else if (Match(TokenKind::KwSecret))
				leading_secret = true;
		}
		auto statement = std::make_unique<Stmt>(Stmt::Kind::Variable);
		statement->type = ParseType(leading_const, &statement->array_extent, leading_secret);
		const bool view_or_pointer = statement->type.kind == TypeSyntax::Kind::Slice
		                          || statement->type.kind == TypeSyntax::Kind::Pointer;
		statement->is_const        = leading_const && !view_or_pointer;
		std::optional<Token> name  = Expect(TokenKind::Identifier, "expected variable name");
		statement->name            = name ? name->text : "<error>";
		statement->name_span       = name ? name->span : Current().span;
		if (Match(TokenKind::Equal))
		{
			statement->expression = ParseExpression();
		}
		else if (Match(TokenKind::KwElse))
		{
			statement->else_branch = ParseBlock();
			Match(TokenKind::Semicolon);
			statement->span = SourceSpan::Join(
				begin,
				statement->else_branch ? statement->else_branch->span : Previous().span
			);
			return statement;
		}
		else if (statement->is_const)
		{
			Error(Current(), "a `const` declaration requires an initializer");
		}
		std::optional<Token> end =
			Expect(TokenKind::Semicolon, "expected `;` after variable declaration");
		statement->span = SourceSpan::Join(begin, end ? end->span : Previous().span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseIfStatement()
	{
		NestingGuard depth_guard(m_nesting_depth);
		if (m_nesting_depth > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(Current());
			return nullptr;
		}
		const SourceSpan begin     = Previous().span;
		auto             statement = std::make_unique<Stmt>(Stmt::Kind::If);
		{
			StructLiteralGuard guard(m_allow_struct_literal, false);
			m_last_paren_outer_span = {};
			statement->condition    = ParseExpression();
			if (statement->condition
			    && m_last_paren_outer_span.end.offset > m_last_paren_outer_span.begin.offset
			    && statement->condition->span.begin.offset == m_last_paren_outer_span.begin.offset
			    && statement->condition->span.end.offset == m_last_paren_outer_span.end.offset)
				statement->condition->span = m_last_paren_inner_span;
		}
		statement->then_branch = ParseBlock();
		if (Match(TokenKind::KwElse))
		{
			if (Match(TokenKind::KwIf))
				statement->else_branch = ParseIfStatement();
			else
				statement->else_branch = ParseBlock();
		}
		statement->span = SourceSpan::Join(
			begin,
			statement->else_branch
				? statement->else_branch->span
				: (statement->then_branch ? statement->then_branch->span : begin)
		);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseWhileStatement()
	{
		const SourceSpan begin     = Previous().span;
		auto             statement = std::make_unique<Stmt>(Stmt::Kind::While);
		{
			StructLiteralGuard guard(m_allow_struct_literal, false);
			m_last_paren_outer_span = {};
			statement->condition    = ParseExpression();
			if (statement->condition
			    && m_last_paren_outer_span.end.offset > m_last_paren_outer_span.begin.offset
			    && statement->condition->span.begin.offset == m_last_paren_outer_span.begin.offset
			    && statement->condition->span.end.offset == m_last_paren_outer_span.end.offset)
				statement->condition->span = m_last_paren_inner_span;
		}
		while (Check(TokenKind::KwInvariant) || Check(TokenKind::KwDecreases))
		{
			if (Match(TokenKind::KwInvariant))
			{
				StructLiteralGuard guard(m_allow_struct_literal, false);
				auto               inv = ParseExpression();
				if (inv)
					statement->invariants.push_back(std::move(inv));
			}
			else if (Match(TokenKind::KwDecreases))
			{
				const Token        kw = Previous();
				StructLiteralGuard guard(m_allow_struct_literal, false);
				auto               dec = ParseExpression();
				if (statement->decreases)
					Error(kw, "duplicate `decreases` clause on loop");
				else
					statement->decreases = std::move(dec);
			}
		}
		statement->then_branch = ParseBlock();
		statement->span        = SourceSpan::Join(begin, statement->then_branch->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseForStatement()
	{
		const SourceSpan begin         = Previous().span;
		const bool       parenthesized = Match(TokenKind::LeftParen);
		if (parenthesized && IsCForClause())
			return ParseCForStatement(begin);

		auto statement            = std::make_unique<Stmt>(Stmt::Kind::RangeFor);
		statement->type           = ParseType();
		std::optional<Token> name = Expect(TokenKind::Identifier, "expected loop variable name");
		statement->name           = name ? name->text : "<error>";
		statement->name_span      = name ? name->span : Current().span;
		Expect(TokenKind::KwIn, "expected `in` in range-for statement");
		{
			StructLiteralGuard guard(m_allow_struct_literal, parenthesized);
			statement->expression = ParseExpression();
		}
		if (parenthesized)
			Expect(TokenKind::RightParen, "expected `)` after range-for clause");
		statement->then_branch = ParseBlock();
		statement->span        = SourceSpan::Join(begin, statement->then_branch->span);
		return statement;
	}

	bool Parser::IsCForClause() const
	{
		Lexer       lookahead   = m_lexer;
		Token       token       = Current();
		std::size_t parentheses = 0;
		std::size_t brackets    = 0;
		std::size_t braces      = 0;
		for (;;)
		{
			if (token.kind == TokenKind::End)
				return true;
			const bool top_level = parentheses == 0 && brackets == 0 && braces == 0;
			if (top_level && token.kind == TokenKind::KwIn)
				return false;
			if (top_level
			    && (token.kind == TokenKind::Semicolon || token.kind == TokenKind::RightParen))
				return true;

			switch (token.kind)
			{
				case TokenKind::LeftParen: ++parentheses; break;
				case TokenKind::RightParen:
					if (parentheses != 0)
						--parentheses;
					break;
				case TokenKind::LeftBracket: ++brackets; break;
				case TokenKind::RightBracket:
					if (brackets != 0)
						--brackets;
					break;
				case TokenKind::LeftBrace: ++braces; break;
				case TokenKind::RightBrace:
					if (braces != 0)
						--braces;
					break;
				default: break;
			}
			token = lookahead.Next();
		}
	}

	std::unique_ptr<Stmt> Parser::ParseCForStatement(SourceSpan begin)
	{
		auto statement = std::make_unique<Stmt>(Stmt::Kind::CFor);
		if (Match(TokenKind::Semicolon))
		{
			// Empty initializer.
		}
		else if (Match(TokenKind::KwConst))
			statement->initializer = ParseVariableStatement(true);
		else if (Check(TokenKind::KwSecret) || IsVariableDeclarationStart())
			statement->initializer = ParseVariableStatement(false);
		else
		{
			statement->initializer = ParseExpressionOrAssignmentClause(false);
			Expect(TokenKind::Semicolon, "expected `;` after for-loop initializer");
		}

		if (!Check(TokenKind::Semicolon))
			statement->condition = ParseExpression();
		Expect(TokenKind::Semicolon, "expected `;` after for-loop condition");

		if (!Check(TokenKind::RightParen))
			statement->iteration = ParseExpressionOrAssignmentClause(false);
		Expect(TokenKind::RightParen, "expected `)` after C-style for-loop clauses");
		while (Check(TokenKind::KwInvariant) || Check(TokenKind::KwDecreases))
		{
			if (Match(TokenKind::KwInvariant))
			{
				StructLiteralGuard guard(m_allow_struct_literal, false);
				auto               inv = ParseExpression();
				if (inv)
					statement->invariants.push_back(std::move(inv));
			}
			else if (Match(TokenKind::KwDecreases))
			{
				const Token        kw = Previous();
				StructLiteralGuard guard(m_allow_struct_literal, false);
				auto               dec = ParseExpression();
				if (statement->decreases)
					Error(kw, "duplicate `decreases` clause on loop");
				else
					statement->decreases = std::move(dec);
			}
		}
		statement->then_branch = ParseBlock();
		statement->span        = SourceSpan::Join(begin, statement->then_branch->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseMatchStatement()
	{
		const SourceSpan begin     = Previous().span;
		auto             statement = std::make_unique<Stmt>(Stmt::Kind::Match);
		{
			StructLiteralGuard guard(m_allow_struct_literal, false);
			statement->expression = ParseExpression();
		}
		if (!Expect(TokenKind::LeftBrace, "expected `{` before match arms"))
		{
			statement->span = SourceSpan::Join(begin, Previous().span);
			return statement;
		}
		bool saw_wildcard = false;
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const std::size_t     before = m_consumed_tokens;
			std::unique_ptr<Expr> pattern;
			if (Check(TokenKind::Identifier) && Current().text == "_")
			{
				saw_wildcard = true;
				Advance();
			}
			else
			{
				if (saw_wildcard)
					Error(Current(), "wildcard match arm must be last");
				pattern = ParsePatternExpression();
			}
			Expect(TokenKind::FatArrow, "expected `=>` after match pattern");
			statement->patterns.push_back(std::move(pattern));
			statement->arms.push_back(ParseBlock());
			Match(TokenKind::Comma);
			Match(TokenKind::Semicolon);
			if (m_consumed_tokens == before)
				Advance();
		}
		std::optional<Token> close = Expect(TokenKind::RightBrace, "expected `}` after match arms");
		if (statement->arms.empty())
			Error(close ? *close : Current(), "match statement must contain at least one arm");
		statement->span            = SourceSpan::Join(begin, close ? close->span : Previous().span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseReturnStatement()
	{
		const SourceSpan begin     = Previous().span;
		auto             statement = std::make_unique<Stmt>(Stmt::Kind::Return);
		if (!Check(TokenKind::Semicolon))
		{
			statement->expression = ParseExpression();
		}
		std::optional<Token> end =
			Expect(TokenKind::Semicolon, "expected `;` after return statement");
		statement->span = SourceSpan::Join(begin, end ? end->span : Previous().span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseGotoStatement()
	{
		const SourceSpan     begin  = Previous().span;
		auto                 result = std::make_unique<Stmt>(Stmt::Kind::Goto);
		std::optional<Token> name   = Expect(TokenKind::Identifier, "expected label after `goto`");
		result->name                = name ? name->text : "<error>";
		result->name_span           = name ? name->span : Current().span;
		std::optional<Token> end    = Expect(TokenKind::Semicolon, "expected `;` after `goto`");
		result->span                = SourceSpan::Join(begin, end ? end->span : Previous().span);
		return result;
	}

	std::unique_ptr<Stmt> Parser::ParseWrappingStatement()
	{
		const SourceSpan begin  = Previous().span;
		auto             result = std::make_unique<Stmt>(Stmt::Kind::Wrapping);
		result->then_branch     = ParseBlock();
		result->span            = SourceSpan::Join(begin, result->then_branch->span);
		return result;
	}

	std::unique_ptr<Stmt> Parser::ParseUnsafeStatement()
	{
		const SourceSpan begin  = Previous().span;
		auto             result = std::make_unique<Stmt>(Stmt::Kind::Unsafe);
		result->then_branch     = ParseBlock();
		result->span            = SourceSpan::Join(begin, result->then_branch->span);
		return result;
	}

	std::unique_ptr<Stmt> Parser::ParseDeferStatement()
	{
		NestingGuard depth_guard(m_nesting_depth);
		if (m_nesting_depth > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(Current());
			return nullptr;
		}
		const SourceSpan begin  = Previous().span;
		auto             result = std::make_unique<Stmt>(Stmt::Kind::Defer);
		result->then_branch     = Check(TokenKind::LeftBrace) ? ParseBlock() : ParseStatement();
		result->span =
			SourceSpan::Join(begin, result->then_branch ? result->then_branch->span : begin);
		return result;
	}

	std::unique_ptr<Stmt> Parser::ParseAssertStatement()
	{
		const SourceSpan begin = Previous().span;
		auto             result = std::make_unique<Stmt>(Stmt::Kind::Assert);
		result->condition       = ParseExpression();
		std::optional<Token> end = Expect(TokenKind::Semicolon, "expected `;` after `assert`");
		result->span = SourceSpan::Join(begin, end ? end->span : Previous().span);
		return result;
	}

	std::unique_ptr<Stmt> Parser::ParseExpressionOrAssignmentStatement()
	{
		auto statement = ParseExpressionOrAssignmentClause(true);
		if (!statement || statement->kind == Stmt::Kind::Label)
			return statement;
		std::optional<Token> end = Expect(TokenKind::Semicolon, "expected `;` after expression");
		statement->span.end      = end ? end->span.end : Previous().span.end;
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseExpressionOrAssignmentClause(bool allow_label)
	{
		auto expression = ParseExpression();
		if (!expression)
		{
			return nullptr;
		}
		auto statement        = std::make_unique<Stmt>();
		statement->span.begin = expression->span.begin;
		if (allow_label && expression->kind == Expr::Kind::Name && Match(TokenKind::Colon))
		{
			statement->kind = Stmt::Kind::Label;
			statement->name = expression->text;
			statement->name_span =
				expression->name_span.end.offset > expression->name_span.begin.offset
					? expression->name_span
					: expression->span;
			statement->span = SourceSpan::Join(expression->span, Previous().span);
			return statement;
		}
		if (Match(TokenKind::PlusPlus) || Match(TokenKind::MinusMinus))
		{
			const Token op       = Previous();
			statement->kind      = Stmt::Kind::Assignment;
			statement->operation = op.text;
			statement->condition = std::move(expression);
			statement->span      = SourceSpan::Join(statement->condition->span, op.span);
			return statement;
		}
		if (IsAssignmentOperator(Current().kind))
		{
			statement->kind       = Stmt::Kind::Assignment;
			statement->operation  = Advance().text;
			statement->condition  = std::move(expression);
			statement->expression = ParseExpression();
		}
		else
		{
			statement->kind       = Stmt::Kind::Expression;
			statement->expression = std::move(expression);
		}
		statement->span.end =
			statement->expression ? statement->expression->span.end : Previous().span.end;
		return statement;
	}

	std::unique_ptr<Expr> Parser::ParseExpression()
	{
		NestingGuard depth_guard(m_nesting_depth);
		if (m_nesting_depth > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(Current());
			m_last_expr_height = 0;
			return nullptr;
		}
		return ParseConditional();
	}

	std::unique_ptr<Expr> Parser::ParseConditional()
	{
		auto              condition = ParseBinary(1);
		const std::size_t cond_h    = condition ? m_last_expr_height : 0;
		if (!condition || !Match(TokenKind::Question))
		{
			m_last_expr_height = cond_h;
			return condition;
		}
		NestingGuard depth_guard(m_nesting_depth);
		if (m_nesting_depth > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(Previous());
			m_last_expr_height = cond_h;
			return condition;
		}
		auto expression        = std::make_unique<Expr>();
		expression->kind       = Expr::Kind::Conditional;
		expression->span.begin = condition->span.begin;
		expression->first      = std::move(condition);
		std::size_t second_h   = 0;
		{
			StructLiteralGuard guard(m_allow_struct_literal, true);
			expression->second = ParseExpression();
			second_h           = expression->second ? m_last_expr_height : 0;
		}
		Expect(TokenKind::Colon, "expected `:` in conditional expression");
		expression->third          = ParseConditional();
		const std::size_t third_h  = expression->third ? m_last_expr_height : 0;
		expression->span.end =
			expression->third ? expression->third->span.end : Previous().span.end;
		const std::size_t height = 1 + std::max({cond_h, second_h, third_h});
		if (height > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(Previous());
			m_last_expr_height = cond_h;
			return std::move(expression->first);
		}
		m_last_expr_height = height;
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParseBinary(int minimum_precedence)
	{
		auto        left   = ParseUnary();
		std::size_t left_h = left ? m_last_expr_height : 0;
		while (left)
		{
			const int precedence = BinaryPrecedence(Current().kind);
			if (precedence < minimum_precedence)
			{
				break;
			}
			const Token       operation = Advance();
			auto              right     = ParseBinary(precedence + 1);
			const std::size_t right_h   = right ? m_last_expr_height : 0;
			if (!right)
			{
				if (left_h < kMaxParseNestingDepth)
					Error(Current(), "expected expression after binary operator");
				m_last_expr_height = left_h;
				return left;
			}
			const std::size_t height = 1 + std::max(left_h, right_h);
			if (height > kMaxParseNestingDepth)
			{
				ReportNestingLimitExceeded(operation);
				continue;
			}
			auto expression = std::make_unique<Expr>(
				Expr::Kind::Binary,
				SourceSpan::Join(left->span, right->span)
			);
			expression->text   = operation.text;
			expression->first  = std::move(left);
			expression->second = std::move(right);
			left_h             = height;
			left               = std::move(expression);
		}
		m_last_expr_height = left_h;
		return left;
	}

	std::unique_ptr<Expr> Parser::ParseUnary()
	{
		if (Check(TokenKind::PlusPlus) || Check(TokenKind::MinusMinus))
		{
			NestingGuard depth_guard(m_nesting_depth);
			if (m_nesting_depth > kMaxParseNestingDepth)
			{
				ReportNestingLimitExceeded(Current());
				m_last_expr_height = 0;
				return nullptr;
			}
			const Token operation = Advance();
			Error(
				operation,
				"increment and decrement operators are statements, not expressions",
				"use postfix statement form `x++;` or `x--;`"
			);
			return ParseUnary();
		}
		if (Check(TokenKind::Plus) || Check(TokenKind::Minus) || Check(TokenKind::Bang)
		    || Check(TokenKind::Tilde) || Check(TokenKind::Ampersand) || Check(TokenKind::Star))
		{
			NestingGuard depth_guard(m_nesting_depth);
			if (m_nesting_depth > kMaxParseNestingDepth)
			{
				ReportNestingLimitExceeded(Current());
				m_last_expr_height = 0;
				return nullptr;
			}
			const Token       operation = Advance();
			auto              operand   = ParseUnary();
			const std::size_t operand_h = operand ? m_last_expr_height : 0;
			const std::size_t height    = 1 + operand_h;
			if (height > kMaxParseNestingDepth)
			{
				ReportNestingLimitExceeded(operation);
				m_last_expr_height = operand_h;
				return operand;
			}
			auto expression  = std::make_unique<Expr>();
			expression->kind = Expr::Kind::Unary;
			expression->text = operation.text;
			expression->span =
				operand ? SourceSpan::Join(operation.span, operand->span) : operation.span;
			expression->first  = std::move(operand);
			m_last_expr_height = height;
			return expression;
		}
		return ParsePostfix();
	}

	std::unique_ptr<Expr> Parser::ParsePostfix()
	{
		auto        expression = ParsePrimary();
		std::size_t expr_h     = expression ? m_last_expr_height : 0;
		while (expression)
		{
			if (Match(TokenKind::LeftParen))
			{
				const Token lparen   = Previous();
				std::size_t max_h    = expr_h;
				auto        call     = std::make_unique<Expr>();
				call->kind           = Expr::Kind::Call;
				call->span.begin     = expression->span.begin;
				if (!Check(TokenKind::RightParen))
				{
					StructLiteralGuard guard(m_allow_struct_literal, true);
					do
					{
						auto arg = ParseExpression();
						max_h    = std::max(max_h, arg ? m_last_expr_height : std::size_t{0});
						call->arguments.push_back(std::move(arg));
					}
					while (Match(TokenKind::Comma) && !Check(TokenKind::RightParen));
				}
				std::optional<Token> close =
					Expect(TokenKind::RightParen, "expected `)` after call arguments");
				call->span.end           = close ? close->span.end : Previous().span.end;
				const std::size_t height = 1 + max_h;
				if (height > kMaxParseNestingDepth)
				{
					ReportNestingLimitExceeded(lparen);
					continue;
				}
				call->first = std::move(expression);
				expr_h      = height;
				expression  = std::move(call);
				continue;
			}
			if (Match(TokenKind::LeftBracket))
			{
				const Token           lbracket = Previous();
				std::unique_ptr<Expr> index;
				std::size_t           index_h = 0;
				{
					StructLiteralGuard guard(m_allow_struct_literal, true);
					auto               first_index = ParseExpression();
					index_h                        = first_index ? m_last_expr_height : 0;
					index                          = std::move(first_index);
					if (Match(TokenKind::DotDot) || Match(TokenKind::DotDotEqual))
					{
						const Token       operation = Previous();
						auto              second    = ParseExpression();
						const std::size_t second_h  = second ? m_last_expr_height : 0;
						const std::size_t range_h   = 1 + std::max(index_h, second_h);
						if (range_h > kMaxParseNestingDepth)
							ReportNestingLimitExceeded(operation);
						else
						{
							auto range    = std::make_unique<Expr>();
							range->kind   = Expr::Kind::Range;
							range->text   = operation.text;
							range->first  = std::move(index);
							range->second = std::move(second);
							range->span   = SourceSpan::Join(
                                range->first ? range->first->span : operation.span,
                                range->second ? range->second->span : operation.span
                            );
							index_h = range_h;
							index   = std::move(range);
						}
					}
				}
				std::optional<Token> close =
					Expect(TokenKind::RightBracket, "expected `]` after index");
				const std::size_t height = 1 + std::max(expr_h, index_h);
				if (height > kMaxParseNestingDepth)
				{
					ReportNestingLimitExceeded(lbracket);
					continue;
				}
				auto indexed        = std::make_unique<Expr>();
				indexed->kind       = Expr::Kind::Index;
				indexed->span.begin = expression->span.begin;
				indexed->span.end   = close ? close->span.end : Previous().span.end;
				indexed->first      = std::move(expression);
				indexed->second     = std::move(index);
				expr_h              = height;
				expression          = std::move(indexed);
				continue;
			}
			if (Match(TokenKind::Dot))
			{
				const Token          dot = Previous();
				std::optional<Token> member_name =
					Expect(TokenKind::Identifier, "expected member name after `.`");
				const std::size_t height = 1 + expr_h;
				if (height > kMaxParseNestingDepth)
				{
					ReportNestingLimitExceeded(dot);
					continue;
				}
				auto member       = std::make_unique<Expr>();
				member->kind      = Expr::Kind::Member;
				member->span      = SourceSpan::Join(
                    expression->span,
                    member_name ? member_name->span : Previous().span
                );
				member->name_span = member_name ? member_name->span : Previous().span;
				member->text      = member_name ? member_name->text : "<error>";
				member->first     = std::move(expression);
				expr_h            = height;
				expression        = std::move(member);
				continue;
			}
			break;
		}
		m_last_expr_height = expr_h;
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParsePrimary()
	{
		if (Match(TokenKind::KwLut))
			return ParseLutExpression();
		if (Check(TokenKind::LeftBrace))
		{
			const SourceSpan begin = Current().span;
			return ParseCompoundLiteral(begin, nullptr);
		}
		if (IsTypedCompoundLiteralStart())
		{
			const SourceSpan begin = Current().span;
			auto             explicit_type =
				std::make_unique<TypeSyntax>(ParseType(false, nullptr));
			return ParseCompoundLiteral(begin, std::move(explicit_type));
		}
		if (Match(TokenKind::KwForall))
		{
			const Token kw         = Previous();
			auto        expression = std::make_unique<Expr>(Expr::Kind::Forall, kw.span);
			Expect(TokenKind::LeftParen, "expected `(` after `forall`");
			expression->type_operand = std::make_unique<TypeSyntax>(ParseType(false, nullptr));
			std::optional<Token> var =
				Expect(TokenKind::Identifier, "expected bound variable name in `forall`");
			expression->text      = var ? std::string(var->text) : "<error>";
			expression->name_span = var ? var->span : Current().span;
			Expect(TokenKind::KwIn, "expected `in` in `forall` binder");
			std::size_t first_h  = 0;
			std::size_t second_h = 0;
			{
				StructLiteralGuard guard(m_allow_struct_literal, true);
				expression->first = ParseExpression();
				first_h           = expression->first ? m_last_expr_height : 0;
				if (Match(TokenKind::DotDotEqual))
					expression->bool_value = true;
				else
				{
					Expect(TokenKind::DotDot, "expected `..` or `..=` in `forall` range");
					expression->bool_value = false;
				}
				expression->second = ParseExpression();
				second_h           = expression->second ? m_last_expr_height : 0;
			}
			Expect(TokenKind::RightParen, "expected `)` after `forall` binder");
			expression->third         = ParseExpression();
			const std::size_t third_h = expression->third ? m_last_expr_height : 0;
			expression->span          = SourceSpan::Join(
                kw.span,
                expression->third ? expression->third->span : Previous().span
            );
			const std::size_t height = 1 + std::max({first_h, second_h, third_h});
			if (height > kMaxParseNestingDepth)
			{
				ReportNestingLimitExceeded(kw);
				m_last_expr_height = 0;
				return nullptr;
			}
			m_last_expr_height = height;
			return expression;
		}
		if (Match(TokenKind::KwOld))
		{
			const Token op         = Previous();
			auto        expression = std::make_unique<Expr>(Expr::Kind::Old, op.span);
			expression->text       = op.text;
			Expect(TokenKind::LeftParen, "expected `(` after `old`");
			std::size_t inner_h = 0;
			{
				StructLiteralGuard guard(m_allow_struct_literal, true);
				expression->first = ParseExpression();
				inner_h           = expression->first ? m_last_expr_height : 0;
			}
			std::optional<Token> close = Expect(TokenKind::RightParen, "expected `)` after `old`");
			expression->span = SourceSpan::Join(op.span, close ? close->span : Previous().span);
			const std::size_t height = 1 + inner_h;
			if (height > kMaxParseNestingDepth)
			{
				ReportNestingLimitExceeded(op);
				m_last_expr_height = inner_h;
				return std::move(expression->first);
			}
			m_last_expr_height = height;
			return expression;
		}
		if (Match(TokenKind::KwSizeof) || Match(TokenKind::KwAlignof))
		{
			const Token op         = Previous();
			auto        expression = std::make_unique<Expr>(
                op.kind == TokenKind::KwSizeof ? Expr::Kind::Sizeof : Expr::Kind::Alignof,
                op.span
            );
			expression->text = op.text;
			Expect(TokenKind::LeftParen, "expected `(` after `" + std::string(op.text) + "`");
			const bool leading_const = Match(TokenKind::KwConst);
			expression->type_operand =
				std::make_unique<TypeSyntax>(ParseType(leading_const, nullptr));
			std::optional<Token> close = Expect(
				TokenKind::RightParen,
				"expected `)` after type in `" + std::string(op.text) + "`"
			);
			expression->span   = SourceSpan::Join(op.span, close ? close->span : Previous().span);
			m_last_expr_height = 1;
			return expression;
		}
		const Token token = Current();
		Expr::Kind  kind;
		switch (token.kind)
		{
			case TokenKind::Integer: kind = Expr::Kind::Integer; break;
			case TokenKind::Float: kind = Expr::Kind::Float; break;
			case TokenKind::KwTrue:
			case TokenKind::KwFalse: kind = Expr::Kind::Bool; break;
			case TokenKind::KwNull: kind = Expr::Kind::Null; break;
			case TokenKind::String: kind = Expr::Kind::String; break;
			case TokenKind::ByteString: kind = Expr::Kind::ByteString; break;
			case TokenKind::ByteCharacter: kind = Expr::Kind::ByteCharacter; break;
			case TokenKind::Identifier: kind = Expr::Kind::Name; break;
			default:
				if (Match(TokenKind::Dot))
				{
					const SourceSpan     begin = Previous().span;
					std::optional<Token> name =
						Expect(TokenKind::Identifier, "expected enum case after `.`");
					auto shorthand       = std::make_unique<Expr>();
					shorthand->kind      = Expr::Kind::EnumShorthand;
					shorthand->text      = name ? name->text : "<error>";
					shorthand->span      = SourceSpan::Join(begin, name ? name->span : Previous().span);
					shorthand->name_span = name ? name->span : Previous().span;
					m_last_expr_height   = 1;
					return shorthand;
				}
				if (Match(TokenKind::LeftParen))
				{
					std::unique_ptr<Expr> expression;
					{
						StructLiteralGuard guard(m_allow_struct_literal, true);
						expression = ParseExpression();
					}
					std::optional<Token> close =
						Expect(TokenKind::RightParen, "expected `)` after expression");
					if (expression && close)
					{
						const SourceSpan inner_span = expression->span;
						expression->span            = SourceSpan::Join(token.span, close->span);
						m_last_paren_outer_span     = expression->span;
						m_last_paren_inner_span     = inner_span;
					}
					return expression;
				}
				Error(Current(), "expected an expression");
				if (!AtEnd() && !Check(TokenKind::RightBrace) && !Check(TokenKind::Semicolon)
				    && !Check(TokenKind::RightParen) && !Check(TokenKind::RightBracket))
					Advance();
				m_last_expr_height = 0;
				return nullptr;
		}
		Advance();
		auto expression        = std::make_unique<Expr>(kind, token.span);
		expression->name_span  = token.span;
		expression->text       = token.text;
		expression->bool_value = token.kind == TokenKind::KwTrue;
		if (token.kind == TokenKind::Integer)
		{
			const ParsedIntegerLiteral parsed = ParseIntegerLiteral(token.text);
			expression->integer_literal_valid = parsed.valid;
			expression->integer_value         = parsed.value;
			expression->integer_suffix_offset = static_cast<std::uint32_t>(parsed.numeric_length);
		}
		m_last_expr_height = 1;
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParseCompoundLiteral(
		SourceSpan                  begin,
		std::unique_ptr<TypeSyntax> explicit_type
	)
	{
		auto literal          = std::make_unique<Expr>(Expr::Kind::CompoundLiteral, begin);
		literal->type_operand = std::move(explicit_type);
		Expect(TokenKind::LeftBrace, "expected `{` to start compound literal");
		StructLiteralGuard guard(m_allow_struct_literal, true);
		std::size_t        max_h = 0;
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			Expr::InitializerItem item;
			item.span.begin = Current().span.begin;
			if (Check(TokenKind::Dot))
			{
				Lexer       lookahead  = m_lexer;
				const Token field_tok  = lookahead.Next();
				const Token equals_tok = lookahead.Next();
				if (field_tok.kind == TokenKind::Identifier && equals_tok.kind == TokenKind::Equal)
				{
					Advance();  // `.`
					const Token field_name = Advance();
					Advance();  // `=`
					item.field_name = field_name.text;
					item.name_span  = field_name.span;
				}
			}
			item.value    = ParseExpression();
			max_h         = std::max(max_h, item.value ? m_last_expr_height : std::size_t{0});
			item.span.end = item.value ? item.value->span.end : Previous().span.end;
			literal->initializers.push_back(std::move(item));
			if (!Match(TokenKind::Comma))
				break;
		}
		std::optional<Token> close =
			Expect(TokenKind::RightBrace, "expected `}` after compound literal");
		literal->span            = SourceSpan::Join(begin, close ? close->span : Previous().span);
		const std::size_t height = 1 + max_h;
		if (height > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(close ? *close : Previous());
			m_last_expr_height = 0;
			return nullptr;
		}
		m_last_expr_height = height;
		return literal;
	}

	std::unique_ptr<Expr> Parser::ParsePatternExpression()
	{
		auto              expression = ParseExpression();
		const std::size_t expr_h     = expression ? m_last_expr_height : 0;
		if (expression && (Match(TokenKind::DotDot) || Match(TokenKind::DotDotEqual)))
		{
			const Token       operation = Previous();
			auto              second    = ParseExpression();
			const std::size_t second_h  = second ? m_last_expr_height : 0;
			const std::size_t height    = 1 + std::max(expr_h, second_h);
			if (height > kMaxParseNestingDepth)
			{
				ReportNestingLimitExceeded(operation);
				m_last_expr_height = expr_h;
				return expression;
			}
			auto range    = std::make_unique<Expr>(Expr::Kind::Range, expression->span);
			range->text   = operation.text;
			range->first  = std::move(expression);
			range->second = std::move(second);
			if (range->second)
				range->span = SourceSpan::Join(range->first->span, range->second->span);
			m_last_expr_height = height;
			return range;
		}
		m_last_expr_height = expr_h;
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParseLutExpression()
	{
		const Token      kw    = Previous();
		const SourceSpan begin = kw.span;
		auto             table = std::make_unique<Expr>(Expr::Kind::Lut, begin);
		Expect(TokenKind::LeftParen, "expected `(` after `lut`");
		Expect(TokenKind::KwDefault, "expected `default` in lookup-table literal");
		Expect(TokenKind::Equal, "expected `=` after lookup-table default");
		table->first      = ParseExpression();
		std::size_t max_h = table->first ? m_last_expr_height : 0;
		Expect(TokenKind::RightParen, "expected `)` after lookup-table default");
		if (!Expect(TokenKind::LeftBrace, "expected `{` before lookup-table entries"))
		{
			table->span        = SourceSpan::Join(begin, Previous().span);
			m_last_expr_height = std::min(1 + max_h, kMaxParseNestingDepth);
			return table;
		}
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const std::size_t before = m_consumed_tokens;
			auto              pat    = ParsePatternExpression();
			max_h                    = std::max(max_h, pat ? m_last_expr_height : std::size_t{0});
			table->arguments.push_back(std::move(pat));
			Expect(TokenKind::FatArrow, "expected `=>` in lookup-table entry");
			auto val = ParsePatternExpression();
			max_h    = std::max(max_h, val ? m_last_expr_height : std::size_t{0});
			table->arguments.push_back(std::move(val));
			Expect(TokenKind::Semicolon, "expected `;` after lookup-table entry");
			if (m_consumed_tokens == before)
				Advance();
		}
		std::optional<Token> close =
			Expect(TokenKind::RightBrace, "expected `}` after lookup table");
		table->span              = SourceSpan::Join(begin, close ? close->span : Previous().span);
		const std::size_t height = 1 + max_h;
		if (height > kMaxParseNestingDepth)
		{
			ReportNestingLimitExceeded(kw);
			m_last_expr_height = 0;
			return nullptr;
		}
		m_last_expr_height = height;
		return table;
	}

	int Parser::BinaryPrecedence(TokenKind kind) const
	{
		switch (kind)
		{
			case TokenKind::OrOr: return 1;
			case TokenKind::AndAnd: return 2;
			case TokenKind::EqualEqual:
			case TokenKind::BangEqual: return 3;
			case TokenKind::Less:
			case TokenKind::LessEqual:
			case TokenKind::Greater:
			case TokenKind::GreaterEqual: return 4;
			case TokenKind::Pipe: return 5;
			case TokenKind::Caret: return 6;
			case TokenKind::Ampersand: return 7;
			case TokenKind::ShiftLeft:
			case TokenKind::ShiftRight: return 8;
			case TokenKind::Plus:
			case TokenKind::Minus: return 9;
			case TokenKind::Star:
			case TokenKind::Slash:
			case TokenKind::Percent: return 10;
			default: return -1;
		}
	}

	bool Parser::IsAssignmentOperator(TokenKind kind) const
	{
		switch (kind)
		{
			case TokenKind::Equal:
			case TokenKind::PlusEqual:
			case TokenKind::MinusEqual:
			case TokenKind::StarEqual:
			case TokenKind::SlashEqual:
			case TokenKind::PercentEqual:
			case TokenKind::AmpersandEqual:
			case TokenKind::PipeEqual:
			case TokenKind::CaretEqual:
			case TokenKind::ShiftLeftEqual:
			case TokenKind::ShiftRightEqual: return true;
			default: return false;
		}
	}
}  // namespace Rhenium
