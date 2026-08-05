#include "Semantics.h"

#include "Literals.h"
#include "StandardLibrary.h"

#include <algorithm>
#include <cctype>
#include <limits>
#include <sstream>
#include <unordered_set>

namespace Rhenium
{
	namespace
	{
		bool IsIntegerTypeName(const std::string& name)
		{
			if (name == "usize" || name == "isize")
			{
				return true;
			}
			if (name.size() < 2 || (name[0] != 'u' && name[0] != 'i'))
			{
				return false;
			}
			return std::all_of(
				name.begin() + 1,
				name.end(),
				[](char value) { return std::isdigit(static_cast<unsigned char>(value)) != 0; }
			);
		}

		std::uint64_t UnsignedMaximum(std::uint32_t width)
		{
			return width >= 64 ? std::numeric_limits<std::uint64_t>::max()
			                   : ((std::uint64_t{1} << width) - 1);
		}

		std::uint64_t IntegerMaximum(const Type& type)
		{
			if (type.kind == Type::Kind::Enum && type.element)
			{
				return IntegerMaximum(*type.element);
			}
			if (type.kind != Type::Kind::Integer)
			{
				return 0;
			}
			if (!type.is_signed)
			{
				return UnsignedMaximum(type.bit_width);
			}
			return type.bit_width >= 64
			         ? static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())
			         : ((std::uint64_t{1} << (type.bit_width - 1)) - 1);
		}

		std::uint32_t PositiveValueBits(const Type& type)
		{
			if (type.kind == Type::Kind::Enum && type.element)
				return PositiveValueBits(*type.element);
			if (!type.IsConcreteInteger() && type.kind != Type::Kind::Enum)
				return 0;
			return type.bit_width - (type.is_signed ? 1u : 0u);
		}

		std::uint32_t BitLength(std::uint64_t value)
		{
			std::uint32_t bits = 0;
			while (value != 0)
			{
				++bits;
				value >>= 1;
			}
			return bits;
		}

		bool FitsPositiveBits(std::uint64_t value, std::uint32_t bits)
		{
			if (bits >= 64)
				return true;
			if (bits == 0)
				return value == 0;
			return value <= ((std::uint64_t{1} << bits) - 1);
		}

		bool NonnegativeBinaryResultFits(
			std::string_view operation,
			const Type&      type,
			const Interval&  left,
			const Interval&  right
		)
		{
			if (!left.known || !right.known)
				return false;
			const std::uint32_t bits = PositiveValueBits(type);
			if (!FitsPositiveBits(left.upper, bits))
				return false;
			if (operation == "<<")
			{
				if (left.upper == 0)
					return true;
				return right.upper <= std::numeric_limits<std::uint32_t>::max()
				    && BitLength(left.upper) + static_cast<std::uint32_t>(right.upper) <= bits;
			}
			if (!FitsPositiveBits(right.upper, bits))
				return false;
			if (operation == "+")
			{
				if (std::numeric_limits<std::uint64_t>::max() - left.upper >= right.upper)
					return FitsPositiveBits(left.upper + right.upper, bits);
				return bits >= 65;
			}
			if (operation == "-")
				return left.lower >= right.upper;
			if (operation == "*")
			{
				if (left.upper == 0 || right.upper == 0)
					return true;
				if (left.upper <= std::numeric_limits<std::uint64_t>::max() / right.upper)
					return FitsPositiveBits(left.upper * right.upper, bits);
				return BitLength(left.upper) + BitLength(right.upper) <= bits;
			}
			return true;
		}

		bool IsComparison(const std::string& operation)
		{
			return operation == "==" || operation == "!=" || operation == "<" || operation == "<="
			    || operation == ">" || operation == ">=";
		}

		bool IsArithmetic(const std::string& operation)
		{
			return operation == "+" || operation == "-" || operation == "*" || operation == "/"
			    || operation == "%" || operation == "&" || operation == "|" || operation == "^";
		}

		bool IsShift(const std::string& operation)
		{
			return operation == "<<" || operation == ">>";
		}

		bool Terminates(const Stmt* statement)
		{
			if (statement == nullptr)
			{
				return false;
			}
			if (statement->kind == Stmt::Kind::Return || statement->kind == Stmt::Kind::Break
			    || statement->kind == Stmt::Kind::Continue || statement->kind == Stmt::Kind::Goto)
			{
				return true;
			}
			if (statement->kind == Stmt::Kind::Block)
			{
				return !statement->statements.empty()
				    && Terminates(statement->statements.back().get());
			}
			if (statement->kind == Stmt::Kind::Wrapping)
				return Terminates(statement->then_branch.get());
			if (statement->kind == Stmt::Kind::If)
			{
				return Terminates(statement->then_branch.get())
				    && Terminates(statement->else_branch.get());
			}
			if (statement->kind == Stmt::Kind::Match)
			{
				if (!statement->exhaustive || statement->arms.empty())
					return false;
				return std::all_of(
					statement->arms.begin(),
					statement->arms.end(),
					[](const auto& arm) { return Terminates(arm.get()); }
				);
			}
			return false;
		}

		void CollectWrittenNames(
			const Expr*                    expression,
			const SemanticModel&           model,
			std::vector<std::string_view>& names
		)
		{
			if (expression == nullptr)
				return;
			if (expression->kind == Expr::Kind::Call && expression->first
			    && expression->first->kind == Expr::Kind::Name)
			{
				const auto function = model.functions.find(expression->first->text);
				if (function != model.functions.end())
					for (std::size_t index = 0; index < function->second.parameters.size()
					                            && index < expression->arguments.size();
					     ++index)
						if (function->second.parameters[index].out
						    && expression->arguments[index]->kind == Expr::Kind::Name)
							names.push_back(expression->arguments[index]->text);
			}
			CollectWrittenNames(expression->first.get(), model, names);
			CollectWrittenNames(expression->second.get(), model, names);
			CollectWrittenNames(expression->third.get(), model, names);
			for (const auto& argument: expression->arguments)
				CollectWrittenNames(argument.get(), model, names);
		}

		void CollectAssignedNames(
			const Stmt*                    statement,
			std::vector<std::string_view>& names,
			const SemanticModel&           model
		)
		{
			if (statement == nullptr)
				return;
			if (statement->kind == Stmt::Kind::Assignment && statement->condition
			    && statement->condition->kind == Expr::Kind::Name)
			{
				names.push_back(statement->condition->text);
			}
			CollectWrittenNames(statement->expression.get(), model, names);
			CollectWrittenNames(statement->condition.get(), model, names);
			CollectWrittenNames(statement->invariant.get(), model, names);
			for (const auto& pattern: statement->patterns)
				CollectWrittenNames(pattern.get(), model, names);
			for (const auto& child: statement->statements)
				CollectAssignedNames(child.get(), names, model);
			for (const auto& arm: statement->arms)
				CollectAssignedNames(arm.get(), names, model);
			CollectAssignedNames(statement->then_branch.get(), names, model);
			CollectAssignedNames(statement->else_branch.get(), names, model);
		}

		bool ContainsBreakForCurrentLoop(const Stmt* statement)
		{
			if (statement == nullptr)
				return false;
			if (statement->kind == Stmt::Kind::Break)
				return true;
			if (statement->kind == Stmt::Kind::While || statement->kind == Stmt::Kind::For)
				return false;
			for (const auto& child: statement->statements)
				if (ContainsBreakForCurrentLoop(child.get()))
					return true;
			for (const auto& arm: statement->arms)
				if (ContainsBreakForCurrentLoop(arm.get()))
					return true;
			return ContainsBreakForCurrentLoop(statement->then_branch.get())
			    || ContainsBreakForCurrentLoop(statement->else_branch.get());
		}

		void CollectGotoTargets(const Stmt* statement, std::vector<std::string_view>& targets)
		{
			if (statement == nullptr)
				return;
			if (statement->kind == Stmt::Kind::Goto)
			{
				const std::string_view name = statement->name;
				if (std::find(targets.begin(), targets.end(), name) == targets.end())
					targets.push_back(name);
			}
			for (const auto& child: statement->statements)
				CollectGotoTargets(child.get(), targets);
			for (const auto& arm: statement->arms)
				CollectGotoTargets(arm.get(), targets);
			CollectGotoTargets(statement->then_branch.get(), targets);
			CollectGotoTargets(statement->else_branch.get(), targets);
		}

		bool ContainsCall(const Expr* expression)
		{
			if (expression == nullptr)
				return false;
			if (expression->kind == Expr::Kind::Call)
				return true;
			if (ContainsCall(expression->first.get()) || ContainsCall(expression->second.get())
			    || ContainsCall(expression->third.get()))
				return true;
			for (const auto& argument: expression->arguments)
				if (ContainsCall(argument.get()))
					return true;
			return false;
		}

		bool PathDependsOn(std::string_view path, std::string_view name)
		{
			return path == name
			    || (path.size() > name.size() && path.compare(0, name.size(), name) == 0
			        && (path[name.size()] == '.' || path[name.size()] == '+'
			            || path[name.size()] == '-'));
		}

		std::optional<std::uint64_t> AutomaticElementSizeUpperBound(const Type& type)
		{
			auto rounded_integer_bytes = [](std::uint32_t bit_width) -> std::optional<std::uint64_t>
			{
				std::uint64_t bytes   = std::max<std::uint64_t>(1, (bit_width + 7u) / 8u);
				std::uint64_t rounded = 1;
				while (rounded < bytes)
				{
					if (rounded > std::numeric_limits<std::uint64_t>::max() / 2)
						return std::nullopt;
					rounded *= 2;
				}
				return rounded;
			};

			switch (type.kind)
			{
				case Type::Kind::Bool: return 1;
				case Type::Kind::Integer:
				case Type::Kind::Enum: return rounded_integer_bytes(type.bit_width);
				case Type::Kind::Pointer: return 8;
				case Type::Kind::Array:
					{
						if (!type.element)
							return std::nullopt;
						auto element = AutomaticElementSizeUpperBound(*type.element);
						if (!element
						    || (type.array_length != 0
						        && *element > std::numeric_limits<std::uint64_t>::max()
						                          / type.array_length))
							return std::nullopt;
						return *element * type.array_length;
					}
				case Type::Kind::Error:
				case Type::Kind::UntypedInteger:
				case Type::Kind::Void:
				case Type::Kind::DynamicArray:
				case Type::Kind::Slice: return std::nullopt;
			}
			return std::nullopt;
		}

		const Expr* ProofSummaryExpression(const FunctionDecl& function)
		{
			if (!function.body || function.body->kind != Stmt::Kind::Block
			    || function.body->statements.size() != 1)
				return nullptr;
			const Stmt* statement = function.body->statements.front().get();
			if (!statement || statement->kind != Stmt::Kind::Return || !statement->expression
			    || ContainsCall(statement->expression.get()))
				return nullptr;
			return statement->expression.get();
		}
	}  // namespace

	Type Type::Error() { return {}; }

	Type Type::UntypedInteger()
	{
		Type type;
		type.kind = Kind::UntypedInteger;
		return type;
	}

	Type Type::Void()
	{
		Type type;
		type.kind = Kind::Void;
		type.name = "void";
		return type;
	}

	Type Type::Bool()
	{
		Type type;
		type.kind      = Kind::Bool;
		type.bit_width = 1;
		type.name      = "bool";
		return type;
	}

	Type Type::Integer(std::uint32_t width, bool signedness, std::string integer_name)
	{
		Type type;
		type.kind      = Kind::Integer;
		type.bit_width = width;
		type.is_signed = signedness;
		type.name      = integer_name.empty() ? (signedness ? "i" : "u") + std::to_string(width)
		                                      : std::move(integer_name);
		return type;
	}

	Type Type::Array(Type element_type, std::uint64_t length)
	{
		Type type;
		type.kind         = Kind::Array;
		type.array_length = length;
		type.element      = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::DynamicArray(Type element_type)
	{
		Type type;
		type.kind    = Kind::DynamicArray;
		type.element = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::Slice(Type element_type, bool element_const)
	{
		Type type;
		type.kind     = Kind::Slice;
		type.is_const = element_const;
		type.element  = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::Pointer(Type element_type, bool element_const)
	{
		Type type;
		type.kind     = Kind::Pointer;
		type.is_const = element_const;
		type.element  = std::make_shared<Type>(std::move(element_type));
		return type;
	}

	Type Type::Enumeration(std::string enum_name, Type underlying)
	{
		Type type;
		type.kind      = Kind::Enum;
		type.name      = std::move(enum_name);
		type.bit_width = underlying.bit_width;
		type.is_signed = underlying.is_signed;
		type.element   = std::make_shared<Type>(std::move(underlying));
		return type;
	}

	std::string Type::ToString() const
	{
		switch (kind)
		{
			case Kind::Error: return "<error>";
			case Kind::UntypedInteger: return "integer literal";
			case Kind::Void: return "void";
			case Kind::Bool: return "bool";
			case Kind::Integer: return name;
			case Kind::Array:
				return (element ? element->ToString() : "<error>") + '['
				     + std::to_string(array_length) + ']';
			case Kind::DynamicArray: return (element ? element->ToString() : "<error>") + "[*]";
			case Kind::Slice:
				return std::string(is_const ? "const " : "")
				     + (element ? element->ToString() : "<error>") + "[]";
			case Kind::Pointer:
				return std::string(is_const ? "const " : "")
				     + (element ? element->ToString() : "<error>") + '*';
			case Kind::Enum: return name;
		}
		return "<error>";
	}

	bool Type::operator==(const Type& other) const
	{
		if (kind != other.kind)
		{
			return false;
		}
		switch (kind)
		{
			case Kind::Error: return true;
			case Kind::UntypedInteger:
			case Kind::Void:
			case Kind::Bool: return true;
			case Kind::Integer: return bit_width == other.bit_width && is_signed == other.is_signed;
			case Kind::Enum: return name == other.name;
			case Kind::Array:
				return array_length == other.array_length && element && other.element
				    && *element == *other.element;
			case Kind::DynamicArray: return element && other.element && *element == *other.element;
			case Kind::Slice:
			case Kind::Pointer:
				return is_const == other.is_const && element && other.element
				    && *element == *other.element;
		}
		return false;
	}

	const ExpressionInfo* SemanticModel::Get(const Expr* expression) const
	{
		const auto found = expressions.find(expression);
		return found == expressions.end() ? nullptr : &found->second;
	}

	ExpressionInfo* SemanticModel::Get(const Expr* expression)
	{
		const auto found = expressions.find(expression);
		return found == expressions.end() ? nullptr : &found->second;
	}

	SemanticModel TypeChecker::Check(const Module& module)
	{
		m_model = {};
		m_scopes.clear();
		m_current_function = nullptr;
		m_loop_depth       = 0;
		m_wrapping_depth   = 0;
		DeclareTopLevel(module);

		PushScope();
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind == Decl::Kind::Global && declaration->global
			    && declaration->global->value)
			{
				const auto symbol = m_model.globals.find(declaration->global->name);
				if (symbol != m_model.globals.end())
				{
					ExpressionInfo value =
						CheckExpression(*declaration->global->value, &symbol->second.type);
					MakeAssignable(
						*declaration->global->value,
						value,
						symbol->second.type,
						"global constant initializer"
					);
				}
			}
		}
		PopScope();

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind == Decl::Kind::Function && declaration->function
			    && !declaration->function->is_extern)
			{
				CheckFunction(*declaration->function);
			}
		}
		m_model.type_checked = !HasErrors(m_model.diagnostics);
		return std::move(m_model);
	}

	Type TypeChecker::ResolveType(const TypeSyntax& syntax)
	{
		if (syntax.kind == TypeSyntax::Kind::Array)
		{
			return syntax.element ? Type::Array(ResolveType(*syntax.element), syntax.array_length)
			                      : Type::Error();
		}
		if (syntax.kind == TypeSyntax::Kind::Slice)
		{
			return syntax.element ? Type::Slice(ResolveType(*syntax.element), syntax.is_const)
			                      : Type::Error();
		}
		if (syntax.kind == TypeSyntax::Kind::Pointer)
		{
			return syntax.element ? Type::Pointer(ResolveType(*syntax.element), syntax.is_const)
			                      : Type::Error();
		}
		if (syntax.name == "void")
			return Type::Void();
		if (syntax.name == "bool")
			return Type::Bool();
		if (syntax.name == "usize")
			return Type::Integer(64, false, "usize");
		if (syntax.name == "isize")
			return Type::Integer(64, true, "isize");
		if (IsIntegerTypeName(syntax.name))
		{
			try
			{
				const unsigned long width = std::stoul(syntax.name.substr(1));
				if (width == 0 || width > 65535)
				{
					AddError(syntax.span, "integer width must be between 1 and 65535 bits");
					return Type::Error();
				}
				return Type::Integer(
					static_cast<std::uint32_t>(width),
					syntax.name[0] == 'i',
					syntax.name
				);
			}
			catch (...)
			{
				AddError(syntax.span, "invalid integer type `" + syntax.name + "`");
				return Type::Error();
			}
		}
		const auto enumeration = m_model.enums.find(syntax.name);
		if (enumeration != m_model.enums.end())
		{
			return enumeration->second.type;
		}
		AddError(syntax.span, "unknown type `" + syntax.name + "`");
		return Type::Error();
	}

	Type TypeChecker::ResolveLocalType(const Stmt& statement)
	{
		if (!statement.array_extent)
			return ResolveType(statement.type);
		if (statement.type.kind != TypeSyntax::Kind::Array || !statement.type.element)
		{
			AddError(
				statement.type.span,
				"runtime-sized array extent does not describe an outermost array"
			);
			return Type::Error();
		}

		Type element = ResolveType(*statement.type.element);
		if (element.kind == Type::Kind::Void || element.kind == Type::Kind::Slice
		    || element.kind == Type::Kind::DynamicArray)
		{
			AddError(
				statement.type.element->span,
				"runtime-sized array element type must have fixed inline storage",
				"void, slices, and another runtime-sized array cannot be inline elements"
			);
			return Type::Error();
		}

		auto contains_function_call = [&](const auto& self, const Expr* expression) -> bool
		{
			if (expression == nullptr)
				return false;
			if (expression->kind == Expr::Kind::Call && expression->first
			    && expression->first->kind == Expr::Kind::Name
			    && !IsIntegerTypeName(expression->first->text)
			    && m_model.enums.count(expression->first->text) == 0)
				return true;
			if (self(self, expression->first.get()) || self(self, expression->second.get())
			    || self(self, expression->third.get()))
				return true;
			for (const auto& argument: expression->arguments)
				if (self(self, argument.get()))
					return true;
			return false;
		};
		if (contains_function_call(contains_function_call, statement.array_extent.get()))
			AddError(
				statement.array_extent->span,
				"runtime array extent must be call-free",
				"compute a function result in a scalar local before declaring the array"
			);

		ExpressionInfo extent = CheckExpression(*statement.array_extent);
		if (!extent.type.IsConcreteInteger() || extent.type.is_signed)
		{
			AddError(
				statement.array_extent->span,
				"runtime array extent must have an unsigned integer type",
				"got " + extent.type.ToString()
			);
			return Type::Error();
		}
		return Type::DynamicArray(std::move(element));
	}

	void TypeChecker::DeclareTopLevel(const Module& module)
	{
		std::unordered_set<std::string> names;
		std::unordered_set<const Decl*> duplicate_declarations;
		for (const auto& declaration: module.declarations)
		{
			const std::string* name = nullptr;
			if (declaration->function)
				name = &declaration->function->name;
			else if (declaration->enumeration)
				name = &declaration->enumeration->name;
			else if (declaration->global)
				name = &declaration->global->name;
			if (name != nullptr && !names.insert(*name).second)
			{
				AddError(declaration->span, "duplicate top-level declaration `" + *name + "`");
				duplicate_declarations.insert(declaration.get());
			}
		}

		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind != Decl::Kind::Enum || !declaration->enumeration)
			{
				continue;
			}
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			const EnumDecl& enumeration = *declaration->enumeration;
			if (IsRuntimeReservedName(enumeration.name))
			{
				AddError(
					enumeration.span,
					"top-level name `" + enumeration.name + "` is reserved by the runtime"
				);
				continue;
			}
			if (m_model.enums.count(enumeration.name) != 0)
			{
				AddError(enumeration.span, "duplicate enum declaration `" + enumeration.name + "`");
				continue;
			}
			Type underlying = ResolveType(enumeration.underlying_type);
			if (!underlying.IsConcreteInteger())
			{
				AddError(
					enumeration.underlying_type.span,
					"enum underlying type must be an integer type"
				);
				underlying = Type::Integer(32, false, "u32");
			}
			EnumSymbol symbol;
			symbol.declaration                = &enumeration;
			symbol.name                       = enumeration.name;
			symbol.type                       = Type::Enumeration(enumeration.name, underlying);
			const std::uint64_t maximum       = IntegerMaximum(underlying);
			std::uint64_t       next          = 0;
			bool                next_is_valid = true;
			for (const EnumCase& item: enumeration.cases)
			{
				if (item.value)
				{
					if (item.value->kind != Expr::Kind::Integer)
						AddError(item.value->span, "enum case value must be an integer literal");
					else
					{
						const ParsedIntegerLiteral parsed = ParseIntegerLiteral(item.value->text);
						if (!parsed.valid)
							AddError(item.value->span, "invalid enum case value", parsed.error);
						else
						{
							next          = parsed.value;
							next_is_valid = true;
							if (!parsed.suffix.empty())
							{
								const Type explicit_type =
									ResolveType(TypeSyntax::Named(parsed.suffix, item.value->span));
								if (!explicit_type.IsError() && explicit_type != underlying)
									AddError(
										item.value->span,
										"enum case value suffix must match the underlying type",
										"expected " + underlying.ToString() + ", got "
											+ explicit_type.ToString()
									);
							}
						}
					}
				}
				if (!next_is_valid || next > maximum)
				{
					AddError(item.span, "enum case value does not fit " + underlying.ToString());
					next = maximum;
				}
				if (!symbol.cases.emplace(item.name, next).second)
				{
					AddError(item.span, "duplicate enum case `" + item.name + "`");
				}
				if (next == maximum)
					next_is_valid = false;
				else
					++next;
			}
			m_model.enums.emplace(enumeration.name, std::move(symbol));
		}

		for (const auto& declaration: module.declarations)
		{
			if (duplicate_declarations.count(declaration.get()) != 0)
				continue;
			if (declaration->kind == Decl::Kind::Global && declaration->global)
			{
				const GlobalDecl& global = *declaration->global;
				if (IsRuntimeReservedName(global.name))
				{
					AddError(
						global.span,
						"top-level name `" + global.name + "` is reserved by the runtime"
					);
					continue;
				}
				GlobalSymbol symbol{&global, global.name, ResolveType(global.type)};
				if (!m_model.globals.emplace(global.name, std::move(symbol)).second)
				{
					AddError(global.span, "duplicate global declaration `" + global.name + "`");
				}
			}
			else if (declaration->kind == Decl::Kind::Function && declaration->function)
			{
				const FunctionDecl& function = *declaration->function;
				if (IsRuntimeReservedName(function.name))
				{
					AddError(
						function.span,
						"top-level name `" + function.name + "` is reserved by the runtime"
					);
					continue;
				}
				FunctionSymbol symbol;
				symbol.declaration = &function;
				symbol.name        = function.name;
				symbol.return_type = ResolveType(function.return_type);
				if (symbol.return_type.kind == Type::Kind::Slice
				    || symbol.return_type.kind == Type::Kind::Array)
					AddError(
						function.return_type.span,
						"array and slice return types are not available in the proved native "
						"subset",
						"return a scalar or write through a proved slice/out parameter"
					);
				symbol.is_extern = function.is_extern;
				symbol.is_export = function.is_export;
				for (const Parameter& parameter: function.parameters)
				{
					Type type = ResolveType(parameter.type);
					if (type.kind == Type::Kind::Void)
						AddError(parameter.span, "parameter type cannot be void");
					if (type.kind == Type::Kind::Array)
						AddError(
							parameter.span,
							"by-value array parameters are not part of the native ABI",
							"use `const T[]` or `T[]`; arrays convert to compatible slices at calls"
						);
					if (parameter.noalias && type.kind != Type::Kind::Slice
					    && type.kind != Type::Kind::Pointer)
					{
						AddError(parameter.span, "`noalias` requires a slice or pointer parameter");
					}
					if (parameter.out && type.kind != Type::Kind::Integer
					    && type.kind != Type::Kind::Bool && type.kind != Type::Kind::Enum
					    && type.kind != Type::Kind::Pointer)
					{
						AddError(
							parameter.span,
							"`out` currently requires a scalar or raw-pointer type",
							"slice and aggregate out-parameter ABI lowering is not implemented"
						);
					}
					symbol.parameters.push_back(
						ParameterSymbol{
							parameter.name,
							std::move(type),
							parameter.noalias,
							parameter.out
						}
					);
				}
				if (!m_model.functions.emplace(function.name, std::move(symbol)).second)
				{
					AddError(
						function.span,
						"duplicate function declaration `" + function.name + "`"
					);
				}
			}
		}
	}

	void TypeChecker::CheckFunction(const FunctionDecl& function)
	{
		const auto found = m_model.functions.find(function.name);
		if (found == m_model.functions.end())
		{
			return;
		}
		m_current_function = &found->second;
		m_wrapping_depth   = 0;
		m_labels.clear();
		m_gotos.clear();
		ValidateJumps(function);
		PushScope();
		for (const ParameterSymbol& parameter: m_current_function->parameters)
		{
			if (!m_scopes.back()
			         .emplace(
						 parameter.name,
						 Variable{
							 parameter.type,
							 parameter.out || parameter.type.kind != Type::Kind::Slice
						 }
					 )
			         .second)
			{
				AddError(function.span, "duplicate parameter `" + parameter.name + "`");
			}
		}
		for (const auto& contract: function.contracts)
		{
			const Type     bool_type = Type::Bool();
			ExpressionInfo condition = CheckExpression(*contract, &bool_type);
			if (condition.type != Type::Bool() && !condition.type.IsError())
			{
				AddError(
					contract->span,
					"`requires` expression must have type bool",
					"got " + condition.type.ToString()
				);
			}
		}
		if (function.body)
		{
			CheckStatement(*function.body);
			if (m_current_function->return_type.kind != Type::Kind::Void
			    && !Terminates(function.body.get()))
			{
				AddError(
					function.span,
					"not every path in `" + function.name + "` returns a value"
				);
			}
		}
		PopScope();
		m_current_function = nullptr;
		m_wrapping_depth   = 0;
	}

	void TypeChecker::CollectJumps(const Stmt& statement, bool label_allowed)
	{
		if (statement.kind == Stmt::Kind::Label)
		{
			if (!label_allowed)
				AddError(
					statement.span,
					"label `" + statement.name + "` is nested inside structured control flow",
					"labels must be direct children of the function body so `goto` cannot enter a "
					"nested scope"
				);
			for (const Stmt* previous: m_labels)
				if (previous->name == statement.name)
				{
					AddError(statement.name_span, "duplicate label `" + statement.name + "`");
					break;
				}
			m_labels.push_back(&statement);
		}
		else if (statement.kind == Stmt::Kind::Goto)
			m_gotos.push_back(&statement);

		for (const auto& child: statement.statements)
			CollectJumps(*child, false);
		for (const auto& arm: statement.arms)
			CollectJumps(*arm, false);
		if (statement.then_branch)
			CollectJumps(*statement.then_branch, false);
		if (statement.else_branch)
			CollectJumps(*statement.else_branch, false);
	}

	void TypeChecker::ValidateJumps(const FunctionDecl& function)
	{
		if (!function.body)
			return;
		if (function.body->kind == Stmt::Kind::Block)
			for (const auto& child: function.body->statements)
				CollectJumps(*child, true);
		else
			CollectJumps(*function.body, false);

		for (const Stmt* jump: m_gotos)
		{
			const Stmt* target = nullptr;
			for (const Stmt* label: m_labels)
				if (label->name == jump->name)
				{
					target = label;
					break;
				}
			if (!target)
			{
				AddError(jump->name_span, "unknown label `" + jump->name + "`");
				continue;
			}
			if (jump->span.begin.offset >= target->span.begin.offset
			    || function.body->kind != Stmt::Kind::Block)
				continue;
			for (const auto& child: function.body->statements)
			{
				if (child->kind != Stmt::Kind::Variable
				    || child->span.begin.offset <= jump->span.begin.offset
				    || child->span.begin.offset >= target->span.begin.offset)
					continue;
				AddError(
					jump->span,
					"goto to `" + jump->name + "` crosses initialization of `" + child->name + "`",
					"move the label before the declaration or restructure the control flow"
				);
				break;
			}
		}
	}

	void TypeChecker::CheckStatement(const Stmt& statement)
	{
		switch (statement.kind)
		{
			case Stmt::Kind::Block:
				PushScope();
				for (const auto& child: statement.statements)
					CheckStatement(*child);
				PopScope();
				break;
			case Stmt::Kind::Variable:
				{
					Type type                           = ResolveLocalType(statement);
					m_model.statement_types[&statement] = type;
					if (statement.is_const && !statement.expression)
						AddError(
							statement.span,
							"local `const` declaration requires an initializer"
						);
					if (type.kind == Type::Kind::Void)
						AddError(statement.span, "local variable type cannot be void");
					if (type.kind == Type::Kind::Slice)
						AddError(
							statement.span,
							"local slice bindings are not available in the proved language subset",
							"use slice parameters and pass arrays directly to slice parameters"
						);
					if (type.kind == Type::Kind::DynamicArray && statement.is_const)
						AddError(
							statement.span,
							"runtime-sized automatic arrays must be declared with `var`"
						);
					if (type.kind == Type::Kind::DynamicArray && statement.expression)
						AddError(
							statement.expression->span,
							"runtime-sized array initializers are not implemented",
							"the automatic array is zero-initialized"
						);
					if (statement.expression)
					{
						ExpressionInfo value = CheckExpression(
							*statement.expression,
							type.kind == Type::Kind::DynamicArray ? nullptr : &type
						);
						if (type.kind != Type::Kind::DynamicArray)
							MakeAssignable(
								*statement.expression,
								value,
								type,
								"variable initializer"
							);
					}
					if (m_scopes.empty())
						PushScope();
					if (LookupVariable(statement.name) != nullptr)
					{
						AddError(
							statement.span,
							"local declaration shadows an existing variable `" + statement.name
								+ "`",
							"shadowing is rejected so proof facts have one stable source name"
						);
					}
					else
						m_scopes.back().emplace(
							statement.name,
							Variable{type, !statement.is_const}
						);
					break;
				}
			case Stmt::Kind::Expression:
				if (statement.expression)
					CheckExpression(*statement.expression);
				break;
			case Stmt::Kind::Assignment:
				{
					if (!statement.condition || !statement.expression)
						break;
					ExpressionInfo target = CheckExpression(*statement.condition);
					if (!target.is_lvalue)
					{
						AddError(statement.condition->span, "assignment target is not an lvalue");
					}
					else if (!target.is_mutable)
					{
						AddError(statement.condition->span, "assignment target is not mutable");
					}
					if (target.type.kind == Type::Kind::DynamicArray)
						AddError(
							statement.condition->span,
							"runtime-sized automatic arrays cannot be assigned as whole values",
							"assign elements or pass the array as a temporary slice view"
						);
					const bool shift_assignment =
						statement.operation == "<<=" || statement.operation == ">>=";
					ExpressionInfo value = CheckExpression(
						*statement.expression,
						shift_assignment ? nullptr : &target.type
					);
					if (shift_assignment)
					{
						if (!value.type.IsInteger()
						    || (value.type.IsConcreteInteger() && value.type.is_signed))
							AddError(
								statement.expression->span,
								"augmented-assignment shift count must be an unsigned integer"
							);
					}
					else
						MakeAssignable(*statement.expression, value, target.type, "assignment");
					if (statement.operation != "=" && !target.type.IsConcreteInteger())
					{
						AddError(statement.span, "augmented assignment requires an integer lvalue");
					}
					break;
				}
			case Stmt::Kind::Return:
				if (m_current_function == nullptr)
					break;
				if (statement.expression)
				{
					ExpressionInfo value =
						CheckExpression(*statement.expression, &m_current_function->return_type);
					MakeAssignable(
						*statement.expression,
						value,
						m_current_function->return_type,
						"return value"
					);
				}
				else if (m_current_function->return_type.kind != Type::Kind::Void)
				{
					AddError(statement.span, "non-void function must return a value");
				}
				break;
			case Stmt::Kind::If:
				{
					const Type     bool_type = Type::Bool();
					ExpressionInfo condition = CheckExpression(*statement.condition, &bool_type);
					if (condition.type != Type::Bool() && !condition.type.IsError())
						AddError(statement.condition->span, "if condition must have type bool");
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					if (statement.else_branch)
						CheckStatement(*statement.else_branch);
					break;
				}
			case Stmt::Kind::While:
				{
					const Type     bool_type = Type::Bool();
					ExpressionInfo condition = CheckExpression(*statement.condition, &bool_type);
					if (condition.type != Type::Bool() && !condition.type.IsError())
						AddError(statement.condition->span, "while condition must have type bool");
					if (statement.invariant)
					{
						ExpressionInfo invariant =
							CheckExpression(*statement.invariant, &bool_type);
						if (invariant.type != Type::Bool() && !invariant.type.IsError())
							AddError(
								statement.invariant->span,
								"loop invariant must have type bool"
							);
					}
					++m_loop_depth;
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					--m_loop_depth;
					break;
				}
			case Stmt::Kind::For:
				{
					ExpressionInfo sequence  = CheckExpression(*statement.expression);
					Type           loop_type = ResolveType(statement.type);
					if (!sequence.type.IsSequence() || !sequence.type.element)
					{
						AddError(
							statement.expression->span,
							"range-for expression must be an array or slice"
						);
					}
					else if (loop_type != *sequence.type.element)
					{
						AddError(
							statement.type.span,
							"range-for variable has the wrong type",
							"expected " + sequence.type.element->ToString() + ", got "
								+ loop_type.ToString()
						);
					}
					PushScope();
					if (LookupVariable(statement.name) != nullptr)
						AddError(
							statement.span,
							"loop variable shadows an existing variable `" + statement.name + "`",
							"shadowing is rejected so proof facts have one stable source name"
						);
					else
						m_scopes.back().emplace(statement.name, Variable{loop_type, false});
					++m_loop_depth;
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					--m_loop_depth;
					PopScope();
					break;
				}
			case Stmt::Kind::Match:
				{
					ExpressionInfo value = CheckExpression(*statement.expression);
					if ((!value.type.IsConcreteInteger() && value.type.kind != Type::Kind::Enum
					     && value.type != Type::Bool())
					    && !value.type.IsError())
						AddError(
							statement.expression->span,
							"match value must be an integer, bool, or enum"
						);

					std::vector<std::pair<std::uint64_t, std::uint64_t>> coverage;
					bool                                                 wildcard = false;
					for (std::size_t index = 0; index < statement.arms.size(); ++index)
					{
						if (index >= statement.patterns.size() || !statement.patterns[index])
						{
							if (wildcard)
								AddError(
									statement.span,
									"match contains more than one wildcard arm"
								);
							wildcard = true;
						}
						else if (auto bounds = CheckConstantPattern(
									 *statement.patterns[index],
									 &value.type,
									 "match pattern"
								 ))
						{
							for (const auto& previous: coverage)
								if (bounds->first <= previous.second
								    && previous.first <= bounds->second)
									AddError(
										statement.patterns[index]->span,
										"overlapping or duplicate match pattern"
									);
							coverage.push_back(*bounds);
						}
						CheckStatement(*statement.arms[index]);
					}

					auto covers = [&](std::uint64_t candidate)
					{
						return std::any_of(
							coverage.begin(),
							coverage.end(),
							[candidate](const auto& range)
							{ return range.first <= candidate && candidate <= range.second; }
						);
					};
					bool exhaustive = wildcard;
					if (!exhaustive && value.type == Type::Bool())
						exhaustive = covers(0) && covers(1);
					if (!exhaustive && value.type.kind == Type::Kind::Enum)
					{
						const auto enumeration = m_model.enums.find(value.type.name);
						exhaustive             = enumeration != m_model.enums.end();
						if (enumeration != m_model.enums.end())
							for (const auto& [name, enum_value]: enumeration->second.cases)
							{
								(void)name;
								exhaustive = exhaustive && covers(enum_value);
							}
					}
					if (!exhaustive && value.type.IsUnsignedInteger() && value.type.bit_width <= 64
					    && !coverage.empty())
					{
						std::sort(coverage.begin(), coverage.end());
						const std::uint64_t maximum         = IntegerMaximum(value.type);
						std::uint64_t       next            = 0;
						bool                reached_maximum = false;
						exhaustive                          = true;
						for (const auto& range: coverage)
						{
							if (range.first > next)
							{
								exhaustive = false;
								break;
							}
							if (range.second >= maximum)
							{
								reached_maximum = true;
								break;
							}
							next = std::max(next, range.second + 1);
						}
						exhaustive = exhaustive && reached_maximum;
					}
					statement.exhaustive = exhaustive;
					if (!exhaustive)
						AddError(
							statement.span,
							"match is not exhaustive",
							"add a final `_ => { ... }` arm or cover every value"
						);
					break;
				}
			case Stmt::Kind::Break:
			case Stmt::Kind::Continue:
				if (m_loop_depth == 0)
					AddError(
						statement.span,
						statement.kind == Stmt::Kind::Break ? "`break` used outside a loop"
															: "`continue` used outside a loop"
					);
				break;
			case Stmt::Kind::Goto:
			case Stmt::Kind::Label: break;
			case Stmt::Kind::Wrapping:
				++m_wrapping_depth;
				if (statement.then_branch)
					CheckStatement(*statement.then_branch);
				--m_wrapping_depth;
				break;
		}
	}

	ExpressionInfo TypeChecker::CheckExpression(const Expr& expression, const Type* expected)
	{
		ExpressionInfo result;
		switch (expression.kind)
		{
			case Expr::Kind::Integer:
				{
					const ParsedIntegerLiteral parsed = ParseIntegerLiteral(expression.text);
					if (!parsed.valid)
					{
						AddError(
							expression.span,
							"invalid integer literal `" + expression.text + "`",
							parsed.error
						);
						result.type = Type::Error();
						break;
					}
					result.interval = Interval::Exact(parsed.value);
					if (parsed.suffix.empty())
					{
						result.type = Type::UntypedInteger();
						if (expected
						    && (expected->IsConcreteInteger()
						        || expected->kind == Type::Kind::Enum))
						{
							result.type = *expected;
						}
					}
					else
					{
						TypeSyntax suffix = TypeSyntax::Named(parsed.suffix, expression.span);
						result.type       = ResolveType(suffix);
						if (result.type.IsConcreteInteger()
						    && !FitsPositiveBits(parsed.value, PositiveValueBits(result.type)))
						{
							AddError(
								expression.span,
								"integer literal does not fit " + result.type.ToString()
							);
						}
					}
					break;
				}
			case Expr::Kind::Bool:
				result.type     = Type::Bool();
				result.interval = Interval::Exact(expression.bool_value ? 1 : 0);
				break;
			case Expr::Kind::ByteCharacter:
				{
					const DecodedByteLiteral decoded = DecodeByteLiteral(expression.text);
					if (!decoded.valid || decoded.bytes.size() != 1)
					{
						AddError(
							expression.span,
							"byte character literal must encode exactly one byte",
							decoded.valid ? "got " + std::to_string(decoded.bytes.size()) + " bytes"
										  : decoded.error
						);
						result.type = Type::Error();
						break;
					}
					result.type     = Type::Integer(8, false, "u8");
					result.interval = Interval::Exact(decoded.bytes.front());
					break;
				}
			case Expr::Kind::ByteString:
			case Expr::Kind::String:
				{
					const DecodedByteLiteral decoded = DecodeByteLiteral(expression.text);
					if (!decoded.valid)
					{
						AddError(expression.span, "invalid string literal", decoded.error);
						result.type = Type::Error();
						break;
					}
					result.type = Type::Array(Type::Integer(8, false, "u8"), decoded.bytes.size());
					result.type.is_const = true;
					break;
				}
			case Expr::Kind::Name:
				{
					const Variable* variable = LookupVariable(expression.text);
					if (variable)
					{
						result.type       = variable->type;
						result.is_lvalue  = true;
						result.is_mutable = variable->is_mutable;
						break;
					}
					const auto global = m_model.globals.find(expression.text);
					if (global != m_model.globals.end())
					{
						result.type       = global->second.type;
						result.is_lvalue  = true;
						result.is_mutable = false;
						if (global->second.declaration && global->second.declaration->value)
						{
							const ExpressionInfo* initializer =
								m_model.Get(global->second.declaration->value.get());
							if (initializer)
								result.interval = initializer->interval;
						}
						break;
					}
					AddError(expression.span, "unknown name `" + expression.text + "`");
					result.type = Type::Error();
					break;
				}
			case Expr::Kind::EnumShorthand:
				if (expected && expected->kind == Type::Kind::Enum)
				{
					const auto enumeration = m_model.enums.find(expected->name);
					if (enumeration != m_model.enums.end()
					    && enumeration->second.cases.count(expression.text) != 0)
					{
						result.type = *expected;
						result.interval =
							Interval::Exact(enumeration->second.cases.at(expression.text));
						break;
					}
				}
				AddError(
					expression.span,
					"cannot resolve enum shorthand `." + expression.text
						+ "` without a matching enum context"
				);
				result.type = Type::Error();
				break;
			case Expr::Kind::Unary:
				{
					ExpressionInfo operand =
						expression.first ? CheckExpression(*expression.first) : ExpressionInfo{};
					if (expression.text == "!")
					{
						if (operand.type != Type::Bool() && !operand.type.IsError())
							AddError(expression.span, "operator `!` requires bool");
						result.type = Type::Bool();
					}
					else if (expression.text == "&")
					{
						if (!operand.is_lvalue)
							AddError(expression.span, "address-of requires an lvalue");
						result.type = Type::Pointer(operand.type, !operand.is_mutable);
					}
					else if (expression.text == "*")
					{
						if (operand.type.kind != Type::Kind::Pointer || !operand.type.element)
						{
							AddError(expression.span, "dereference requires a pointer");
							result.type = Type::Error();
						}
						else
						{
							result.type       = *operand.type.element;
							result.is_lvalue  = true;
							result.is_mutable = !operand.type.is_const;
						}
					}
					else
					{
						if (!operand.type.IsInteger())
							AddError(
								expression.span,
								"integer unary operator requires an integer operand"
							);
						result.type = operand.type;
						if (expression.text == "+"
						    || (expression.text == "-" && operand.interval.known
						        && operand.interval.upper == 0))
							result.interval = operand.interval;
					}
					break;
				}
			case Expr::Kind::Binary: result = CheckBinary(expression); break;
			case Expr::Kind::Conditional:
				{
					const Type     bool_type = Type::Bool();
					ExpressionInfo condition = CheckExpression(*expression.first, &bool_type);
					if (condition.type != Type::Bool() && !condition.type.IsError())
						AddError(expression.first->span, "conditional test must have type bool");
					ExpressionInfo then_value = CheckExpression(*expression.second, expected);
					ExpressionInfo else_value =
						CheckExpression(*expression.third, &then_value.type);
					if (then_value.type != else_value.type && !then_value.type.IsError()
					    && !else_value.type.IsError())
						AddError(
							expression.span,
							"conditional branches must have the same exact type"
						);
					result.type = then_value.type;
					break;
				}
			case Expr::Kind::Call: result = CheckCall(expression, expected); break;
			case Expr::Kind::Member: result = CheckMember(expression, expected); break;
			case Expr::Kind::Index:
				{
					if (expression.first && expression.first->kind == Expr::Kind::Member
					    && expression.first->text == "bits")
					{
						ExpressionInfo base = CheckExpression(*expression.first->first);
						if (!base.type.IsConcreteInteger() || !expression.second
						    || expression.second->kind != Expr::Kind::Range)
						{
							AddError(
								expression.span,
								"bit extraction requires `integer.bits[begin..end]`"
							);
							result.type = Type::Error();
							break;
						}
						ExpressionInfo range_begin = CheckExpression(*expression.second->first);
						ExpressionInfo range_end   = CheckExpression(*expression.second->second);
						if (!range_begin.interval.known || !range_end.interval.known
						    || range_begin.interval.lower >= range_end.interval.lower
						    || range_end.interval.lower > base.type.bit_width)
						{
							AddError(
								expression.second->span,
								"bit extraction bounds must be constant and within the source width"
							);
							result.type = Type::Error();
							break;
						}
						const std::uint32_t width = static_cast<std::uint32_t>(
							range_end.interval.lower - range_begin.interval.lower
						);
						result.type = Type::Integer(width, false, "u" + std::to_string(width));
						if (width <= 64)
							result.interval = Interval{true, 0, UnsignedMaximum(width)};
						break;
					}
					ExpressionInfo sequence = CheckExpression(*expression.first);
					ExpressionInfo index    = CheckExpression(*expression.second);
					if (!index.type.IsInteger()
					    || (index.type.IsConcreteInteger() && index.type.is_signed))
						AddError(expression.second->span, "index must be an unsigned integer");
					if ((sequence.type.kind != Type::Kind::Array
					     && sequence.type.kind != Type::Kind::DynamicArray
					     && sequence.type.kind != Type::Kind::Slice
					     && sequence.type.kind != Type::Kind::Pointer)
					    || !sequence.type.element)
					{
						AddError(
							expression.first->span,
							"subscript requires an array, slice, or pointer"
						);
						result.type = Type::Error();
					}
					else
					{
						result.type      = *sequence.type.element;
						result.is_lvalue = true;
						result.is_mutable =
							sequence.type.kind == Type::Kind::Pointer ? !sequence.type.is_const
							: sequence.type.kind == Type::Kind::Slice ? !sequence.type.is_const
																	  : sequence.is_mutable;
					}
					break;
				}
			case Expr::Kind::Range:
				if (expression.first)
					CheckExpression(*expression.first);
				if (expression.second)
					CheckExpression(*expression.second);
				result.type = Type::Error();
				break;
			case Expr::Kind::Lut: result = CheckLookupTable(expression, expected); break;
		}
		m_model.expressions[&expression] = result;
		return result;
	}

	std::optional<std::pair<std::uint64_t, std::uint64_t>> TypeChecker::CheckConstantPattern(
		const Expr&        expression,
		const Type*        expected,
		const std::string& context
	)
	{
		auto endpoint = [&](const Expr& value) -> std::optional<std::uint64_t>
		{
			ExpressionInfo info = CheckExpression(value, expected);
			if (expected)
				MakeAssignable(value, info, *expected, context);
			else if ((!info.type.IsInteger()
			          || (info.type.IsConcreteInteger() && info.type.is_signed))
			         && !info.type.IsError())
				AddError(value.span, context + " must use an unsigned constant");
			if (!info.interval.known || info.interval.lower != info.interval.upper)
			{
				AddError(value.span, context + " must be a compile-time constant");
				return std::nullopt;
			}
			return info.interval.lower;
		};

		if (expression.kind != Expr::Kind::Range)
		{
			const auto value = endpoint(expression);
			return value ? std::optional(std::pair{*value, *value}) : std::nullopt;
		}
		if (!expression.first || !expression.second)
			return std::nullopt;
		const auto first = endpoint(*expression.first);
		const auto last  = endpoint(*expression.second);
		if (!first || !last)
			return std::nullopt;
		if (*first > *last || (expression.text == ".." && *first == *last))
		{
			AddError(expression.span, context + " has an empty or reversed range");
			return std::nullopt;
		}
		return std::pair{*first, expression.text == ".." ? *last - 1 : *last};
	}

	ExpressionInfo TypeChecker::CheckLookupTable(const Expr& expression, const Type* expected)
	{
		ExpressionInfo result;
		if (!expected || expected->kind != Type::Kind::Array || !expected->element)
		{
			AddError(
				expression.span,
				"lookup-table literal requires an expected array type",
				"declare it as `const T[N] name = lut(...) { ... };`"
			);
			result.type = Type::Error();
			return result;
		}
		result.type = *expected;
		if (expression.first)
		{
			ExpressionInfo default_value =
				CheckExpression(*expression.first, expected->element.get());
			MakeAssignable(
				*expression.first,
				default_value,
				*expected->element,
				"lookup-table default"
			);
		}

		std::vector<std::pair<std::uint64_t, std::uint64_t>> keys;
		for (std::size_t index = 0; index + 1 < expression.arguments.size(); index += 2)
		{
			const Expr& key        = *expression.arguments[index];
			const Expr& value      = *expression.arguments[index + 1];
			auto        key_bounds = CheckConstantPattern(key, nullptr, "lookup-table key");
			auto        value_bounds =
				CheckConstantPattern(value, expected->element.get(), "lookup-table value");
			if (!key_bounds || !value_bounds)
				continue;
			if (key_bounds->second >= expected->array_length)
				AddError(key.span, "lookup-table key is outside the destination array");
			if (value.kind == Expr::Kind::Range
			    && key_bounds->second - key_bounds->first
			           != value_bounds->second - value_bounds->first)
				AddError(
					value.span,
					"lookup-table key and value ranges have different cardinalities"
				);
			for (const auto& previous: keys)
				if (key_bounds->first <= previous.second && previous.first <= key_bounds->second)
					AddError(key.span, "duplicate or overlapping lookup-table key");
			keys.push_back(*key_bounds);
		}
		return result;
	}

	ExpressionInfo TypeChecker::CheckCall(const Expr& expression, const Type*)
	{
		ExpressionInfo result;
		if (!expression.first || expression.first->kind != Expr::Kind::Name)
		{
			AddError(
				expression.span,
				"call target must be a function or an explicit type conversion"
			);
			result.type = Type::Error();
			return result;
		}
		const std::string& name = expression.first->text;
		if (IsIntegerTypeName(name) || name == "bool" || m_model.enums.count(name) != 0)
		{
			TypeSyntax syntax = TypeSyntax::Named(name, expression.first->span);
			Type       target = ResolveType(syntax);
			if (expression.arguments.size() != 1)
			{
				AddError(expression.span, "explicit conversion requires exactly one argument");
				result.type = Type::Error();
				return result;
			}
			ExpressionInfo source = CheckExpression(*expression.arguments[0]);
			if ((!source.type.IsInteger() && source.type.kind != Type::Kind::Enum
			     && source.type != Type::Bool())
			    || (!target.IsConcreteInteger() && target.kind != Type::Kind::Enum
			        && target != Type::Bool()))
			{
				AddError(
					expression.span,
					"explicit conversion is only defined between integers, bool, and enums"
				);
			}
			result.type = target;
			if (target == Type::Bool() && source.interval.known)
			{
				if (source.interval.upper == 0)
					result.interval = Interval::Exact(0);
				else if (source.interval.lower > 0)
					result.interval = Interval::Exact(1);
				else
					result.interval = Interval{true, 0, 1};
			}
			else
				result.interval = source.interval;
			return result;
		}
		if (m_wrapping_depth != 0)
			AddError(
				expression.span,
				"function calls are not allowed inside a `wrapping` block",
				"evaluate the call before entering `wrapping`; explicit type conversions remain "
				"available inside the block"
			);
		if (IsHostedIOFunction(name))
		{
			const HostedIOFunction hosted_function = ClassifyHostedIOFunction(name);
			if (expression.arguments.size() != 1)
			{
				AddError(
					expression.span,
					"wrong number of arguments in call to `" + name + "`",
					"expected 1, got " + std::to_string(expression.arguments.size())
				);
				for (const auto& argument: expression.arguments)
					CheckExpression(*argument);
				result.type = Type::Error();
				return result;
			}
			const Type     byte_type  = Type::Integer(8, false, "u8");
			const Type     slice_type = Type::Slice(byte_type, true);
			ExpressionInfo argument   = CheckExpression(*expression.arguments.front(), &slice_type);
			const bool     compatible_sequence = (argument.type.kind == Type::Kind::Array
                                              || argument.type.kind == Type::Kind::DynamicArray
                                              || argument.type.kind == Type::Kind::Slice)
			                              && argument.type.element
			                              && *argument.type.element == byte_type;
			if (!compatible_sequence)
				MakeAssignable(
					*expression.arguments.front(),
					argument,
					slice_type,
					"hosted I/O argument"
				);
			result.type = HostedIOAppendsNewline(hosted_function)
			                ? Type::Void()
			                : Type::Integer(64, true, "isize");
			return result;
		}

		const auto function = m_model.functions.find(name);
		if (function == m_model.functions.end())
		{
			AddError(expression.first->span, "unknown function `" + name + "`");
			result.type = Type::Error();
			for (const auto& argument: expression.arguments)
				CheckExpression(*argument);
			return result;
		}
		const FunctionSymbol& symbol = function->second;
		if (expression.arguments.size() != symbol.parameters.size())
		{
			AddError(
				expression.span,
				"wrong number of arguments in call to `" + name + "`",
				"expected " + std::to_string(symbol.parameters.size()) + ", got "
					+ std::to_string(expression.arguments.size())
			);
		}
		const std::size_t count = std::min(expression.arguments.size(), symbol.parameters.size());
		for (std::size_t index = 0; index < expression.arguments.size(); ++index)
		{
			const Type*    expected = index < count ? &symbol.parameters[index].type : nullptr;
			ExpressionInfo argument = CheckExpression(*expression.arguments[index], expected);
			if (index >= count)
				continue;
			const ParameterSymbol& parameter      = symbol.parameters[index];
			const bool             array_to_slice = parameter.type.kind == Type::Kind::Slice
			                         && (argument.type.kind == Type::Kind::Array
			                             || argument.type.kind == Type::Kind::DynamicArray)
			                         && parameter.type.element && argument.type.element
			                         && *parameter.type.element == *argument.type.element
			                         && (parameter.type.is_const || !argument.type.is_const);
			if (!array_to_slice)
			{
				MakeAssignable(
					*expression.arguments[index],
					argument,
					parameter.type,
					"function argument"
				);
			}
			if (parameter.out && (!argument.is_lvalue || !argument.is_mutable))
			{
				AddError(
					expression.arguments[index]->span,
					"`out` argument must be a mutable lvalue"
				);
			}
		}
		result.type = symbol.return_type;
		return result;
	}

	ExpressionInfo TypeChecker::CheckBinary(const Expr& expression)
	{
		ExpressionInfo result;
		ExpressionInfo left           = CheckExpression(*expression.first);
		ExpressionInfo right          = CheckExpression(*expression.second);
		bool           operands_valid = true;
		if (left.type.kind == Type::Kind::UntypedInteger && right.type.IsConcreteInteger())
			operands_valid = MakeAssignable(*expression.first, left, right.type, "binary operand")
			              && operands_valid;
		if (right.type.kind == Type::Kind::UntypedInteger && left.type.IsConcreteInteger())
			operands_valid = MakeAssignable(*expression.second, right, left.type, "binary operand")
			              && operands_valid;
		if (!operands_valid || left.type.IsError() || right.type.IsError())
		{
			result.type = Type::Error();
			return result;
		}

		if (expression.text == "&&" || expression.text == "||")
		{
			if (left.type != Type::Bool() || right.type != Type::Bool())
			{
				AddError(expression.span, "logical operators require two bool operands");
				result.type = Type::Error();
				return result;
			}
			result.type = Type::Bool();
			return result;
		}
		if (IsComparison(expression.text))
		{
			if (left.type != right.type && !left.type.IsError() && !right.type.IsError())
			{
				AddError(
					expression.span,
					"comparison operands must have the same exact type",
					"left is " + left.type.ToString() + ", right is " + right.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			result.type = Type::Bool();
			return result;
		}
		if (IsShift(expression.text))
		{
			bool valid = true;
			if (!left.type.IsConcreteInteger())
			{
				AddError(
					expression.first->span,
					"shift left operand must have a concrete integer type"
				);
				valid = false;
			}
			if (!right.type.IsInteger() || (right.type.IsConcreteInteger() && right.type.is_signed))
			{
				AddError(expression.second->span, "shift count must be an unsigned integer");
				valid = false;
			}
			result.type = valid ? left.type : Type::Error();
			return result;
		}
		if (IsArithmetic(expression.text))
		{
			if (!left.type.IsConcreteInteger() || left.type != right.type)
			{
				AddError(
					expression.span,
					"integer operator requires operands of the same exact type",
					"left is " + left.type.ToString() + ", right is " + right.type.ToString()
				);
				result.type = Type::Error();
				return result;
			}
			result.type = left.type;
			return result;
		}
		AddError(expression.span, "unsupported binary operator `" + expression.text + "`");
		result.type = Type::Error();
		return result;
	}

	ExpressionInfo TypeChecker::CheckMember(const Expr& expression, const Type*)
	{
		ExpressionInfo result;
		if (expression.first && expression.first->kind == Expr::Kind::Name)
		{
			const std::string& owner       = expression.first->text;
			const auto         enumeration = m_model.enums.find(owner);
			if (enumeration != m_model.enums.end())
			{
				const auto item = enumeration->second.cases.find(expression.text);
				if (item == enumeration->second.cases.end())
				{
					AddError(
						expression.span,
						"enum `" + owner + "` has no case `" + expression.text + "`"
					);
					result.type = Type::Error();
				}
				else
				{
					result.type     = enumeration->second.type;
					result.interval = Interval::Exact(item->second);
				}
				return result;
			}
			if (expression.text == "max" && IsIntegerTypeName(owner))
			{
				TypeSyntax syntax = TypeSyntax::Named(owner, expression.first->span);
				result.type       = ResolveType(syntax);
				if (PositiveValueBits(result.type) > 64)
				{
					AddError(
						expression.span,
						"`" + owner + ".max` exceeds the current 64-bit constant domain"
					);
					result.type = Type::Error();
				}
				else
					result.interval = Interval::Exact(IntegerMaximum(result.type));
				return result;
			}
		}
		ExpressionInfo base = CheckExpression(*expression.first);
		if (expression.text == "len" && base.type.IsSequence())
		{
			result.type = Type::Integer(64, false, "usize");
			if (base.type.kind == Type::Kind::Array)
				result.interval = Interval::Exact(base.type.array_length);
			return result;
		}
		if (expression.text == "bits" && base.type.IsConcreteInteger())
		{
			// `bits` is a compile-time projection consumed by the following index.
			result.type = base.type;
			return result;
		}
		AddError(
			expression.span,
			"type `" + base.type.ToString() + "` has no member `" + expression.text + "`"
		);
		result.type = Type::Error();
		return result;
	}

	bool TypeChecker::MakeAssignable(
		const Expr&        expression,
		ExpressionInfo&    value,
		const Type&        target,
		const std::string& context
	)
	{
		if (value.type == target || value.type.IsError() || target.IsError())
		{
			return true;
		}
		if (value.type.kind == Type::Kind::UntypedInteger
		    && (target.IsConcreteInteger() || target.kind == Type::Kind::Enum))
		{
			if (value.interval.known
			    && !FitsPositiveBits(value.interval.upper, PositiveValueBits(target)))
			{
				AddError(expression.span, "integer literal does not fit " + target.ToString());
				return false;
			}
			value.type                       = target;
			m_model.expressions[&expression] = value;
			return true;
		}
		if (expression.kind == Expr::Kind::EnumShorthand && target.kind == Type::Kind::Enum)
		{
			const auto enumeration = m_model.enums.find(target.name);
			if (enumeration != m_model.enums.end())
			{
				const auto item = enumeration->second.cases.find(expression.text);
				if (item != enumeration->second.cases.end())
				{
					value.type                       = target;
					value.interval                   = Interval::Exact(item->second);
					m_model.expressions[&expression] = value;
					return true;
				}
			}
		}
		AddError(
			expression.span,
			context + " has incompatible type",
			"expected " + target.ToString() + ", got " + value.type.ToString()
				+ "; Rhenium does not perform integer promotions or implicit width conversions"
		);
		return false;
	}

	void TypeChecker::AddError(
		const SourceSpan&  span,
		const std::string& message,
		const std::string& detail
	)
	{
		m_model.diagnostics.push_back(
			Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::TypeChecker,
				span,
				message,
				detail,
			}
		);
	}

	const TypeChecker::Variable* TypeChecker::LookupVariable(const std::string& name) const
	{
		for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
		{
			const auto found = scope->find(name);
			if (found != scope->end())
				return &found->second;
		}
		return nullptr;
	}

	void TypeChecker::PushScope() { m_scopes.emplace_back(); }

	void TypeChecker::PopScope()
	{
		if (!m_scopes.empty())
			m_scopes.pop_back();
	}

	void Prover::Prove(const Module& module, SemanticModel& model)
	{
		m_model            = &model;
		m_unresolved_count = 0;
		m_wrapping_depth   = 0;
		m_loop_invariants.clear();
		for (const auto& declaration: module.declarations)
		{
			if (declaration->kind == Decl::Kind::Global && declaration->global
			    && declaration->global->value)
			{
				Facts facts;
				ProveExpression(*declaration->global->value, facts);
				const Interval value = Evaluate(*declaration->global->value, facts);
				if (value.known && value.lower == value.upper)
					if (ExpressionInfo* info = model.Get(declaration->global->value.get()))
						info->interval = value;
			}
			else if (declaration->kind == Decl::Kind::Function && declaration->function
			         && !declaration->function->is_extern)
				ProveFunction(*declaration->function);
		}
		model.proof_checked = true;
		model.proof_complete =
			model.type_checked && m_unresolved_count == 0 && !HasErrors(model.diagnostics);
	}

	void Prover::ProveFunction(const FunctionDecl& function)
	{
		m_wrapping_depth = 0;
		m_loop_invariants.clear();
		Facts      facts;
		const auto symbol = m_model->functions.find(function.name);
		if (symbol != m_model->functions.end())
		{
			for (const ParameterSymbol& parameter: symbol->second.parameters)
			{
				if (parameter.type.IsUnsignedInteger() && parameter.type.bit_width <= 64)
					facts.intervals[parameter.name] =
						Interval{true, 0, IntegerMaximum(parameter.type)};
				if (parameter.type.kind == Type::Kind::Slice)
					facts.length_intervals[parameter.name] =
						Interval{true, 0, std::numeric_limits<std::uint64_t>::max()};
				if (parameter.type.kind == Type::Kind::Array)
					facts.length_intervals[parameter.name] =
						Interval::Exact(parameter.type.array_length);
			}
		}
		for (const auto& contract: function.contracts)
		{
			// A precondition emits no runtime evaluation in the callee. Its own
			// operations must nevertheless be proved defined before it is assumed.
			DiagnoseImpossibleConditionTerms(*contract, facts);
			ProveExpression(*contract, facts);
			RefineTrue(*contract, facts);
		}
		m_targeted_labels.clear();
		CollectGotoTargets(function.body.get(), m_targeted_labels);
		m_jump_facts = facts;
		if (symbol != m_model->functions.end())
		{
			std::vector<std::string_view> written_names;
			CollectAssignedNames(function.body.get(), written_names, *m_model);
			std::vector<std::string_view> writable_parameters;
			for (const ParameterSymbol& parameter: symbol->second.parameters)
				if (parameter.out
				    || std::find(written_names.begin(), written_names.end(), parameter.name)
				           != written_names.end())
					writable_parameters.push_back(parameter.name);
			ForgetAssigned(m_jump_facts, writable_parameters.data(), writable_parameters.size());
		}
		if (function.body)
			ProveStatement(*function.body, facts);
		m_wrapping_depth = 0;
		m_loop_invariants.clear();
	}

	void Prover::ProveStatement(const Stmt& statement, Facts& facts)
	{
		switch (statement.kind)
		{
			case Stmt::Kind::Block:
				{
					bool reachable = true;
					for (const auto& child: statement.statements)
					{
						if (!reachable)
						{
							if (child->kind != Stmt::Kind::Label
							    || std::find(
									   m_targeted_labels.begin(),
									   m_targeted_labels.end(),
									   child->name
								   ) == m_targeted_labels.end())
								continue;
							reachable = true;
						}
						ProveStatement(*child, facts);
						if (Terminates(child.get()))
							reachable = false;
					}
					break;
				}
			case Stmt::Kind::Variable:
				if (statement.array_extent)
				{
					ProveExpression(*statement.array_extent, facts);
					const Interval extent = Evaluate(*statement.array_extent, facts);
					facts.length_intervals[statement.name] = extent;
					const std::string extent_path = ExpressionPath(*statement.array_extent);
					if (!extent_path.empty() && facts.intervals.count(extent_path) != 0)
						facts.length_sources[statement.name] = extent_path;
					if (statement.array_extent->kind == Expr::Kind::Binary
					    && statement.array_extent->text == "+" && statement.array_extent->first
					    && statement.array_extent->second)
					{
						const std::string base  = ExpressionPath(*statement.array_extent->first);
						const Interval addition = Evaluate(*statement.array_extent->second, facts);
						if (!base.empty() && addition.known && addition.lower > 0)
							facts.less_than_length[base] = statement.name;
					}
					const auto type = m_model->statement_types.find(&statement);
					const auto element_size =
						type != m_model->statement_types.end() && type->second.element
							? AutomaticElementSizeUpperBound(*type->second.element)
							: std::nullopt;
					if (!extent.known || !element_size
					    || (*element_size != 0
					        && extent.upper
					               > std::numeric_limits<std::uint64_t>::max() / *element_size))
						Obligation(
							statement.array_extent->span,
							"cannot establish that runtime array allocation size fits usize",
							"bound the extent so extent * element storage size is at most "
							"usize.max"
						);
				}
				if (statement.expression)
				{
					ProveExpression(*statement.expression, facts);
					const Interval value            = Evaluate(*statement.expression, facts);
					facts.intervals[statement.name] = value;
					if (value.known && value.lower > 0)
						facts.nonzero.push_back(statement.name);
					const Expr* relation_source = statement.expression.get();
					if (relation_source->kind == Expr::Kind::Call
					    && relation_source->arguments.size() == 1
					    && ProvesConversionPreservesValue(*relation_source, facts))
						relation_source = relation_source->arguments.front().get();
					const std::string source_path = ExpressionPath(*relation_source);
					const auto        relation    = facts.less_than_length.find(source_path);
					if (relation != facts.less_than_length.end())
						facts.less_than_length[statement.name] = relation->second;
					if (!source_path.empty())
					{
						facts.less_equal.emplace_back(statement.name, source_path);
						facts.less_equal.emplace_back(source_path, statement.name);
					}
				}
				else
					facts.intervals.erase(statement.name);
				break;
			case Stmt::Kind::Expression:
				if (statement.expression)
					ProveExpression(*statement.expression, facts);
				break;
			case Stmt::Kind::Assignment:
				if (statement.condition)
					ProveExpression(*statement.condition, facts);
				if (statement.expression)
					ProveExpression(*statement.expression, facts);
				if (statement.expression
				    && (statement.operation == "/=" || statement.operation == "%="))
				{
					if (!IsKnownNonzero(*statement.expression, facts))
						Obligation(
							statement.expression->span,
							"cannot establish that augmented-assignment divisor is nonzero"
						);
				}
				if (statement.condition && statement.expression
				    && (statement.operation == "<<=" || statement.operation == ">>="))
				{
					const Interval        amount = Evaluate(*statement.expression, facts);
					const ExpressionInfo* target = m_model->Get(statement.condition.get());
					if (!target || !target->type.IsConcreteInteger() || !amount.known
					    || amount.upper >= target->type.bit_width)
						Obligation(
							statement.expression->span,
							"cannot establish that augmented-assignment shift count is below the "
							"target width"
						);
				}
				if (m_wrapping_depth == 0 && statement.condition && statement.expression
				    && (statement.operation == "+=" || statement.operation == "-="
				        || statement.operation == "*=" || statement.operation == "<<="))
				{
					const ExpressionInfo* target = m_model->Get(statement.condition.get());
					const std::string     operation =
						statement.operation.substr(0, statement.operation.size() - 1);
					const Interval amount = Evaluate(*statement.expression, facts);
					const bool     shift_count_valid =
						operation != "<<"
						|| (target && amount.known && amount.upper < target->type.bit_width);
					const bool relation_proves_subtraction =
						operation == "-" && target && target->type.IsUnsignedInteger()
						&& ProvesLessEqual(*statement.expression, *statement.condition, facts);
					if (shift_count_valid
					    && (!target || !target->type.IsConcreteInteger()
					        || (!relation_proves_subtraction
					            && !NonnegativeBinaryResultFits(
									operation,
									target->type,
									Evaluate(*statement.condition, facts),
									Evaluate(*statement.expression, facts)
								))))
						Obligation(
							statement.span,
							"cannot establish that `" + statement.operation + "` does not overflow",
							"ordinary augmented arithmetic must fit its declared type; establish a "
							"bound or use `wrapping { ... }`"
						);
				}
				if (m_wrapping_depth == 0 && statement.condition && statement.expression
				    && statement.operation == "/=")
				{
					const ExpressionInfo* target = m_model->Get(statement.condition.get());
					if (target && target->type.IsConcreteInteger() && target->type.is_signed)
					{
						const Interval dividend = Evaluate(*statement.condition, facts);
						const Interval divisor  = Evaluate(*statement.expression, facts);
						if (!dividend.known && !divisor.known)
							Obligation(
								statement.span,
								"cannot establish that `/=` does not overflow",
								"exclude the minimum-value divided by -1 case, or use `wrapping { "
								"... }`"
							);
					}
				}
				if (statement.condition && statement.condition->kind == Expr::Kind::Name
				    && statement.expression)
				{
					const std::string& name          = statement.condition->text;
					const Interval     right         = Evaluate(*statement.expression, facts);
					const bool         right_nonzero = IsKnownNonzero(*statement.expression, facts);
					const auto         old           = facts.intervals.find(name);
					Interval           next          = Interval::Unknown();
					if (statement.operation != "=" && old != facts.intervals.end()
					    && old->second.known && right.known)
					{
						if (statement.operation == "+="
						    && std::numeric_limits<std::uint64_t>::max() - old->second.upper
						           >= right.upper)
							next = Interval{
								true,
								old->second.lower + right.lower,
								old->second.upper + right.upper
							};
						else if (statement.operation == "-=" && old->second.lower >= right.upper)
							next = Interval{
								true,
								old->second.lower - right.upper,
								old->second.upper - right.lower
							};
						else if (statement.operation == "*="
						         && (right.upper == 0
						             || old->second.upper
						                    <= std::numeric_limits<std::uint64_t>::max()
						                           / right.upper))
							next = Interval{
								true,
								old->second.lower * right.lower,
								old->second.upper * right.upper
							};
					}
					const ExpressionInfo* target = m_model->Get(statement.condition.get());
					if (next.known && target
					    && (target->type.IsConcreteInteger()
					        || target->type.kind == Type::Kind::Enum)
					    && !FitsPositiveBits(next.upper, PositiveValueBits(target->type)))
						next = Interval::Unknown();
					std::string                                      preserved_length_bound;
					std::vector<std::pair<std::string, std::string>> preserved_relations;
					if (statement.operation == "-=" && target && target->type.IsUnsignedInteger())
					{
						if (const auto relation = facts.less_than_length.find(name);
						    relation != facts.less_than_length.end())
							preserved_length_bound = relation->second;
						for (const auto& relation: facts.less_equal)
							if (relation.first == name)
								preserved_relations.push_back(relation);
					}

					const std::string_view assigned[]{name};
					ForgetAssigned(facts, assigned, 1);
					if (statement.operation == "=")
					{
						facts.intervals[name] = right;
						if (right_nonzero)
							facts.nonzero.push_back(name);
						const std::string source_path = ExpressionPath(*statement.expression);
						const bool source_uses_assigned_name = PathDependsOn(source_path, name);
						if (!source_path.empty() && !source_uses_assigned_name)
						{
							facts.less_equal.emplace_back(name, source_path);
							facts.less_equal.emplace_back(source_path, name);
						}
					}
					else if (next.known)
						facts.intervals[name] = next;
					if (!preserved_length_bound.empty())
						facts.less_than_length[name] = std::move(preserved_length_bound);
					facts.less_equal.insert(
						facts.less_equal.end(),
						preserved_relations.begin(),
						preserved_relations.end()
					);
				}
				break;
			case Stmt::Kind::Return:
				if (statement.expression)
					ProveExpression(*statement.expression, facts);
				break;
			case Stmt::Kind::If:
				{
					DiagnoseImpossibleConditionTerms(*statement.condition, facts);
					ProveExpression(*statement.condition, facts);
					Facts then_facts = facts;
					RefineTrue(*statement.condition, then_facts);
					if (statement.then_branch)
						ProveStatement(*statement.then_branch, then_facts);
					Facts else_facts = facts;
					RefineFalse(*statement.condition, else_facts);
					if (statement.else_branch)
						ProveStatement(*statement.else_branch, else_facts);

					const bool then_terminates = Terminates(statement.then_branch.get());
					const bool else_terminates =
						statement.else_branch && Terminates(statement.else_branch.get());
					if (then_terminates && !else_terminates)
					{
						facts = std::move(else_facts);
						break;
					}
					if (else_terminates && !then_terminates)
					{
						facts = std::move(then_facts);
						break;
					}

					facts = then_facts;
					for (auto iterator = facts.intervals.begin();
					     iterator != facts.intervals.end();)
					{
						const auto right = else_facts.intervals.find(iterator->first);
						if (!iterator->second.known || right == else_facts.intervals.end()
						    || !right->second.known)
							iterator = facts.intervals.erase(iterator);
						else
						{
							iterator->second.lower =
								std::min(iterator->second.lower, right->second.lower);
							iterator->second.upper =
								std::max(iterator->second.upper, right->second.upper);
							++iterator;
						}
					}
					for (auto iterator = facts.less_than_length.begin();
					     iterator != facts.less_than_length.end();)
					{
						const auto right = else_facts.less_than_length.find(iterator->first);
						if (right == else_facts.less_than_length.end()
						    || right->second != iterator->second)
							iterator = facts.less_than_length.erase(iterator);
						else
							++iterator;
					}
					for (auto relation = facts.less_equal.begin();
					     relation != facts.less_equal.end();)
					{
						if (std::find(
								else_facts.less_equal.begin(),
								else_facts.less_equal.end(),
								*relation
							)
						    == else_facts.less_equal.end())
							relation = facts.less_equal.erase(relation);
						else
							++relation;
					}
					for (auto& [path, minimum]: facts.minimum_lengths)
					{
						const auto right = else_facts.minimum_lengths.find(path);
						minimum          = right == else_facts.minimum_lengths.end()
						                     ? 0
						                     : std::min(minimum, right->second);
					}
					for (auto iterator = facts.length_intervals.begin();
					     iterator != facts.length_intervals.end();)
					{
						const auto right = else_facts.length_intervals.find(iterator->first);
						if (!iterator->second.known || right == else_facts.length_intervals.end()
						    || !right->second.known)
							iterator = facts.length_intervals.erase(iterator);
						else
						{
							iterator->second.lower =
								std::min(iterator->second.lower, right->second.lower);
							iterator->second.upper =
								std::max(iterator->second.upper, right->second.upper);
							++iterator;
						}
					}
					for (auto iterator = facts.length_sources.begin();
					     iterator != facts.length_sources.end();)
					{
						const auto right = else_facts.length_sources.find(iterator->first);
						if (right == else_facts.length_sources.end()
						    || right->second != iterator->second)
							iterator = facts.length_sources.erase(iterator);
						else
							++iterator;
					}
					for (auto nonzero = facts.nonzero.begin(); nonzero != facts.nonzero.end();)
					{
						if (std::find(
								else_facts.nonzero.begin(),
								else_facts.nonzero.end(),
								*nonzero
							)
						    == else_facts.nonzero.end())
							nonzero = facts.nonzero.erase(nonzero);
						else
							++nonzero;
					}
					break;
				}
			case Stmt::Kind::While:
				{
					DiagnoseImpossibleConditionTerms(*statement.condition, facts);
					if (statement.invariant && !ProveCondition(*statement.invariant, facts))
						Obligation(
							statement.invariant->span,
							"cannot establish loop invariant before the first iteration"
						);
					std::vector<std::string_view> assigned;
					CollectAssignedNames(statement.then_branch.get(), assigned, *m_model);
					CollectWrittenNames(statement.condition.get(), *m_model, assigned);
					const bool has_break = ContainsBreakForCurrentLoop(statement.then_branch.get());
					Facts      body_facts = facts;
					ForgetAssigned(body_facts, assigned.data(), assigned.size());
					if (statement.invariant)
						RefineTrue(*statement.invariant, body_facts);
					// The condition is evaluated at every loop header, not only with
					// first-iteration facts. Check it after loop-assigned values have
					// been forgotten and the invariant has been assumed.
					ProveExpression(*statement.condition, body_facts);
					RefineTrue(*statement.condition, body_facts);
					m_loop_invariants.push_back(statement.invariant.get());
					if (statement.then_branch)
						ProveStatement(*statement.then_branch, body_facts);
					m_loop_invariants.pop_back();
					if (statement.invariant && !Terminates(statement.then_branch.get())
					    && !ProveCondition(*statement.invariant, body_facts))
						Obligation(
							statement.invariant->span,
							"cannot establish loop invariant on the back edge"
						);
					ForgetAssigned(facts, assigned.data(), assigned.size());
					if (statement.invariant)
						RefineTrue(*statement.invariant, facts);
					if (!has_break)
						RefineFalse(*statement.condition, facts);
					break;
				}
			case Stmt::Kind::For:
				{
					ProveExpression(*statement.expression, facts);
					std::vector<std::string_view> assigned;
					CollectAssignedNames(statement.then_branch.get(), assigned, *m_model);
					Facts body_facts = facts;
					ForgetAssigned(body_facts, assigned.data(), assigned.size());
					const auto info = m_model->Get(statement.expression.get());
					if (info && info->type.element && info->type.element->IsUnsignedInteger()
					    && info->type.element->bit_width <= 64)
						body_facts.intervals[statement.name] =
							Interval{true, 0, IntegerMaximum(*info->type.element)};
					m_loop_invariants.push_back(nullptr);
					if (statement.then_branch)
						ProveStatement(*statement.then_branch, body_facts);
					m_loop_invariants.pop_back();
					ForgetAssigned(facts, assigned.data(), assigned.size());
					break;
				}
			case Stmt::Kind::Match:
				{
					ProveExpression(*statement.expression, facts);
					std::vector<Facts> live_arms;
					for (std::size_t index = 0; index < statement.arms.size(); ++index)
					{
						Facts arm_facts = facts;
						if (index < statement.patterns.size() && statement.patterns[index])
						{
							const Expr& pattern = *statement.patterns[index];
							ProveExpression(pattern, arm_facts);
							const std::string path = ExpressionPath(*statement.expression);
							if (!path.empty())
							{
								if (pattern.kind == Expr::Kind::Range && pattern.first
								    && pattern.second)
								{
									Interval first = Evaluate(*pattern.first, arm_facts);
									Interval last  = Evaluate(*pattern.second, arm_facts);
									if (first.known && last.known && first.lower == first.upper
									    && last.lower == last.upper)
										arm_facts.intervals[path] = Interval{
											true,
											first.lower,
											pattern.text == ".." ? last.lower - 1 : last.lower
										};
								}
								else
								{
									Interval exact = Evaluate(pattern, arm_facts);
									if (exact.known && exact.lower == exact.upper)
										arm_facts.intervals[path] = exact;
								}
							}
						}
						ProveStatement(*statement.arms[index], arm_facts);
						if (!Terminates(statement.arms[index].get()))
							live_arms.push_back(std::move(arm_facts));
					}
					if (live_arms.size() == 1)
						facts = std::move(live_arms.front());
					else if (live_arms.size() > 1)
						facts = {};
					break;
				}
			case Stmt::Kind::Break: break;
			case Stmt::Kind::Continue:
				if (!m_loop_invariants.empty() && m_loop_invariants.back()
				    && !ProveCondition(*m_loop_invariants.back(), facts))
					Obligation(
						statement.span,
						"cannot establish loop invariant on `continue` edge"
					);
				break;
			case Stmt::Kind::Goto: break;
			case Stmt::Kind::Label:
				if (std::find(m_targeted_labels.begin(), m_targeted_labels.end(), statement.name)
				    != m_targeted_labels.end())
					facts = m_jump_facts;
				break;
			case Stmt::Kind::Wrapping:
				++m_wrapping_depth;
				if (statement.then_branch)
					ProveStatement(*statement.then_branch, facts);
				--m_wrapping_depth;
				break;
		}
	}

	void Prover::DiagnoseImpossibleConditionTerms(const Expr& condition, const Facts& facts)
	{
		if (condition.kind == Expr::Kind::Binary && condition.first && condition.second
		    && (condition.text == "&&" || condition.text == "||"))
		{
			DiagnoseImpossibleConditionTerms(*condition.first, facts);
			const Interval left = Evaluate(*condition.first, facts);
			if (left.known && left.lower == left.upper)
			{
				const bool left_is_true = left.lower != 0;
				if ((condition.text == "&&" && !left_is_true)
				    || (condition.text == "||" && left_is_true))
					return;
			}

			Facts right_facts = facts;
			if (condition.text == "&&")
				RefineTrue(*condition.first, right_facts);
			else
				RefineFalse(*condition.first, right_facts);
			DiagnoseImpossibleConditionTerms(*condition.second, right_facts);
			return;
		}

		if (condition.kind == Expr::Kind::Unary && condition.text == "!" && condition.first)
			DiagnoseImpossibleConditionTerms(*condition.first, facts);

		const Interval value = Evaluate(condition, facts);
		if (!value.known || value.lower != 0 || value.upper != 0)
			return;

		std::string detail =
			"this term cannot be true for any value allowed by the types and reaching "
			"control-flow facts";
		if (condition.kind == Expr::Kind::Binary && condition.first && condition.second
		    && IsComparison(condition.text))
		{
			const Interval left     = Evaluate(*condition.first, facts);
			const Interval right    = Evaluate(*condition.second, facts);
			auto           describe = [](const Interval& interval)
			{
				if (!interval.known)
					return std::string("unknown");
				if (interval.lower == interval.upper)
					return std::string("exactly ") + std::to_string(interval.lower);
				return std::to_string(interval.lower) + ".." + std::to_string(interval.upper);
			};
			if (left.known && right.known)
				detail = "left operand range is " + describe(left) + "; right operand range is "
				       + describe(right) + "; therefore the comparison cannot be true";
		}
		Obligation(condition.span, "condition term is provably always false", detail);
	}

	void Prover::ProveExpression(const Expr& expression, Facts& facts)
	{
		if (expression.kind == Expr::Kind::Binary && expression.first && expression.second
		    && (expression.text == "&&" || expression.text == "||"))
		{
			ProveExpression(*expression.first, facts);
			Facts right_facts = facts;
			if (expression.text == "&&")
				RefineTrue(*expression.first, right_facts);
			else
				RefineFalse(*expression.first, right_facts);
			ProveExpression(*expression.second, right_facts);
			std::vector<std::string_view> written;
			CollectWrittenNames(expression.second.get(), *m_model, written);
			ForgetAssigned(facts, written.data(), written.size());
			return;
		}
		if (expression.kind == Expr::Kind::Conditional && expression.first && expression.second
		    && expression.third)
		{
			DiagnoseImpossibleConditionTerms(*expression.first, facts);
			ProveExpression(*expression.first, facts);
			Facts then_facts = facts;
			RefineTrue(*expression.first, then_facts);
			ProveExpression(*expression.second, then_facts);
			Facts else_facts = facts;
			RefineFalse(*expression.first, else_facts);
			ProveExpression(*expression.third, else_facts);
			std::vector<std::string_view> written;
			CollectWrittenNames(expression.second.get(), *m_model, written);
			CollectWrittenNames(expression.third.get(), *m_model, written);
			ForgetAssigned(facts, written.data(), written.size());
			return;
		}
		if (expression.first)
			ProveExpression(*expression.first, facts);
		if (expression.second)
			ProveExpression(*expression.second, facts);
		if (expression.third)
			ProveExpression(*expression.third, facts);
		for (const auto& argument: expression.arguments)
			ProveExpression(*argument, facts);

		if (m_wrapping_depth == 0 && expression.kind == Expr::Kind::Binary
		    && (expression.text == "+" || expression.text == "-" || expression.text == "*"
		        || expression.text == "<<")
		    && !ProvesBinaryResultFits(expression, facts))
			Obligation(
				expression.span,
				"cannot establish that `" + expression.text + "` does not overflow",
				"ordinary arithmetic must fit its declared type; establish a bound with `requires` "
				"or a terminating `if`, or use `wrapping { ... }` for intentional modulo arithmetic"
			);
		if (m_wrapping_depth == 0 && expression.kind == Expr::Kind::Unary && expression.text == "-"
		    && expression.first)
		{
			const ExpressionInfo* info    = m_model->Get(&expression);
			const Interval        operand = Evaluate(*expression.first, facts);
			const bool            safe    = info && info->type.IsConcreteInteger() && operand.known
			               && (info->type.is_signed || operand.upper == 0);
			if (!safe)
				Obligation(
					expression.span,
					"cannot establish that unary `-` does not overflow",
					"unsigned negation requires zero and signed negation must exclude the minimum "
					"value; "
					"use `wrapping { ... }` for intentional two's-complement negation"
				);
		}
		if (m_wrapping_depth == 0 && expression.kind == Expr::Kind::Binary && expression.text == "/"
		    && expression.first && expression.second)
		{
			const ExpressionInfo* info = m_model->Get(expression.first.get());
			if (info && info->type.IsConcreteInteger() && info->type.is_signed)
			{
				const Interval dividend = Evaluate(*expression.first, facts);
				const Interval divisor  = Evaluate(*expression.second, facts);
				if (!dividend.known && !divisor.known)
					Obligation(
						expression.span,
						"cannot establish that signed division does not overflow",
						"exclude the minimum-value divided by -1 case, or use `wrapping { ... }`"
					);
			}
		}
		if (m_wrapping_depth == 0 && expression.kind == Expr::Kind::Call && expression.first
		    && expression.first->kind == Expr::Kind::Name && expression.arguments.size() == 1
		    && (IsIntegerTypeName(expression.first->text)
		        || m_model->enums.count(expression.first->text) != 0)
		    && !ProvesConversionPreservesValue(expression, facts))
			Obligation(
				expression.span,
				"cannot establish that conversion to `" + expression.first->text
					+ "` preserves the value",
				"ordinary conversions may not truncate or change signedness outside `wrapping { "
				"... }`"
			);
		if (expression.kind == Expr::Kind::Call && expression.first
		    && expression.first->kind == Expr::Kind::Name && expression.arguments.size() == 1
		    && m_model->enums.count(expression.first->text) != 0
		    && !ProvesConversionProducesValidEnum(expression, facts))
			Obligation(
				expression.span,
				"cannot establish that conversion to enum `" + expression.first->text
					+ "` produces a declared case",
				"enum values are closed; prove one case value even inside `wrapping { ... }`"
			);

		if (expression.kind == Expr::Kind::Index && !ProveIndex(expression, facts))
		{
			Obligation(
				expression.span,
				"cannot establish that this index is in bounds",
				"add a `requires` clause, a terminating branch, or a loop invariant that proves "
				"the index is below `.len`"
			);
		}
		if (expression.kind == Expr::Kind::Unary
		    && (expression.text == "*" || expression.text == "&"))
		{
			Obligation(
				expression.span,
				"raw pointer operation is outside the proved safe subset",
				"raw pointer provenance and lifetime proofs are not implemented yet"
			);
		}
		if (expression.kind == Expr::Kind::Binary
		    && (expression.text == "/" || expression.text == "%"))
		{
			if (!IsKnownNonzero(*expression.second, facts))
				Obligation(expression.second->span, "cannot establish that divisor is nonzero");
		}
		if (expression.kind == Expr::Kind::Binary && IsShift(expression.text))
		{
			const Interval        amount = Evaluate(*expression.second, facts);
			const ExpressionInfo* left   = m_model->Get(expression.first.get());
			if (!left || !left->type.IsConcreteInteger() || !amount.known
			    || amount.upper >= left->type.bit_width)
				Obligation(
					expression.second->span,
					"cannot establish that shift count is below the left operand width"
				);
		}
		if (expression.kind == Expr::Kind::Call && expression.first
		    && expression.first->kind == Expr::Kind::Name)
		{
			const auto function = m_model->functions.find(expression.first->text);
			if (function != m_model->functions.end() && function->second.declaration)
			{
				for (const auto& contract: function->second.declaration->contracts)
				{
					if (!ProveCondition(
							*contract,
							facts,
							function->second.declaration,
							&expression
						))
						Obligation(
							expression.span,
							"cannot establish contract for call to `" + function->first + "`",
							"required expression begins at line "
								+ std::to_string(contract->span.begin.line)
						);
				}
				std::vector<std::string_view> written_arguments;
				for (std::size_t index = 0; index < function->second.parameters.size()
				                            && index < expression.arguments.size();
				     ++index)
				{
					if (function->second.parameters[index].out
					    && expression.arguments[index]->kind == Expr::Kind::Name)
						written_arguments.push_back(expression.arguments[index]->text);
				}
				ForgetAssigned(facts, written_arguments.data(), written_arguments.size());
			}
		}
	}

	bool Prover::ProvesBinaryResultFits(const Expr& expression, const Facts& facts) const
	{
		if (!expression.first || !expression.second)
			return false;
		const ExpressionInfo* info = m_model->Get(expression.first.get());
		if (!info || !info->type.IsConcreteInteger())
			return false;
		if (expression.text == "<<")
		{
			const Interval amount = Evaluate(*expression.second, facts);
			// Shift-count definedness has its own, more useful diagnostic. Do not
			// report a second overflow failure until that prerequisite is known.
			if (!amount.known || amount.upper >= info->type.bit_width)
				return true;
		}
		if (expression.text == "-" && info->type.IsUnsignedInteger()
		    && ProvesLessEqual(*expression.second, *expression.first, facts))
			return true;
		return NonnegativeBinaryResultFits(
			expression.text,
			info->type,
			Evaluate(*expression.first, facts),
			Evaluate(*expression.second, facts)
		);
	}

	bool Prover::ProvesLessEqual(const Expr& left, const Expr& right, const Facts& facts) const
	{
		const Interval left_value  = Evaluate(left, facts);
		const Interval right_value = Evaluate(right, facts);
		if (left_value.known && right_value.known && left_value.upper <= right_value.lower)
			return true;

		const std::string left_path  = ExpressionPath(left);
		const std::string right_path = ExpressionPath(right);
		return ProvesPathLessEqual(left_path, right_path, facts);
	}

	bool Prover::ProvesPathLessEqual(
		std::string_view left,
		std::string_view right,
		const Facts&     facts
	) const
	{
		if (left.empty() || right.empty())
			return false;

		struct AffinePath
		{
			std::string_view base;
			int              sign   = 0;
			std::uint64_t    offset = 0;
		};
		auto split_offset = [](std::string_view path)
		{
			AffinePath        result{path, 0, 0};
			const std::size_t operation = path.find_last_of("+-");
			if (operation == std::string_view::npos || operation == 0
			    || operation + 1 == path.size())
				return result;
			std::uint64_t offset = 0;
			for (std::size_t index = operation + 1; index < path.size(); ++index)
			{
				const char digit = path[index];
				if (digit < '0' || digit > '9'
				    || offset > (std::numeric_limits<std::uint64_t>::max()
				                 - static_cast<std::uint64_t>(digit - '0'))
				                    / 10)
					return result;
				offset = offset * 10 + static_cast<std::uint64_t>(digit - '0');
			}
			result.base   = path.substr(0, operation);
			result.sign   = offset == 0 ? 0 : path[operation] == '+' ? 1 : -1;
			result.offset = offset;
			return result;
		};
		auto same_base_less_equal =
			[&](std::string_view candidate_left, std::string_view candidate_right)
		{
			const AffinePath lhs = split_offset(candidate_left);
			const AffinePath rhs = split_offset(candidate_right);
			if (lhs.base != rhs.base)
				return false;
			if (lhs.sign < rhs.sign)
				return true;
			if (lhs.sign > rhs.sign)
				return false;
			if (lhs.sign < 0)
				return lhs.offset >= rhs.offset;
			return lhs.offset <= rhs.offset;
		};

		std::vector<std::string_view> pending{left};
		std::vector<std::string_view> visited;
		while (!pending.empty())
		{
			const std::string_view current = pending.back();
			pending.pop_back();
			if (same_base_less_equal(current, right))
				return true;
			if (std::find(visited.begin(), visited.end(), current) != visited.end())
				continue;
			visited.push_back(current);
			for (const auto& [relation_left, relation_right]: facts.less_equal)
			{
				if (!same_base_less_equal(current, relation_left))
					continue;
				pending.push_back(relation_right);
			}
		}
		return false;
	}

	bool Prover::ProvesConversionPreservesValue(const Expr& expression, const Facts& facts) const
	{
		if (expression.arguments.size() != 1)
			return false;
		const ExpressionInfo* target_info = m_model->Get(&expression);
		const ExpressionInfo* source_info = m_model->Get(expression.arguments.front().get());
		if (!target_info || !source_info)
			return false;

		const Type* target = &target_info->type;
		const Type* source = &source_info->type;
		if (target->kind == Type::Kind::Enum && target->element)
			target = target->element.get();
		if (source->kind == Type::Kind::Enum && source->element)
			source = source->element.get();
		if (*target == *source)
			return true;
		if (target->kind == Type::Kind::Bool)
		{
			if (source->kind == Type::Kind::Bool)
				return true;
			const Interval value = Evaluate(*expression.arguments.front(), facts);
			return value.known && value.upper <= 1;
		}
		if (!target->IsConcreteInteger())
			return false;
		if (source->kind == Type::Kind::UntypedInteger)
		{
			const Interval value = Evaluate(*expression.arguments.front(), facts);
			return value.known && FitsPositiveBits(value.upper, PositiveValueBits(*target));
		}
		if (source->kind == Type::Kind::Bool)
			return PositiveValueBits(*target) >= 1;
		if (!source->IsConcreteInteger())
			return false;
		if (source->is_signed == target->is_signed && target->bit_width >= source->bit_width)
			return true;
		if (!source->is_signed && target->is_signed && target->bit_width > source->bit_width)
			return true;
		const Interval value = Evaluate(*expression.arguments.front(), facts);
		return value.known && FitsPositiveBits(value.upper, PositiveValueBits(*target));
	}

	bool Prover::ProvesConversionProducesValidEnum(const Expr& expression, const Facts& facts) const
	{
		if (!expression.first || expression.first->kind != Expr::Kind::Name
		    || expression.arguments.size() != 1)
			return false;
		const auto target = m_model->enums.find(expression.first->text);
		if (target == m_model->enums.end())
			return false;
		const ExpressionInfo* source = m_model->Get(expression.arguments.front().get());
		if (source && source->type.kind == Type::Kind::Enum
		    && source->type.name == expression.first->text)
			return true;

		const Interval value = Evaluate(*expression.arguments.front(), facts);
		if (!value.known || value.lower != value.upper)
			return false;
		std::uint64_t candidate = value.lower;
		if (m_wrapping_depth != 0 && target->second.type.bit_width < 64)
			candidate &= UnsignedMaximum(target->second.type.bit_width);
		for (const auto& [name, case_value]: target->second.cases)
		{
			(void)name;
			if (candidate == case_value)
				return true;
		}
		return false;
	}

	bool Prover::IsKnownNonzero(const Expr& expression, const Facts& facts) const
	{
		const Interval value = Evaluate(expression, facts);
		if (value.known && value.lower > 0)
			return true;
		if (expression.kind == Expr::Kind::Unary && expression.first
		    && (expression.text == "+" || expression.text == "-"))
			return IsKnownNonzero(*expression.first, facts);
		const std::string path = ExpressionPath(expression);
		return !path.empty()
		    && std::find(facts.nonzero.begin(), facts.nonzero.end(), path) != facts.nonzero.end();
	}

	Interval Prover::Evaluate(const Expr& expression, const Facts& facts) const
	{
		const ExpressionInfo* info            = m_model->Get(&expression);
		auto                  declared_domain = [&]() -> Interval
		{
			if (!info)
				return Interval::Unknown();
			if (info->type == Type::Bool())
				return Interval{true, 0, 1};
			if (info->type.IsUnsignedInteger() && info->type.bit_width <= 64)
				return Interval{true, 0, IntegerMaximum(info->type)};
			return Interval::Unknown();
		};
		auto fit_declared_width = [&](Interval value)
		{
			if (!value.known || !info)
				return value;
			if (info->type == Type::Bool())
				return value.upper <= 1 ? value : Interval::Unknown();
			if ((info->type.IsConcreteInteger() || info->type.kind == Type::Kind::Enum)
			    && !FitsPositiveBits(value.upper, PositiveValueBits(info->type)))
				return Interval::Unknown();
			return value;
		};
		if (expression.kind == Expr::Kind::Name)
		{
			const auto found = facts.intervals.find(expression.text);
			if (found != facts.intervals.end() && found->second.known)
				return found->second;
		}
		if (expression.kind == Expr::Kind::Member && expression.text == "len" && expression.first)
		{
			return EvaluateLength(ExpressionPath(*expression.first), facts);
		}
		if (expression.kind == Expr::Kind::Call && expression.first
		    && expression.first->kind == Expr::Kind::Name)
		{
			const auto function = m_model->functions.find(expression.first->text);
			if (function != m_model->functions.end() && function->second.declaration)
			{
				const FunctionDecl& declaration = *function->second.declaration;
				const Expr*         summary     = ProofSummaryExpression(declaration);
				if (summary && declaration.parameters.size() == expression.arguments.size())
				{
					Facts nested = facts;
					for (std::size_t index = 0; index < declaration.parameters.size(); ++index)
						nested.intervals[declaration.parameters[index].name] =
							Evaluate(*expression.arguments[index], facts);
					for (const auto& contract: declaration.contracts)
						if (!ProveCondition(*contract, nested))
							return Interval::Unknown();
					return fit_declared_width(Evaluate(*summary, nested));
				}
			}
		}
		if (expression.kind == Expr::Kind::Call && expression.arguments.size() == 1
		    && expression.first && expression.first->kind == Expr::Kind::Name
		    && m_model->functions.count(expression.first->text) == 0)
		{
			const Interval converted =
				fit_declared_width(Evaluate(*expression.arguments.front(), facts));
			return converted.known ? converted : declared_domain();
		}
		if (expression.kind == Expr::Kind::Unary && expression.first)
		{
			const Interval operand = Evaluate(*expression.first, facts);
			if (expression.text == "!" && operand.known && operand.lower == operand.upper)
				return Interval::Exact(operand.lower == 0 ? 1 : 0);
			if (expression.text == "+")
				return fit_declared_width(operand);
			return declared_domain();
		}
		if (info && info->interval.known)
			return fit_declared_width(info->interval);
		if (expression.kind != Expr::Kind::Binary || !expression.first || !expression.second)
			return declared_domain();
		const Interval left  = Evaluate(*expression.first, facts);
		const Interval right = Evaluate(*expression.second, facts);
		if (!left.known || !right.known)
			return Interval::Unknown();
		if (expression.text == "+")
		{
			if (std::numeric_limits<std::uint64_t>::max() - left.upper < right.upper)
				return Interval::Unknown();
			return fit_declared_width(
				Interval{true, left.lower + right.lower, left.upper + right.upper}
			);
		}
		if (expression.text == "-")
		{
			if (left.lower < right.upper)
				return Interval::Unknown();
			return fit_declared_width(
				Interval{true, left.lower - right.upper, left.upper - right.lower}
			);
		}
		if (expression.text == "*")
		{
			if (right.upper != 0
			    && left.upper > std::numeric_limits<std::uint64_t>::max() / right.upper)
				return Interval::Unknown();
			return fit_declared_width(
				Interval{true, left.lower * right.lower, left.upper * right.upper}
			);
		}
		if (expression.text == "/" && right.lower > 0 && left.lower == left.upper
		    && right.lower == right.upper)
			return fit_declared_width(Interval::Exact(left.lower / right.lower));
		if (expression.text == "/" && right.lower > 0)
			return fit_declared_width(
				Interval{true, left.lower / right.upper, left.upper / right.lower}
			);
		if (expression.text == "%" && right.lower > 0 && left.lower == left.upper
		    && right.lower == right.upper)
			return fit_declared_width(Interval::Exact(left.lower % right.lower));
		if (expression.text == "%" && right.lower > 0)
			return fit_declared_width(Interval{true, 0, right.upper - 1});
		if (expression.text == "&")
			return fit_declared_width(Interval{true, 0, std::min(left.upper, right.upper)});
		if (expression.text == "|" || expression.text == "^")
		{
			const std::uint32_t bits    = std::max(BitLength(left.upper), BitLength(right.upper));
			const std::uint64_t maximum = bits >= 64 ? std::numeric_limits<std::uint64_t>::max()
			                            : bits == 0  ? 0
			                                         : (std::uint64_t{1} << bits) - 1;
			return fit_declared_width(Interval{true, 0, maximum});
		}
		if (expression.text == ">>" && right.upper < 64)
			return fit_declared_width(Interval{true, 0, left.upper >> right.lower});
		if (expression.text == "<<" && right.upper < 64
		    && left.upper <= (std::numeric_limits<std::uint64_t>::max() >> right.upper))
			return fit_declared_width(
				Interval{true, left.lower << right.lower, left.upper << right.upper}
			);
		if (expression.text == "<")
		{
			if (left.upper < right.lower)
				return Interval::Exact(1);
			if (left.lower >= right.upper)
				return Interval::Exact(0);
		}
		if (expression.text == "<=")
		{
			if (left.upper <= right.lower)
				return Interval::Exact(1);
			if (left.lower > right.upper)
				return Interval::Exact(0);
		}
		if (expression.text == ">")
		{
			if (left.lower > right.upper)
				return Interval::Exact(1);
			if (left.upper <= right.lower)
				return Interval::Exact(0);
		}
		if (expression.text == ">=")
		{
			if (left.lower >= right.upper)
				return Interval::Exact(1);
			if (left.upper < right.lower)
				return Interval::Exact(0);
		}
		if (expression.text == "==")
		{
			if (left.lower == left.upper && right.lower == right.upper && left.lower == right.lower)
				return Interval::Exact(1);
			if (left.upper < right.lower || right.upper < left.lower)
				return Interval::Exact(0);
		}
		if (expression.text == "!=")
		{
			if (left.upper < right.lower || right.upper < left.lower)
				return Interval::Exact(1);
			if (left.lower == left.upper && right.lower == right.upper && left.lower == right.lower)
				return Interval::Exact(0);
		}
		return declared_domain();
	}

	Interval Prover::EvaluateContract(
		const Expr&         expression,
		const Facts&        facts,
		const FunctionDecl& callee,
		const Expr&         call
	) const
	{
		const ExpressionInfo* info               = m_model->Get(&expression);
		auto                  fit_declared_width = [&](Interval value)
		{
			if (!value.known || !info)
				return value;
			if (info->type == Type::Bool())
				return value.upper <= 1 ? value : Interval::Unknown();
			if ((info->type.IsConcreteInteger() || info->type.kind == Type::Kind::Enum)
			    && !FitsPositiveBits(value.upper, PositiveValueBits(info->type)))
				return Interval::Unknown();
			return value;
		};
		auto parameter_index = [&](const std::string& name) -> std::optional<std::size_t>
		{
			for (std::size_t index = 0;
			     index < callee.parameters.size() && index < call.arguments.size();
			     ++index)
				if (callee.parameters[index].name == name)
					return index;
			return std::nullopt;
		};

		if (expression.kind == Expr::Kind::Name)
		{
			if (const auto index = parameter_index(expression.text))
				return Evaluate(*call.arguments[*index], facts);
			return Evaluate(expression, facts);
		}
		if (expression.kind == Expr::Kind::Member && expression.text == "len" && expression.first
		    && expression.first->kind == Expr::Kind::Name)
		{
			if (const auto index = parameter_index(expression.first->text))
			{
				const Expr&           actual      = *call.arguments[*index];
				const ExpressionInfo* actual_info = m_model->Get(&actual);
				if (actual_info && actual_info->type.kind == Type::Kind::Array)
					return Interval::Exact(actual_info->type.array_length);
				const Interval length = EvaluateLength(ExpressionPath(actual), facts);
				if (length.known)
					return length;
			}
			return Interval::Unknown();
		}
		if (expression.kind == Expr::Kind::Call && expression.first
		    && expression.first->kind == Expr::Kind::Name)
		{
			const auto function = m_model->functions.find(expression.first->text);
			if (function != m_model->functions.end() && function->second.declaration
			    && function->second.declaration != &callee)
			{
				const FunctionDecl& declaration = *function->second.declaration;
				const Expr*         summary     = ProofSummaryExpression(declaration);
				if (summary && declaration.parameters.size() == expression.arguments.size())
				{
					Facts nested = facts;
					for (std::size_t index = 0; index < declaration.parameters.size(); ++index)
						nested.intervals[declaration.parameters[index].name] =
							EvaluateContract(*expression.arguments[index], facts, callee, call);
					for (const auto& contract: declaration.contracts)
						if (!ProveCondition(*contract, nested))
							return Interval::Unknown();
					return fit_declared_width(Evaluate(*summary, nested));
				}
			}
		}
		if (expression.kind == Expr::Kind::Call && expression.arguments.size() == 1
		    && expression.first && expression.first->kind == Expr::Kind::Name
		    && m_model->functions.count(expression.first->text) == 0)
			return fit_declared_width(
				EvaluateContract(*expression.arguments.front(), facts, callee, call)
			);
		if (expression.kind == Expr::Kind::Unary && expression.first)
		{
			const Interval operand = EvaluateContract(*expression.first, facts, callee, call);
			if (expression.text == "!" && operand.known && operand.lower == operand.upper)
				return Interval::Exact(operand.lower == 0 ? 1 : 0);
			return Interval::Unknown();
		}
		if (expression.kind != Expr::Kind::Binary || !expression.first || !expression.second)
			return Evaluate(expression, facts);

		const Interval left  = EvaluateContract(*expression.first, facts, callee, call);
		const Interval right = EvaluateContract(*expression.second, facts, callee, call);
		if (!left.known || !right.known)
			return Interval::Unknown();
		if (expression.text == "+"
		    && std::numeric_limits<std::uint64_t>::max() - left.upper >= right.upper)
			return fit_declared_width(
				Interval{true, left.lower + right.lower, left.upper + right.upper}
			);
		if (expression.text == "-" && left.lower >= right.upper)
			return fit_declared_width(
				Interval{true, left.lower - right.upper, left.upper - right.lower}
			);
		if (expression.text == "*"
		    && (right.upper == 0
		        || left.upper <= std::numeric_limits<std::uint64_t>::max() / right.upper))
			return fit_declared_width(
				Interval{true, left.lower * right.lower, left.upper * right.upper}
			);
		if (expression.text == "/" && right.lower > 0 && left.lower == left.upper
		    && right.lower == right.upper)
			return fit_declared_width(Interval::Exact(left.lower / right.lower));
		if (expression.text == "/" && right.lower > 0)
			return fit_declared_width(
				Interval{true, left.lower / right.upper, left.upper / right.lower}
			);
		if (expression.text == "%" && right.lower > 0 && left.lower == left.upper
		    && right.lower == right.upper)
			return fit_declared_width(Interval::Exact(left.lower % right.lower));
		if (expression.text == "%" && right.lower > 0)
			return fit_declared_width(Interval{true, 0, right.upper - 1});
		if (expression.text == "&")
			return fit_declared_width(Interval{true, 0, std::min(left.upper, right.upper)});
		if (expression.text == "|" || expression.text == "^")
		{
			const std::uint32_t bits    = std::max(BitLength(left.upper), BitLength(right.upper));
			const std::uint64_t maximum = bits >= 64 ? std::numeric_limits<std::uint64_t>::max()
			                            : bits == 0  ? 0
			                                         : (std::uint64_t{1} << bits) - 1;
			return fit_declared_width(Interval{true, 0, maximum});
		}
		if (expression.text == ">>" && right.upper < 64)
			return fit_declared_width(Interval{true, 0, left.upper >> right.lower});
		if (expression.text == "<<" && right.upper < 64
		    && left.upper <= (std::numeric_limits<std::uint64_t>::max() >> right.upper))
			return fit_declared_width(
				Interval{true, left.lower << right.lower, left.upper << right.upper}
			);
		if (expression.text == "<" && left.upper < right.lower)
			return Interval::Exact(1);
		if (expression.text == "<=" && left.upper <= right.lower)
			return Interval::Exact(1);
		if (expression.text == ">" && left.lower > right.upper)
			return Interval::Exact(1);
		if (expression.text == ">=" && left.lower >= right.upper)
			return Interval::Exact(1);
		if (expression.text == "==" && left.lower == left.upper && right.lower == right.upper
		    && left.lower == right.lower)
			return Interval::Exact(1);
		if (expression.text == "!=" && (left.upper < right.lower || right.upper < left.lower))
			return Interval::Exact(1);
		return Interval::Unknown();
	}

	void Prover::RefineTrue(const Expr& condition, Facts& facts) const
	{
		if (condition.kind == Expr::Kind::Unary && condition.text == "!" && condition.first)
		{
			RefineFalse(*condition.first, facts);
			return;
		}
		if (condition.kind == Expr::Kind::Binary && condition.text == "&&")
		{
			RefineTrue(*condition.first, facts);
			RefineTrue(*condition.second, facts);
			return;
		}
		if (condition.kind == Expr::Kind::Binary && condition.first && condition.second
		    && IsComparison(condition.text))
			RefineComparison(*condition.first, *condition.second, condition.text, facts);
	}

	void Prover::RefineFalse(const Expr& condition, Facts& facts) const
	{
		if (condition.kind == Expr::Kind::Unary && condition.text == "!" && condition.first)
		{
			RefineTrue(*condition.first, facts);
			return;
		}
		if (condition.kind == Expr::Kind::Binary && condition.text == "||" && condition.first
		    && condition.second)
		{
			RefineFalse(*condition.first, facts);
			RefineFalse(*condition.second, facts);
			return;
		}
		if (condition.kind != Expr::Kind::Binary || !condition.first || !condition.second
		    || !IsComparison(condition.text))
			return;
		std::string inverse;
		if (condition.text == "<")
			inverse = ">=";
		else if (condition.text == "<=")
			inverse = ">";
		else if (condition.text == ">")
			inverse = "<=";
		else if (condition.text == ">=")
			inverse = "<";
		else if (condition.text == "==")
			inverse = "!=";
		else if (condition.text == "!=")
			inverse = "==";
		RefineComparison(*condition.first, *condition.second, inverse, facts);
	}

	void Prover::RefineComparison(
		const Expr&        original_left,
		const Expr&        original_right,
		const std::string& original_operation,
		Facts&             facts
	) const
	{
		const Expr* left      = &original_left;
		const Expr* right     = &original_right;
		std::string operation = original_operation;
		if (ExpressionPath(*left).empty() && !ExpressionPath(*right).empty())
		{
			std::swap(left, right);
			if (operation == "<")
				operation = ">";
			else if (operation == "<=")
				operation = ">=";
			else if (operation == ">")
				operation = "<";
			else if (operation == ">=")
				operation = "<=";
		}

		const Interval    right_value  = Evaluate(*right, facts);
		const std::string refined_path = ExpressionPath(*left);
		const std::string right_path   = ExpressionPath(*right);
		auto              record_less_equal =
			[&](const std::string& relation_left, const std::string& relation_right)
		{
			if (relation_left.empty() || relation_right.empty())
				return;
			const std::pair<std::string, std::string> relation{relation_left, relation_right};
			if (std::find(facts.less_equal.begin(), facts.less_equal.end(), relation)
			    == facts.less_equal.end())
				facts.less_equal.push_back(relation);
		};
		if (operation == "<" || operation == "<=")
			record_less_equal(refined_path, right_path);
		else if (operation == ">" || operation == ">=")
			record_less_equal(right_path, refined_path);
		else if (operation == "==")
		{
			record_less_equal(refined_path, right_path);
			record_less_equal(right_path, refined_path);
		}
		if (!refined_path.empty() && right_value.known && right_value.lower == 0
		    && right_value.upper == 0)
		{
			const auto known = std::find(facts.nonzero.begin(), facts.nonzero.end(), refined_path);
			if ((operation == "!=" || operation == "<" || operation == ">")
			    && known == facts.nonzero.end())
				facts.nonzero.push_back(refined_path);
			else if (operation == "==" && known != facts.nonzero.end())
				facts.nonzero.erase(known);
		}
		if (left->kind == Expr::Kind::Name && right_value.known)
		{
			Interval*             value     = nullptr;
			const ExpressionInfo* left_info = m_model->Get(left);
			auto                  existing  = facts.intervals.find(left->text);
			if (existing != facts.intervals.end() && existing->second.known)
				value = &existing->second;
			else if (left_info && left_info->type.IsUnsignedInteger())
			{
				if (left_info->type.bit_width <= 64)
					value = &facts.intervals
					             .insert_or_assign(
									 left->text,
									 Interval{true, 0, IntegerMaximum(left_info->type)}
								 )
					             .first->second;
				else if (operation == "<" || operation == "<=" || operation == "==")
					value = &facts.intervals
					             .insert_or_assign(left->text, Interval{true, 0, right_value.upper})
					             .first->second;
			}
			else if (left_info && left_info->type.IsConcreteInteger() && left_info->type.is_signed)
			{
				if (operation == "==" && right_value.lower == right_value.upper)
					value = &facts.intervals
					             .insert_or_assign(left->text, Interval::Exact(right_value.lower))
					             .first->second;
				else if ((operation == ">" || operation == ">=") && left_info->type.bit_width <= 64)
					value = &facts.intervals
					             .insert_or_assign(
									 left->text,
									 Interval{true, 0, IntegerMaximum(left_info->type)}
								 )
					             .first->second;
			}
			if (value && operation == "<" && right_value.upper > 0)
				value->upper = std::min(value->upper, right_value.upper - 1);
			else if (value && operation == "<=")
				value->upper = std::min(value->upper, right_value.upper);
			else if (value && operation == ">"
			         && right_value.lower < std::numeric_limits<std::uint64_t>::max())
				value->lower = std::max(value->lower, right_value.lower + 1);
			else if (value && operation == ">=")
				value->lower = std::max(value->lower, right_value.lower);
			else if (value && operation == "==")
			{
				value->lower = std::max(value->lower, right_value.lower);
				value->upper = std::min(value->upper, right_value.upper);
			}
			else if (value && operation == "!=" && right_value.lower == 0 && right_value.upper == 0)
				value->lower = std::max<std::uint64_t>(value->lower, 1);
		}

		auto length_path = [&](const Expr& expression) -> std::string
		{
			const Expr* value = &expression;
			if (value->kind == Expr::Kind::Call && value->arguments.size() == 1
			    && ProvesConversionPreservesValue(*value, facts))
				value = value->arguments.front().get();
			if (value->kind != Expr::Kind::Member || value->text != "len" || !value->first)
				return {};
			return ExpressionPath(*value->first);
		};
		const std::string right_length = length_path(*right);
		const std::string left_path    = ExpressionPath(*left);
		const Interval    left_value   = Evaluate(*left, facts);
		// A symbolic relation involving arithmetic is useful only when the
		// arithmetic itself cannot wrap under the current facts.
		if (!left_path.empty() && !right_length.empty() && operation == "<" && left_value.known)
			facts.less_than_length[left_path] = right_length;

		if (!right_length.empty() && left_value.known && (operation == "<" || operation == "<="))
		{
			const std::uint64_t addition = operation == "<" ? 1 : 0;
			if (left_value.lower <= std::numeric_limits<std::uint64_t>::max() - addition)
			{
				const std::uint64_t minimum = left_value.lower + addition;
				facts.minimum_lengths[right_length] =
					std::max(facts.minimum_lengths[right_length], minimum);
				Interval& length = facts.length_intervals[right_length];
				if (!length.known)
					length = Interval{true, 0, std::numeric_limits<std::uint64_t>::max()};
				length.lower = std::max(length.lower, minimum);
			}
		}

		const std::string left_length = length_path(*left);
		if (!left_length.empty() && right_value.known)
		{
			Interval& length = facts.length_intervals[left_length];
			if (!length.known)
				length = Interval{true, 0, std::numeric_limits<std::uint64_t>::max()};
			if (operation == ">" && right_value.lower < std::numeric_limits<std::uint64_t>::max())
				length.lower = std::max(length.lower, right_value.lower + 1);
			else if (operation == ">=")
				length.lower = std::max(length.lower, right_value.lower);
			else if (operation == "<" && right_value.upper > 0)
				length.upper = std::min(length.upper, right_value.upper - 1);
			else if (operation == "<=")
				length.upper = std::min(length.upper, right_value.upper);
			else if (operation == "==")
			{
				length.lower = std::max(length.lower, right_value.lower);
				length.upper = std::min(length.upper, right_value.upper);
			}
			facts.minimum_lengths[left_length] =
				std::max(facts.minimum_lengths[left_length], length.lower);
		}
	}

	void Prover::ForgetAssigned(
		Facts&                  facts,
		const std::string_view* names,
		std::size_t             name_count
	) const
	{
		auto depends_on = [&](const std::string& path)
		{
			for (std::size_t index = 0; index < name_count; ++index)
			{
				const std::string_view name = names[index];
				if (PathDependsOn(path, name))
					return true;
			}
			return false;
		};

		for (std::size_t index = 0; index < name_count; ++index)
		{
			const std::string_view name     = names[index];
			const auto             interval = std::find_if(
                facts.intervals.begin(),
                facts.intervals.end(),
                [name](const auto& entry) { return entry.first == name; }
            );
			if (interval != facts.intervals.end())
				facts.intervals.erase(interval);
		}
		for (auto relation = facts.less_than_length.begin();
		     relation != facts.less_than_length.end();)
		{
			if (depends_on(relation->first) || depends_on(relation->second))
				relation = facts.less_than_length.erase(relation);
			else
				++relation;
		}
		for (auto relation = facts.less_equal.begin(); relation != facts.less_equal.end();)
		{
			if (depends_on(relation->first) || depends_on(relation->second))
				relation = facts.less_equal.erase(relation);
			else
				++relation;
		}
		for (auto minimum = facts.minimum_lengths.begin(); minimum != facts.minimum_lengths.end();)
		{
			if (depends_on(minimum->first))
				minimum = facts.minimum_lengths.erase(minimum);
			else
				++minimum;
		}
		for (auto length = facts.length_intervals.begin(); length != facts.length_intervals.end();)
		{
			if (depends_on(length->first))
				length = facts.length_intervals.erase(length);
			else
				++length;
		}
		for (auto source = facts.length_sources.begin(); source != facts.length_sources.end();)
		{
			if (depends_on(source->first) || depends_on(source->second))
				source = facts.length_sources.erase(source);
			else
				++source;
		}
		for (auto nonzero = facts.nonzero.begin(); nonzero != facts.nonzero.end();)
		{
			if (depends_on(*nonzero))
				nonzero = facts.nonzero.erase(nonzero);
			else
				++nonzero;
		}
	}

	bool Prover::ProveCondition(
		const Expr&         condition,
		const Facts&        facts,
		const FunctionDecl* callee,
		const Expr*         call
	) const
	{
		if (condition.kind == Expr::Kind::Binary && condition.text == "&&")
			return ProveCondition(*condition.first, facts, callee, call)
			    && ProveCondition(*condition.second, facts, callee, call);
		if (condition.kind == Expr::Kind::Binary && condition.text == "||")
			return ProveCondition(*condition.first, facts, callee, call)
			    || ProveCondition(*condition.second, facts, callee, call);
		if (!callee && !call && condition.kind == Expr::Kind::Binary && condition.text == "!="
		    && condition.first && condition.second)
		{
			const Interval right = Evaluate(*condition.second, facts);
			if (right.known && right.lower == 0 && right.upper == 0
			    && IsKnownNonzero(*condition.first, facts))
				return true;
		}
		if (!callee && !call && condition.kind == Expr::Kind::Binary && condition.first
		    && condition.second)
		{
			if (condition.text == "<="
			    && ProvesLessEqual(*condition.first, *condition.second, facts))
				return true;
			if (condition.text == ">="
			    && ProvesLessEqual(*condition.second, *condition.first, facts))
				return true;
			if (condition.text == "=="
			    && ProvesLessEqual(*condition.first, *condition.second, facts)
			    && ProvesLessEqual(*condition.second, *condition.first, facts))
				return true;
		}
		if (callee && call)
		{
			const Interval value = EvaluateContract(condition, facts, *callee, *call);
			return value.known && value.lower == 1 && value.upper == 1;
		}
		const Interval value = Evaluate(condition, facts);
		return value.known && value.lower == 1 && value.upper == 1;
	}

	bool Prover::ProveIndex(const Expr& expression, const Facts& facts) const
	{
		if (!expression.first || !expression.second)
			return false;
		if (expression.first->kind == Expr::Kind::Member && expression.first->text == "bits")
			return true;
		const ExpressionInfo* sequence = m_model->Get(expression.first.get());
		if (!sequence)
			return false;
		const Interval index = Evaluate(*expression.second, facts);
		if (sequence->type.kind == Type::Kind::Array)
			return index.known && index.upper < sequence->type.array_length;
		const std::string sequence_path = ExpressionPath(*expression.first);
		const std::string index_path    = ExpressionPath(*expression.second);
		if (!index_path.empty())
		{
			const auto relation = facts.less_than_length.find(index_path);
			if (relation != facts.less_than_length.end() && relation->second == sequence_path)
				return true;
			for (const auto& [bounded_path, length_path]: facts.less_than_length)
			{
				if (length_path != sequence_path)
					continue;
				if (ProvesPathLessEqual(index_path, bounded_path, facts))
					return true;
			}
		}
		const Interval length = EvaluateLength(sequence_path, facts);
		if (index.known && length.known && index.upper < length.lower)
			return true;
		const auto minimum = facts.minimum_lengths.find(sequence_path);
		return index.known && minimum != facts.minimum_lengths.end()
		    && index.upper < minimum->second;
	}

	Interval Prover::EvaluateLength(const std::string& path, const Facts& facts) const
	{
		Interval result = Interval::Unknown();
		if (const auto length = facts.length_intervals.find(path);
		    length != facts.length_intervals.end())
			result = length->second;
		if (const auto source = facts.length_sources.find(path);
		    source != facts.length_sources.end())
			if (const auto value = facts.intervals.find(source->second);
			    value != facts.intervals.end() && value->second.known)
			{
				if (!result.known)
					return value->second;
				result.lower = std::max(result.lower, value->second.lower);
				result.upper = std::min(result.upper, value->second.upper);
			}
		return result;
	}

	std::string Prover::ExpressionPath(const Expr& expression) const
	{
		if (expression.kind == Expr::Kind::Name)
			return expression.text;
		if (expression.kind == Expr::Kind::Member && expression.first)
		{
			const std::string base = ExpressionPath(*expression.first);
			return base.empty() ? std::string{} : base + '.' + expression.text;
		}
		if (expression.kind == Expr::Kind::Binary && expression.first && expression.second
		    && (expression.text == "+" || expression.text == "-"))
		{
			const std::string     base   = ExpressionPath(*expression.first);
			const ExpressionInfo* offset = m_model->Get(expression.second.get());
			if (!base.empty() && offset && offset->interval.known
			    && offset->interval.lower == offset->interval.upper)
				return base + expression.text + std::to_string(offset->interval.lower);
		}
		return {};
	}

	void Prover::Obligation(
		const SourceSpan&  span,
		const std::string& message,
		const std::string& detail
	)
	{
		++m_unresolved_count;
		m_model->diagnostics.push_back(
			Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Prover,
				span,
				message,
				detail,
			}
		);
	}
}  // namespace Rhenium
