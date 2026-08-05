#include "Semantics.h"

#include "Literals.h"
#include "StandardLibrary.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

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

		Interval DeclaredInterval(const Type& type)
		{
			if (type == Type::Bool())
				return Interval{true, 0, 1};
			if (type.IsUnsignedInteger() && type.bit_width <= 64)
				return Interval{true, 0, IntegerMaximum(type)};
			return Interval::Unknown();
		}

		Interval JoinIntervals(const Interval& left, const Interval& right)
		{
			if (!left.known || !right.known)
				return Interval::Unknown();
			return Interval{
				true,
				std::min(left.lower, right.lower),
				std::max(left.upper, right.upper),
			};
		}

		Interval IntersectIntervals(const Interval& left, const Interval& right)
		{
			if (!left.known)
				return right;
			if (!right.known)
				return left;
			const std::uint64_t lower = std::max(left.lower, right.lower);
			const std::uint64_t upper = std::min(left.upper, right.upper);
			return lower <= upper ? Interval{true, lower, upper} : Interval::Unknown();
		}

		Interval NonnegativeDifferenceInterval(
			const Interval& left,
			const Interval& right,
			bool            right_is_at_most_left
		)
		{
			if (!left.known || !right.known || right.lower > left.upper)
				return Interval::Unknown();
			if (!right_is_at_most_left && left.lower < right.upper)
				return Interval::Unknown();
			const std::uint64_t lower = left.lower >= right.upper ? left.lower - right.upper : 0;
			const std::uint64_t upper = left.upper - right.lower;
			return lower <= upper ? Interval{true, lower, upper} : Interval::Unknown();
		}

		std::uint64_t ProofTypeTag(const Type& type)
		{
			return static_cast<std::uint64_t>(type.kind)
			     | (static_cast<std::uint64_t>(type.bit_width) << 8)
			     | (static_cast<std::uint64_t>(type.is_signed) << 40)
			     | (static_cast<std::uint64_t>(type.is_const) << 41);
		}

		bool TaggedIsUnsignedInteger(std::uint64_t tag)
		{
			const auto          kind           = static_cast<Type::Kind>(tag & 0xffu);
			const bool          signed_integer = ((tag >> 40) & 1u) != 0;
			const std::uint32_t width = static_cast<std::uint32_t>((tag >> 8) & 0xffffffffu);
			return kind == Type::Kind::Integer && !signed_integer && width <= 64;
		}

		Interval TaggedDeclaredInterval(std::uint64_t tag)
		{
			const auto kind = static_cast<Type::Kind>(tag & 0xffu);
			if (kind == Type::Kind::Bool)
				return Interval{true, 0, 1};
			if (!TaggedIsUnsignedInteger(tag))
				return Interval::Unknown();
			const std::uint32_t width = static_cast<std::uint32_t>((tag >> 8) & 0xffffffffu);
			return Interval{true, 0, UnsignedMaximum(width)};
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

		bool ContainsGoto(const Stmt* statement)
		{
			if (!statement)
				return false;
			if (statement->kind == Stmt::Kind::Goto)
				return true;
			for (const auto& child: statement->statements)
				if (ContainsGoto(child.get()))
					return true;
			for (const auto& arm: statement->arms)
				if (ContainsGoto(arm.get()))
					return true;
			return ContainsGoto(statement->initializer.get())
			    || ContainsGoto(statement->iteration.get())
			    || ContainsGoto(statement->then_branch.get())
			    || ContainsGoto(statement->else_branch.get());
		}

		enum class EffectKind : std::uint8_t
		{
			ReadRegion,
			WritePlace,
			WriteRegion,
			Observable,
			UnknownWrite,
		};

		struct Effect
		{
			EffectKind  kind;
			const void* root;

			bool operator==(const Effect& other) const
			{
				return kind == other.kind && root == other.root;
			}
		};

		struct EffectSummary
		{
			std::vector<Effect> effects;

			void Add(EffectKind kind, const void* root = nullptr)
			{
				const Effect effect{kind, root};
				if (std::find(effects.begin(), effects.end(), effect) == effects.end())
					effects.push_back(effect);
			}

			bool WritesPlace(const void* symbol) const
			{
				return symbol != nullptr
				    && std::find(
						   effects.begin(),
						   effects.end(),
						   Effect{EffectKind::WritePlace, symbol}
					   ) != effects.end();
			}

			void AppendWrittenPlaces(std::vector<const void*>& symbols) const
			{
				for (const Effect& effect: effects)
					if (effect.kind == EffectKind::WritePlace && effect.root
					    && std::find(symbols.begin(), symbols.end(), effect.root) == symbols.end())
						symbols.push_back(effect.root);
			}
		};

		const Expr* RegionBase(const Expr* expression)
		{
			if (!expression)
				return nullptr;
			if (expression->kind == Expr::Kind::Name)
				return expression;
			if ((expression->kind == Expr::Kind::Index || expression->kind == Expr::Kind::Member)
			    && expression->first)
				return RegionBase(expression->first.get());
			return nullptr;
		}

		const void* RegionRoot(const Expr* expression, const SemanticModel& model)
		{
			const Expr*           base = RegionBase(expression);
			const ExpressionInfo* info = model.Get(base);
			return info ? info->symbol : nullptr;
		}

		const FunctionSymbol* ResolvedFunctionSymbol(const Expr* call, const SemanticModel& model)
		{
			if (!call || call->kind != Expr::Kind::Call)
				return nullptr;
			const ExpressionInfo* info = model.Get(call);
			const auto*           declaration =
                info ? static_cast<const FunctionDecl*>(info->symbol) : nullptr;
			if (!declaration)
				return nullptr;
			const auto function = model.functions.find(declaration->name);
			return function != model.functions.end() && function->second.declaration == declaration
			         ? &function->second
			         : nullptr;
		}

		void CollectExpressionEffects(
			const Expr*          expression,
			const SemanticModel& model,
			EffectSummary&       summary,
			bool                 recursive = true
		)
		{
			if (!expression)
				return;

			if (recursive)
			{
				CollectExpressionEffects(expression->first.get(), model, summary);
				CollectExpressionEffects(expression->second.get(), model, summary);
				CollectExpressionEffects(expression->third.get(), model, summary);
				for (const auto& argument: expression->arguments)
					CollectExpressionEffects(argument.get(), model, summary);
			}

			if (expression->kind != Expr::Kind::Call || !expression->first
			    || expression->first->kind != Expr::Kind::Name)
				return;

			const std::string& name = expression->first->text;
			if (IsIntegerTypeName(name) || name == "bool" || model.enums.count(name) != 0)
				return;
			if (IsHostedIOFunction(name))
			{
				if (!expression->arguments.empty())
					summary.Add(
						EffectKind::ReadRegion,
						RegionRoot(expression->arguments.front().get(), model)
					);
				summary.Add(EffectKind::Observable);
				return;
			}

			const FunctionSymbol* function = ResolvedFunctionSymbol(expression, model);
			if (!function)
			{
				summary.Add(EffectKind::UnknownWrite);
				return;
			}
			for (std::size_t index = 0;
			     index < function->parameters.size() && index < expression->arguments.size();
			     ++index)
			{
				const ParameterSymbol& parameter = function->parameters[index];
				const Expr*            argument  = expression->arguments[index].get();
				const void*            root      = RegionRoot(argument, model);
				if (parameter.out)
				{
					if (argument->kind == Expr::Kind::Name && root)
						summary.Add(EffectKind::WritePlace, root);
					else if (root)
						summary.Add(EffectKind::WriteRegion, root);
					else
						summary.Add(EffectKind::UnknownWrite);
				}
				if (parameter.type.kind != Type::Kind::Slice
				    && parameter.type.kind != Type::Kind::Pointer)
					continue;
				if (parameter.type.is_const)
					summary.Add(EffectKind::ReadRegion, root);
				else if (root)
					summary.Add(EffectKind::WriteRegion, root);
				else
					summary.Add(EffectKind::UnknownWrite);
			}
		}

		void CollectStatementEffects(
			const Stmt*          statement,
			const SemanticModel& model,
			EffectSummary&       summary
		)
		{
			if (!statement)
				return;
			if (statement->kind == Stmt::Kind::Assignment && statement->condition)
			{
				const Expr* target = statement->condition.get();
				const void* root   = RegionRoot(target, model);
				if (target->kind == Expr::Kind::Name && root)
					summary.Add(EffectKind::WritePlace, root);
				else if (root)
					summary.Add(EffectKind::WriteRegion, root);
				else
					summary.Add(EffectKind::UnknownWrite);
			}
			CollectExpressionEffects(statement->expression.get(), model, summary);
			CollectExpressionEffects(statement->condition.get(), model, summary);
			CollectExpressionEffects(statement->invariant.get(), model, summary);
			CollectExpressionEffects(statement->array_extent.get(), model, summary);
			for (const auto& pattern: statement->patterns)
				CollectExpressionEffects(pattern.get(), model, summary);
			for (const auto& child: statement->statements)
				CollectStatementEffects(child.get(), model, summary);
			for (const auto& arm: statement->arms)
				CollectStatementEffects(arm.get(), model, summary);
			CollectStatementEffects(statement->initializer.get(), model, summary);
			CollectStatementEffects(statement->iteration.get(), model, summary);
			CollectStatementEffects(statement->then_branch.get(), model, summary);
			CollectStatementEffects(statement->else_branch.get(), model, summary);
		}

		enum class MonotonicWrite
		{
			None,
			NonIncreasing,
			Unknown,
		};

		MonotonicWrite CombineWrites(MonotonicWrite left, MonotonicWrite right)
		{
			if (left == MonotonicWrite::Unknown || right == MonotonicWrite::Unknown)
				return MonotonicWrite::Unknown;
			if (left == MonotonicWrite::NonIncreasing || right == MonotonicWrite::NonIncreasing)
				return MonotonicWrite::NonIncreasing;
			return MonotonicWrite::None;
		}

		bool IsResolvedSymbol(
			const Expr*          expression,
			const void*          symbol,
			const SemanticModel& model
		)
		{
			if (!expression || expression->kind != Expr::Kind::Name)
				return false;
			const ExpressionInfo* info = model.Get(expression);
			return info && info->symbol == symbol;
		}

		bool ExpressionWritesPlace(
			const Expr*          expression,
			const void*          symbol,
			const SemanticModel& model
		)
		{
			EffectSummary effects;
			CollectExpressionEffects(expression, model, effects);
			return effects.WritesPlace(symbol);
		}

		MonotonicWrite AnalyzeNonIncreasingWrites(
			const Stmt*          statement,
			const void*          symbol,
			const SemanticModel& model,
			bool                 wrapping = false
		)
		{
			if (!statement)
				return MonotonicWrite::None;
			if (statement->kind == Stmt::Kind::Wrapping)
				return AnalyzeNonIncreasingWrites(
					statement->then_branch.get(),
					symbol,
					model,
					true
				);

			MonotonicWrite result = MonotonicWrite::None;
			if (ExpressionWritesPlace(statement->expression.get(), symbol, model)
			    || ExpressionWritesPlace(statement->condition.get(), symbol, model)
			    || ExpressionWritesPlace(statement->invariant.get(), symbol, model)
			    || ExpressionWritesPlace(statement->array_extent.get(), symbol, model))
				return MonotonicWrite::Unknown;

			if (statement->kind == Stmt::Kind::Assignment
			    && IsResolvedSymbol(statement->condition.get(), symbol, model))
			{
				const ExpressionInfo* target         = model.Get(statement->condition.get());
				bool                  non_increasing = target && target->type.IsUnsignedInteger();
				if (statement->operation == "=")
				{
					const Expr* value = statement->expression.get();
					non_increasing =
						non_increasing
						&& (IsResolvedSymbol(value, symbol, model)
					        || (value && value->kind == Expr::Kind::Binary && value->first
					            && IsResolvedSymbol(value->first.get(), symbol, model)
					            && (value->text == "&" || value->text == "/" || value->text == "%"
					                || value->text == ">>" || (value->text == "-" && !wrapping))));
				}
				else
					non_increasing =
						non_increasing
						&& (statement->operation == "&=" || statement->operation == "/="
					        || statement->operation == "%=" || statement->operation == ">>="
					        || (statement->operation == "-=" && !wrapping));
				result = non_increasing ? MonotonicWrite::NonIncreasing : MonotonicWrite::Unknown;
			}

			for (const auto& pattern: statement->patterns)
				if (ExpressionWritesPlace(pattern.get(), symbol, model))
					return MonotonicWrite::Unknown;
			for (const auto& child: statement->statements)
				result = CombineWrites(
					result,
					AnalyzeNonIncreasingWrites(child.get(), symbol, model, wrapping)
				);
			for (const auto& arm: statement->arms)
				result = CombineWrites(
					result,
					AnalyzeNonIncreasingWrites(arm.get(), symbol, model, wrapping)
				);
			result = CombineWrites(
				result,
				AnalyzeNonIncreasingWrites(statement->initializer.get(), symbol, model, wrapping)
			);
			result = CombineWrites(
				result,
				AnalyzeNonIncreasingWrites(statement->iteration.get(), symbol, model, wrapping)
			);
			result = CombineWrites(
				result,
				AnalyzeNonIncreasingWrites(statement->then_branch.get(), symbol, model, wrapping)
			);
			return CombineWrites(
				result,
				AnalyzeNonIncreasingWrites(statement->else_branch.get(), symbol, model, wrapping)
			);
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
		m_contract_depth   = 0;
		DeclareTopLevel(module);
		ComputeContractPurity();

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
			if (declaration->kind == Decl::Kind::Function && declaration->function)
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
				GlobalSymbol symbol{&global, global.name, ResolveType(global.type), &global};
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
							&parameter,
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

	void TypeChecker::ComputeContractPurity()
	{
		for (auto& [name, function]: m_model.functions)
		{
			(void)name;
			ComputeContractPurity(function);
		}
	}

	bool TypeChecker::ComputeContractPurity(FunctionSymbol& function)
	{
		using Purity = FunctionSymbol::ContractPurity;
		if (function.contract_purity == Purity::Pure)
			return true;
		if (function.contract_purity == Purity::Impure
		    || function.contract_purity == Purity::Checking)
			return false;

		function.contract_purity = Purity::Checking;
		bool pure = !function.is_extern && function.declaration && function.declaration->body;
		for (const ParameterSymbol& parameter: function.parameters)
			if (parameter.out
			    || ((parameter.type.kind == Type::Kind::Slice
			         || parameter.type.kind == Type::Kind::Pointer)
			        && !parameter.type.is_const))
				pure = false;
		if (pure)
			pure = ContractStatementsArePure(function.declaration->body.get());
		function.contract_purity = pure ? Purity::Pure : Purity::Impure;
		return pure;
	}

	bool TypeChecker::ContractExpressionsArePure(const Expr* expression)
	{
		if (!expression)
			return true;
		if (expression->kind == Expr::Kind::Call && expression->first
		    && expression->first->kind == Expr::Kind::Name)
		{
			const std::string& name = expression->first->text;
			if (!IsIntegerTypeName(name) && name != "bool" && m_model.enums.count(name) == 0)
			{
				if (IsHostedIOFunction(name))
					return false;
				auto function = m_model.functions.find(name);
				if (function == m_model.functions.end() || !ComputeContractPurity(function->second))
					return false;
			}
		}
		if (!ContractExpressionsArePure(expression->first.get())
		    || !ContractExpressionsArePure(expression->second.get())
		    || !ContractExpressionsArePure(expression->third.get()))
			return false;
		for (const auto& argument: expression->arguments)
			if (!ContractExpressionsArePure(argument.get()))
				return false;
		return true;
	}

	bool TypeChecker::ContractStatementsArePure(const Stmt* statement)
	{
		if (!statement)
			return true;
		if (statement->kind == Stmt::Kind::While || statement->kind == Stmt::Kind::RangeFor
		    || statement->kind == Stmt::Kind::CFor || statement->kind == Stmt::Kind::Goto
		    || statement->kind == Stmt::Kind::Label)
			return false;
		if (statement->array_extent)
			return false;
		if (statement->kind == Stmt::Kind::Assignment && statement->condition
		    && statement->condition->kind != Expr::Kind::Name)
			return false;
		if (!ContractExpressionsArePure(statement->expression.get())
		    || !ContractExpressionsArePure(statement->condition.get())
		    || !ContractExpressionsArePure(statement->invariant.get()))
			return false;
		for (const auto& pattern: statement->patterns)
			if (!ContractExpressionsArePure(pattern.get()))
				return false;
		for (const auto& child: statement->statements)
			if (!ContractStatementsArePure(child.get()))
				return false;
		for (const auto& arm: statement->arms)
			if (!ContractStatementsArePure(arm.get()))
				return false;
		return ContractStatementsArePure(statement->initializer.get())
		    && ContractStatementsArePure(statement->iteration.get())
		    && ContractStatementsArePure(statement->then_branch.get())
		    && ContractStatementsArePure(statement->else_branch.get());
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
							 parameter.symbol,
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
			++m_contract_depth;
			const Type     bool_type = Type::Bool();
			ExpressionInfo condition = CheckExpression(*contract, &bool_type);
			--m_contract_depth;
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
		m_contract_depth   = 0;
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
		if (statement.initializer)
			CollectJumps(*statement.initializer, false);
		if (statement.iteration)
			CollectJumps(*statement.iteration, false);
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
			m_model.jump_targets[jump] = target;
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
					if (m_scopes.back().count(statement.name) != 0)
					{
						AddError(
							statement.span,
							"duplicate local declaration `" + statement.name + "`"
						);
					}
					else
						m_scopes.back().emplace(
							statement.name,
							Variable{type, &statement, !statement.is_const}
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
			case Stmt::Kind::RangeFor:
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
					if (m_scopes.back().count(statement.name) != 0)
						AddError(
							statement.span,
							"duplicate loop variable `" + statement.name + "`"
						);
					else
						m_scopes.back().emplace(
							statement.name,
							Variable{loop_type, &statement, false}
						);
					++m_loop_depth;
					if (statement.then_branch)
						CheckStatement(*statement.then_branch);
					--m_loop_depth;
					PopScope();
					break;
				}
			case Stmt::Kind::CFor:
				{
					PushScope();
					if (statement.initializer)
						CheckStatement(*statement.initializer);
					const Type bool_type = Type::Bool();
					if (statement.condition)
					{
						ExpressionInfo condition =
							CheckExpression(*statement.condition, &bool_type);
						if (condition.type != bool_type && !condition.type.IsError())
							AddError(
								statement.condition->span,
								"C-style for-loop condition must have type bool"
							);
					}
					if (statement.invariant)
					{
						ExpressionInfo invariant =
							CheckExpression(*statement.invariant, &bool_type);
						if (invariant.type != bool_type && !invariant.type.IsError())
							AddError(
								statement.invariant->span,
								"loop invariant must have type bool"
							);
					}
					++m_loop_depth;
					if (statement.iteration)
						CheckStatement(*statement.iteration);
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
						result.symbol     = variable->symbol;
						result.is_lvalue  = true;
						result.is_mutable = variable->is_mutable;
						break;
					}
					const auto global = m_model.globals.find(expression.text);
					if (global != m_model.globals.end())
					{
						result.type       = global->second.type;
						result.symbol     = global->second.symbol;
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
		result.is_wrapping               = m_wrapping_depth != 0;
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
			if (m_contract_depth != 0)
				AddError(
					expression.span,
					"`requires` expressions must be pure",
					"hosted I/O cannot be used in a contract because contracts emit no runtime "
					"evaluation"
				);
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
		if (m_contract_depth != 0 && symbol.contract_purity != FunctionSymbol::ContractPurity::Pure)
			AddError(
				expression.span,
				"`requires` expressions must call only pure, defined functions",
				"`" + name
					+ "` is external, recursive, has unproved loop/jump termination, writes "
					  "through a caller-visible parameter, or transitively calls such a function"
			);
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
		CheckCallDisjointness(expression, symbol);
		result.type   = symbol.return_type;
		result.symbol = symbol.declaration;
		return result;
	}

	void TypeChecker::CheckCallDisjointness(const Expr& call, const FunctionSymbol& function)
	{
		enum class OriginKind
		{
			Unknown,
			Local,
			Borrowed,
			Global,
		};
		struct Origin
		{
			OriginKind  kind             = OriginKind::Unknown;
			const void* symbol           = nullptr;
			bool        contract_noalias = false;
			bool        contract_out     = false;
		};

		auto origin_for = [&](const Expr& argument) -> Origin
		{
			const Expr* base = RegionBase(&argument);
			const void* root = RegionRoot(&argument, m_model);
			if (!base || !root)
				return {};
			const auto global = m_model.globals.find(base->text);
			if (global != m_model.globals.end() && global->second.symbol == root)
			{
				return Origin{OriginKind::Global, root, false, false};
			}
			if (m_current_function)
				for (const ParameterSymbol& parameter: m_current_function->parameters)
					if (parameter.symbol == root)
					{
						const bool borrowed = parameter.out
						                   || parameter.type.kind == Type::Kind::Slice
						                   || parameter.type.kind == Type::Kind::Pointer;
						return Origin{
							borrowed ? OriginKind::Borrowed : OriginKind::Local,
							root,
							parameter.noalias,
							parameter.out
						};
					}
			const ExpressionInfo* info = m_model.Get(&argument);
			if (argument.kind == Expr::Kind::Name && info
			    && (info->type.kind == Type::Kind::Pointer || info->type.kind == Type::Kind::Slice))
				return {};
			return Origin{OriginKind::Local, root, false, false};
		};
		auto is_memory_parameter = [](const ParameterSymbol& parameter)
		{
			return parameter.out || parameter.type.kind == Type::Kind::Slice
			    || parameter.type.kind == Type::Kind::Pointer;
		};
		auto disjoint = [](const Origin& left, const Origin& right, bool out_required)
		{
			if (!left.symbol || !right.symbol || left.kind == OriginKind::Unknown
			    || right.kind == OriginKind::Unknown || left.symbol == right.symbol)
				return false;
			if (left.kind == OriginKind::Local || right.kind == OriginKind::Local)
				return true;
			if (left.kind == OriginKind::Global && right.kind == OriginKind::Global)
				return true;
			return left.contract_noalias || right.contract_noalias
			    || (out_required && (left.contract_out || right.contract_out));
		};

		const std::size_t count = std::min(call.arguments.size(), function.parameters.size());
		for (std::size_t left = 0; left < count; ++left)
		{
			if (!is_memory_parameter(function.parameters[left]))
				continue;
			for (std::size_t right = left + 1; right < count; ++right)
			{
				if (!is_memory_parameter(function.parameters[right]))
					continue;
				const bool noalias_required =
					function.parameters[left].noalias || function.parameters[right].noalias;
				const bool out_required =
					function.parameters[left].out || function.parameters[right].out;
				if (!noalias_required && !out_required)
					continue;
				const Origin left_origin  = origin_for(*call.arguments[left]);
				const Origin right_origin = origin_for(*call.arguments[right]);
				if (disjoint(left_origin, right_origin, out_required))
					continue;
				AddError(
					call.span,
					"cannot prove `" + std::string(noalias_required ? "noalias" : "out")
						+ "` arguments " + std::to_string(left + 1) + " and "
						+ std::to_string(right + 1) + " to `" + function.name + "` are disjoint",
					"pass distinct local storage or propagate enclosing `noalias`/`out` "
					"parameters; unproved writable aliases cannot reach LLVM"
				);
			}
		}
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

	std::size_t Prover::ProofTermHash::operator()(const ProofTerm& term) const
	{
		auto mix = [](std::size_t seed, std::size_t value)
		{ return seed ^ (value + 0x9e3779b97f4a7c15ull + (seed << 6) + (seed >> 2)); };
		std::size_t result = static_cast<std::size_t>(term.operation);
		result             = mix(result, term.left);
		result             = mix(result, term.right);
		result             = mix(result, std::hash<const void*>{}(term.symbol));
		result             = mix(result, std::hash<std::uint64_t>{}(term.value));
		result             = mix(result, std::hash<std::uint64_t>{}(term.type_tag));
		return mix(result, std::hash<bool>{}(term.is_wrapping));
	}

	Prover::TermId Prover::InternTerm(const ProofTerm& term) const
	{
		if (term.operation == TermOperation::Invalid)
			return 0;
		if (m_terms.empty())
			m_terms.push_back(ProofTerm{});
		if (const auto found = m_term_ids.find(term); found != m_term_ids.end())
			return found->second;
		if (m_terms.size() >= std::numeric_limits<TermId>::max())
			return 0;
		const TermId id = static_cast<TermId>(m_terms.size());
		m_terms.push_back(term);
		m_term_ids.emplace(term, id);
		return id;
	}

	Prover::TermId Prover::SymbolTerm(const void* symbol, const Type& type) const
	{
		if (symbol == nullptr)
			return 0;
		ProofTerm term;
		term.operation = TermOperation::Symbol;
		term.symbol    = symbol;
		term.type_tag  = ProofTypeTag(type);
		return InternTerm(term);
	}

	Prover::TermId Prover::TermFor(const Expr& expression) const
	{
		const ExpressionInfo* info = m_model->Get(&expression);
		if (!info)
			return 0;
		if (expression.kind == Expr::Kind::Name)
			return SymbolTerm(info->symbol, info->type);
		if (expression.kind == Expr::Kind::Member && expression.text == "len" && expression.first)
		{
			const TermId base = TermFor(*expression.first);
			return base == 0 ? 0
			                 : InternTerm(
								   ProofTerm{
									   TermOperation::Length,
									   base,
									   0,
									   nullptr,
									   0,
									   ProofTypeTag(info->type),
								   }
							   );
		}
		if (info->interval.known && info->interval.lower == info->interval.upper)
			return InternTerm(
				ProofTerm{
					TermOperation::Constant,
					0,
					0,
					nullptr,
					info->interval.lower,
					ProofTypeTag(info->type),
				}
			);
		if (expression.kind == Expr::Kind::Unary && expression.first)
		{
			TermOperation operation = TermOperation::Invalid;
			if (expression.text == "-")
				operation = TermOperation::Negate;
			else if (expression.text == "~")
				operation = TermOperation::BitNot;
			else if (expression.text == "+")
				return TermFor(*expression.first);
			const TermId operand = TermFor(*expression.first);
			return operation == TermOperation::Invalid || operand == 0
			         ? 0
			         : InternTerm(
						   ProofTerm{
							   operation,
							   operand,
							   0,
							   nullptr,
							   0,
							   ProofTypeTag(info->type),
							   info->is_wrapping,
						   }
					   );
		}
		if (expression.kind == Expr::Kind::Binary && expression.first && expression.second)
		{
			TermOperation operation = TermOperation::Invalid;
			if (expression.text == "+")
				operation = TermOperation::Add;
			else if (expression.text == "-")
				operation = TermOperation::Subtract;
			else if (expression.text == "*")
				operation = TermOperation::Multiply;
			else if (expression.text == "/")
				operation = TermOperation::Divide;
			else if (expression.text == "%")
				operation = TermOperation::Remainder;
			else if (expression.text == "&")
				operation = TermOperation::BitAnd;
			else if (expression.text == "|")
				operation = TermOperation::BitOr;
			else if (expression.text == "^")
				operation = TermOperation::BitXor;
			else if (expression.text == "<<")
				operation = TermOperation::ShiftLeft;
			else if (expression.text == ">>")
				operation = TermOperation::ShiftRight;
			const TermId left  = TermFor(*expression.first);
			const TermId right = TermFor(*expression.second);
			return operation == TermOperation::Invalid || left == 0 || right == 0
			         ? 0
			         : InternTerm(
						   ProofTerm{
							   operation,
							   left,
							   right,
							   nullptr,
							   0,
							   ProofTypeTag(info->type),
							   info->is_wrapping,
						   }
					   );
		}
		if (expression.kind == Expr::Kind::Call && expression.arguments.size() == 1
		    && expression.first && expression.first->kind == Expr::Kind::Name
		    && (IsIntegerTypeName(expression.first->text) || expression.first->text == "bool"
		        || m_model->enums.count(expression.first->text) != 0))
		{
			const TermId operand = TermFor(*expression.arguments.front());
			return operand == 0 ? 0
			                    : InternTerm(
									  ProofTerm{
										  TermOperation::Convert,
										  operand,
										  0,
										  nullptr,
										  0,
										  ProofTypeTag(info->type),
										  info->is_wrapping,
									  }
								  );
		}
		return 0;
	}

	bool Prover::TermDependsOn(TermId term, const void* symbol) const
	{
		if (term == 0 || symbol == nullptr || term >= m_terms.size())
			return false;
		const ProofTerm& node = m_terms[term];
		if (node.operation == TermOperation::Symbol)
			return node.symbol == symbol;
		return TermDependsOn(node.left, symbol) || TermDependsOn(node.right, symbol);
	}

	void Prover::Prove(const Module& module, SemanticModel& model)
	{
		VerificationBuildResult verification = BuildVerificationIR(module, model);
		model.diagnostics.insert(
			model.diagnostics.end(),
			std::make_move_iterator(verification.diagnostics.begin()),
			std::make_move_iterator(verification.diagnostics.end())
		);
		for (VerificationIRIssue& issue: VerifyVerificationIR(verification.module))
			model.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Prover,
					issue.span,
					"internal verification IR invariant failed",
					std::move(issue.message),
				}
			);
		if (HasErrors(model.diagnostics))
		{
			model.proof_checked  = true;
			model.proof_complete = false;
			return;
		}

		m_model            = &model;
		m_unresolved_count = 0;
		m_wrapping_depth   = 0;
		m_emit_obligations = true;
		m_terms.clear();
		m_term_ids.clear();
		m_result_summary_stack.clear();
		m_loop_contexts.clear();
		m_goto_edges.clear();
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
			else if (declaration->kind == Decl::Kind::Function && declaration->function)
				ProveFunction(*declaration->function);
		}
		model.proof_checked = true;
		model.proof_complete =
			model.type_checked && m_unresolved_count == 0 && !HasErrors(model.diagnostics);

		VerificationProofResult verification_proof = ProveVerificationIR(verification.module);
		model.verification_ir_checked          = verification_proof.checked;
		model.verification_ir_supported        = verification_proof.supported;
		model.verification_ir_complete         = verification_proof.complete;
		model.verification_ir_unresolved_count = verification_proof.unresolved_count;
		model.verification_ir_parity = verification_proof.supported
		                             && verification_proof.complete == model.proof_complete;
		model.verification_ir_diagnostics = std::move(verification_proof.diagnostics);
	}

	void Prover::ProveFunction(const FunctionDecl& function)
	{
		m_wrapping_depth = 0;
		m_loop_contexts.clear();
		Facts      facts;
		const auto symbol = m_model->functions.find(function.name);
		if (symbol != m_model->functions.end())
		{
			for (const ParameterSymbol& parameter: symbol->second.parameters)
			{
				const TermId term = SymbolTerm(parameter.symbol, parameter.type);
				if (parameter.type.IsUnsignedInteger() && parameter.type.bit_width <= 64)
					facts.intervals[term] = Interval{true, 0, IntegerMaximum(parameter.type)};
				if (parameter.type.kind == Type::Kind::Slice)
					facts.length_intervals[term] =
						Interval{true, 0, std::numeric_limits<std::uint64_t>::max()};
				if (parameter.type.kind == Type::Kind::Array)
					facts.length_intervals[term] = Interval::Exact(parameter.type.array_length);
			}
		}
		for (const auto& contract: function.contracts)
		{
			// A precondition emits no runtime evaluation in the callee. Its own
			// operations must nevertheless be proved defined before it is assumed.
			const std::size_t obligations_before = m_unresolved_count;
			DiagnoseImpossibleConditionTerms(*contract, facts);
			ProveExpression(*contract, facts);
			if (m_unresolved_count == obligations_before && ProveCondition(*contract, facts))
				Obligation(
					contract->span,
					"redundant `requires` clause",
					"this condition already follows from the parameter types and preceding "
					"`requires` clauses"
				);
			RefineTrue(*contract, facts);
		}
		m_goto_edges.clear();
		const bool has_goto = ContainsGoto(function.body.get());
		if (has_goto)
		{
			m_emit_obligations                       = false;
			constexpr std::size_t maximum_iterations = 64;
			for (std::size_t iteration = 0; iteration < maximum_iterations; ++iteration)
			{
				m_goto_iteration     = iteration;
				m_goto_edges_changed = false;
				Facts pass_facts     = facts;
				ProveStatement(*function.body, pass_facts);
				if (!m_goto_edges_changed)
					break;
				if (iteration + 1 == maximum_iterations)
				{
					// A finite proof budget must fail closed. An empty state retains
					// declared type ranges but no path-specific fact.
					for (const auto& [jump, label]: m_model->jump_targets)
					{
						if (jump->span.begin.offset >= function.body->span.begin.offset
						    && jump->span.end.offset <= function.body->span.end.offset)
							m_goto_edges[label] = {};
					}
				}
			}
			m_emit_obligations = true;
		}
		if (function.body)
			ProveStatement(*function.body, facts);
		m_goto_edges.clear();
		m_emit_obligations = true;
		m_wrapping_depth   = 0;
		m_loop_contexts.clear();
	}

	void Prover::ReduceFacts(Facts& facts) const
	{
		bool changed = false;
		do
		{
			changed = false;
			for (const auto& [left_term, right_term]: facts.less_equal)
			{
				auto left  = facts.intervals.find(left_term);
				auto right = facts.intervals.find(right_term);
				if (left == facts.intervals.end() || right == facts.intervals.end()
				    || !left->second.known || !right->second.known)
					continue;

				const std::uint64_t left_upper = std::min(left->second.upper, right->second.upper);
				if (left->second.lower <= left_upper && left_upper < left->second.upper)
				{
					left->second.upper = left_upper;
					changed            = true;
				}

				const std::uint64_t right_lower = std::max(right->second.lower, left->second.lower);
				if (right_lower <= right->second.upper && right_lower > right->second.lower)
				{
					right->second.lower = right_lower;
					changed             = true;
				}
			}
		}
		while (changed);

		for (const auto& [term, interval]: facts.intervals)
			if (interval.known && interval.lower > 0
			    && std::find(facts.nonzero.begin(), facts.nonzero.end(), term)
			           == facts.nonzero.end())
				facts.nonzero.push_back(term);
	}

	Prover::Facts Prover::JoinFacts(Facts left, const Facts& right) const
	{
		std::vector<std::pair<TermId, TermId>> common_length_bounds;
		for (const auto& relation: left.less_than_length)
			if (ProvesTermBelowLength(relation.first, relation.second, right))
				common_length_bounds.push_back(relation);
		for (const auto& relation: right.less_than_length)
		{
			const std::pair<TermId, TermId> candidate{relation.first, relation.second};
			if (ProvesTermBelowLength(candidate.first, candidate.second, left)
			    && std::find(common_length_bounds.begin(), common_length_bounds.end(), candidate)
			           == common_length_bounds.end())
				common_length_bounds.push_back(candidate);
		}
		for (auto iterator = left.intervals.begin(); iterator != left.intervals.end();)
		{
			const auto other = right.intervals.find(iterator->first);
			if (!iterator->second.known || other == right.intervals.end() || !other->second.known)
				iterator = left.intervals.erase(iterator);
			else
			{
				iterator->second = JoinIntervals(iterator->second, other->second);
				++iterator;
			}
		}
		for (auto iterator = left.less_than_length.begin();
		     iterator != left.less_than_length.end();)
		{
			const auto other = right.less_than_length.find(iterator->first);
			if (other == right.less_than_length.end() || other->second != iterator->second)
				iterator = left.less_than_length.erase(iterator);
			else
				++iterator;
		}
		for (auto relation = left.less_equal.begin(); relation != left.less_equal.end();)
		{
			if (std::find(right.less_equal.begin(), right.less_equal.end(), *relation)
			    == right.less_equal.end())
				relation = left.less_equal.erase(relation);
			else
				++relation;
		}
		for (auto minimum = left.minimum_lengths.begin(); minimum != left.minimum_lengths.end();)
		{
			const auto other = right.minimum_lengths.find(minimum->first);
			if (other == right.minimum_lengths.end())
				minimum = left.minimum_lengths.erase(minimum);
			else
			{
				minimum->second = std::min(minimum->second, other->second);
				++minimum;
			}
		}
		for (auto iterator = left.length_intervals.begin();
		     iterator != left.length_intervals.end();)
		{
			const auto other = right.length_intervals.find(iterator->first);
			if (!iterator->second.known || other == right.length_intervals.end()
			    || !other->second.known)
				iterator = left.length_intervals.erase(iterator);
			else
			{
				iterator->second = JoinIntervals(iterator->second, other->second);
				++iterator;
			}
		}
		for (auto iterator = left.length_sources.begin(); iterator != left.length_sources.end();)
		{
			const auto other = right.length_sources.find(iterator->first);
			if (other == right.length_sources.end() || other->second != iterator->second)
				iterator = left.length_sources.erase(iterator);
			else
				++iterator;
		}
		for (auto nonzero = left.nonzero.begin(); nonzero != left.nonzero.end();)
		{
			if (std::find(right.nonzero.begin(), right.nonzero.end(), *nonzero)
			    == right.nonzero.end())
				nonzero = left.nonzero.erase(nonzero);
			else
				++nonzero;
		}
		for (const auto& relation: common_length_bounds)
			left.less_than_length[relation.first] = relation.second;
		ReduceFacts(left);
		return left;
	}

	void Prover::MergeEdgeFacts(std::optional<Facts>& edge, const Facts& facts) const
	{
		if (edge)
			*edge = JoinFacts(std::move(*edge), facts);
		else
			edge = facts;
	}

	bool Prover::FactsEqual(const Facts& left, const Facts& right) const
	{
		auto interval_maps_equal = [](const auto& first, const auto& second)
		{
			if (first.size() != second.size())
				return false;
			for (const auto& [term, interval]: first)
			{
				const auto found = second.find(term);
				if (found == second.end() || interval.known != found->second.known
				    || interval.lower != found->second.lower
				    || interval.upper != found->second.upper)
					return false;
			}
			return true;
		};
		auto vectors_equal_as_sets = [](const auto& first, const auto& second)
		{
			return std::all_of(
					   first.begin(),
					   first.end(),
					   [&](const auto& value)
					   { return std::find(second.begin(), second.end(), value) != second.end(); }
				   )
			    && std::all_of(
					   second.begin(),
					   second.end(),
					   [&](const auto& value)
					   { return std::find(first.begin(), first.end(), value) != first.end(); }
				);
		};
		return interval_maps_equal(left.intervals, right.intervals)
		    && left.less_than_length == right.less_than_length
		    && vectors_equal_as_sets(left.less_equal, right.less_equal)
		    && left.minimum_lengths == right.minimum_lengths
		    && interval_maps_equal(left.length_intervals, right.length_intervals)
		    && left.length_sources == right.length_sources
		    && vectors_equal_as_sets(left.nonzero, right.nonzero);
	}

	Prover::Facts Prover::WidenFacts(const Facts& previous, Facts next) const
	{
		next = JoinFacts(previous, next);
		for (const auto& [term, old_interval]: previous.intervals)
		{
			const auto current = next.intervals.find(term);
			if (current != next.intervals.end()
			    && (current->second.lower < old_interval.lower
			        || current->second.upper > old_interval.upper))
				next.intervals.erase(current);
		}
		for (const auto& [sequence, old_interval]: previous.length_intervals)
		{
			const auto current = next.length_intervals.find(sequence);
			if (current != next.length_intervals.end()
			    && (current->second.lower < old_interval.lower
			        || current->second.upper > old_interval.upper))
				next.length_intervals.erase(current);
		}
		for (const auto& [sequence, old_minimum]: previous.minimum_lengths)
		{
			const auto current = next.minimum_lengths.find(sequence);
			if (current != next.minimum_lengths.end() && current->second < old_minimum)
				next.minimum_lengths.erase(current);
		}
		ReduceFacts(next);
		return next;
	}

	void Prover::MergeGotoEdge(const Stmt& jump, const Facts& facts)
	{
		const auto resolved = m_model->jump_targets.find(&jump);
		if (resolved == m_model->jump_targets.end() || !resolved->second)
			return;
		const Stmt* label     = resolved->second;
		auto [edge, inserted] = m_goto_edges.emplace(label, facts);
		if (inserted)
		{
			m_goto_edges_changed = true;
			return;
		}
		constexpr std::size_t widening_delay = 8;
		Facts                 merged =
            jump.span.begin.offset >= label->span.begin.offset && m_goto_iteration >= widening_delay
								? WidenFacts(edge->second, facts)
								: JoinFacts(edge->second, facts);
		if (!FactsEqual(edge->second, merged))
		{
			edge->second         = std::move(merged);
			m_goto_edges_changed = true;
		}
	}

	Prover::ResultFlow Prover::InferResultFlow(
		const Stmt&                statement,
		const Facts&               input,
		const std::vector<TermId>& result_bound_candidates
	) const
	{
		auto merge_result = [](ResultFlow& destination, const ResultFlow& source)
		{
			if (!source.has_result)
				return;
			if (!destination.has_result)
			{
				destination.result              = source.result;
				destination.result_upper_bounds = source.result_upper_bounds;
				destination.has_result          = true;
				return;
			}
			destination.result = JoinIntervals(destination.result, source.result);
			for (auto bound = destination.result_upper_bounds.begin();
			     bound != destination.result_upper_bounds.end();)
			{
				if (std::find(
						source.result_upper_bounds.begin(),
						source.result_upper_bounds.end(),
						*bound
					)
				    == source.result_upper_bounds.end())
					bound = destination.result_upper_bounds.erase(bound);
				else
					++bound;
			}
		};

		ResultFlow flow;
		flow.facts = input;
		switch (statement.kind)
		{
			case Stmt::Kind::Block:
				{
					std::vector<const void*> locals;
					for (const auto& child: statement.statements)
					{
						if (!flow.falls_through)
							break;
						ResultFlow child_flow =
							InferResultFlow(*child, flow.facts, result_bound_candidates);
						merge_result(flow, child_flow);
						flow.summary_supported =
							flow.summary_supported && child_flow.summary_supported;
						flow.falls_through = child_flow.falls_through;
						if (child_flow.falls_through)
							flow.facts = std::move(child_flow.facts);
						if (child->kind == Stmt::Kind::Variable)
							locals.push_back(child.get());
					}
					if (flow.falls_through)
						ForgetAssigned(flow.facts, locals.data(), locals.size());
					return flow;
				}
			case Stmt::Kind::Variable:
				{
					const auto   type     = m_model->statement_types.find(&statement);
					const TermId variable = type == m_model->statement_types.end()
					                          ? 0
					                          : SymbolTerm(&statement, type->second);
					if (statement.array_extent)
					{
						const Interval extent = Evaluate(*statement.array_extent, flow.facts);
						flow.facts.length_intervals[variable] = extent;
						const TermId extent_term              = TermFor(*statement.array_extent);
						if (extent_term != 0)
							flow.facts.length_sources[variable] = extent_term;
					}
					if (statement.expression)
					{
						InferredResult inferred_value;
						if (statement.expression->kind == Expr::Kind::Call)
							inferred_value = InferCallResult(*statement.expression, flow.facts);
						const Interval value = inferred_value.interval.known
						                         ? inferred_value.interval
						                         : Evaluate(*statement.expression, flow.facts);
						EffectSummary  effect_summary;
						CollectExpressionEffects(
							statement.expression.get(),
							*m_model,
							effect_summary
						);
						std::vector<const void*> written;
						effect_summary.AppendWrittenPlaces(written);
						ForgetAssigned(flow.facts, written.data(), written.size());
						flow.facts.intervals[variable] = value;
						if (value.known && value.lower > 0)
							flow.facts.nonzero.push_back(variable);
						const TermId source_term = TermFor(*statement.expression);
						if (source_term != 0)
						{
							flow.facts.less_equal.emplace_back(variable, source_term);
							flow.facts.less_equal.emplace_back(source_term, variable);
						}
						for (TermId upper_bound: inferred_value.upper_bounds)
							flow.facts.less_equal.emplace_back(variable, upper_bound);
						ReduceFacts(flow.facts);
					}
					else if (type != m_model->statement_types.end())
						flow.facts.intervals[variable] = DeclaredInterval(type->second);
					return flow;
				}
			case Stmt::Kind::Expression:
				{
					EffectSummary effect_summary;
					CollectExpressionEffects(statement.expression.get(), *m_model, effect_summary);
					std::vector<const void*> written;
					effect_summary.AppendWrittenPlaces(written);
					ForgetAssigned(flow.facts, written.data(), written.size());
					return flow;
				}
			case Stmt::Kind::Assignment:
				{
					InferredResult inferred_right;
					if (statement.expression && statement.expression->kind == Expr::Kind::Call)
						inferred_right = InferCallResult(*statement.expression, flow.facts);
					Interval right = Interval::Unknown();
					if (statement.expression)
						right = inferred_right.interval.known
						          ? inferred_right.interval
						          : Evaluate(*statement.expression, flow.facts);
					EffectSummary effect_summary;
					CollectExpressionEffects(statement.expression.get(), *m_model, effect_summary);
					CollectExpressionEffects(statement.condition.get(), *m_model, effect_summary);
					std::vector<const void*> written;
					effect_summary.AppendWrittenPlaces(written);
					ForgetAssigned(flow.facts, written.data(), written.size());
					if (!statement.condition || statement.condition->kind != Expr::Kind::Name)
						return flow;

					const ExpressionInfo* target_info = m_model->Get(statement.condition.get());
					const void*  target_symbol        = target_info ? target_info->symbol : nullptr;
					const TermId target_term          = TermFor(*statement.condition);
					Interval     value                = right;
					if (statement.operation != "=")
					{
						const Interval left = Evaluate(*statement.condition, input);
						value               = Interval::Unknown();
						if (left.known && right.known)
						{
							const std::string operation =
								statement.operation.substr(0, statement.operation.size() - 1);
							if (operation == "+"
							    && left.upper
							           <= std::numeric_limits<std::uint64_t>::max() - right.upper)
								value = Interval{
									true,
									left.lower + right.lower,
									left.upper + right.upper
								};
							else if (operation == "-" && left.lower >= right.upper)
								value = Interval{
									true,
									left.lower - right.upper,
									left.upper - right.lower
								};
							else if (operation == "*"
							         && (right.upper == 0
							             || left.upper <= std::numeric_limits<std::uint64_t>::max()
							                                  / right.upper))
								value = Interval{
									true,
									left.lower * right.lower,
									left.upper * right.upper
								};
							else if (operation == "/" && right.lower > 0)
								value = Interval{
									true,
									left.lower / right.upper,
									left.upper / right.lower
								};
							else if (operation == "%" && right.lower > 0)
								value = Interval{true, 0, right.upper - 1};
							else if (operation == "&")
								value = Interval{true, 0, std::min(left.upper, right.upper)};
						}
					}
					const void* assigned[]{target_symbol};
					ForgetAssigned(flow.facts, assigned, 1);
					flow.facts.intervals[target_term] = value;
					if (value.known && value.lower > 0)
						flow.facts.nonzero.push_back(target_term);
					if (statement.operation == "=" && statement.expression)
					{
						const TermId source_term = TermFor(*statement.expression);
						if (source_term != 0 && !TermDependsOn(source_term, target_symbol))
						{
							flow.facts.less_equal.emplace_back(target_term, source_term);
							flow.facts.less_equal.emplace_back(source_term, target_term);
						}
						for (TermId upper_bound: inferred_right.upper_bounds)
							if (!TermDependsOn(upper_bound, target_symbol))
								flow.facts.less_equal.emplace_back(target_term, upper_bound);
					}
					ReduceFacts(flow.facts);
					return flow;
				}
			case Stmt::Kind::Return:
				{
					InferredResult nested_result;
					if (statement.expression && statement.expression->kind == Expr::Kind::Call)
						nested_result = InferCallResult(*statement.expression, flow.facts);
					flow.result = Interval::Unknown();
					if (statement.expression)
						flow.result = nested_result.interval.known
						                ? nested_result.interval
						                : Evaluate(*statement.expression, flow.facts);
					flow.has_result    = statement.expression != nullptr;
					flow.falls_through = false;
					if (statement.expression)
					{
						const TermId result_term = TermFor(*statement.expression);
						for (TermId candidate: result_bound_candidates)
						{
							const Interval candidate_value = EvaluateTerm(candidate, flow.facts);
							bool proven = ProvesTermLessEqual(result_term, candidate, flow.facts)
							           || (flow.result.known && candidate_value.known
							               && flow.result.upper <= candidate_value.lower);
							for (TermId upper_bound: nested_result.upper_bounds)
								proven = proven
								      || ProvesTermLessEqual(upper_bound, candidate, flow.facts);
							if (proven)
								flow.result_upper_bounds.push_back(candidate);
						}
					}
					return flow;
				}
			case Stmt::Kind::If:
				{
					const Interval condition = Evaluate(*statement.condition, flow.facts);
					EffectSummary  effect_summary;
					CollectExpressionEffects(statement.condition.get(), *m_model, effect_summary);
					std::vector<const void*> written;
					effect_summary.AppendWrittenPlaces(written);
					ForgetAssigned(flow.facts, written.data(), written.size());

					auto infer_branch = [&](const Stmt* branch, bool truth)
					{
						Facts branch_facts = flow.facts;
						if (truth)
							RefineTrue(*statement.condition, branch_facts);
						else
							RefineFalse(*statement.condition, branch_facts);
						if (branch)
							return InferResultFlow(*branch, branch_facts, result_bound_candidates);
						ResultFlow passthrough;
						passthrough.facts = std::move(branch_facts);
						return passthrough;
					};
					if (condition.known && condition.lower == condition.upper)
						return infer_branch(
							condition.lower != 0 ? statement.then_branch.get()
												 : statement.else_branch.get(),
							condition.lower != 0
						);

					ResultFlow then_flow = infer_branch(statement.then_branch.get(), true);
					ResultFlow else_flow = infer_branch(statement.else_branch.get(), false);
					ResultFlow combined;
					combined.summary_supported =
						then_flow.summary_supported && else_flow.summary_supported;
					merge_result(combined, then_flow);
					merge_result(combined, else_flow);
					combined.falls_through = then_flow.falls_through || else_flow.falls_through;
					if (then_flow.falls_through && else_flow.falls_through)
						combined.facts = JoinFacts(std::move(then_flow.facts), else_flow.facts);
					else if (then_flow.falls_through)
						combined.facts = std::move(then_flow.facts);
					else if (else_flow.falls_through)
						combined.facts = std::move(else_flow.facts);
					return combined;
				}
			case Stmt::Kind::Match:
				{
					ResultFlow combined;
					combined.falls_through = !statement.exhaustive;
					if (combined.falls_through)
						combined.facts = flow.facts;
					for (const auto& arm: statement.arms)
					{
						ResultFlow arm_flow =
							InferResultFlow(*arm, flow.facts, result_bound_candidates);
						combined.summary_supported =
							combined.summary_supported && arm_flow.summary_supported;
						merge_result(combined, arm_flow);
						if (!arm_flow.falls_through)
							continue;
						if (!combined.falls_through)
						{
							combined.falls_through = true;
							combined.facts         = std::move(arm_flow.facts);
						}
						else
							combined.facts = JoinFacts(std::move(combined.facts), arm_flow.facts);
					}
					return combined;
				}
			case Stmt::Kind::Wrapping:
				return statement.then_branch ? InferResultFlow(
												   *statement.then_branch,
												   flow.facts,
												   result_bound_candidates
											   )
				                             : flow;
			case Stmt::Kind::Label: return flow;
			case Stmt::Kind::While:
			case Stmt::Kind::RangeFor:
			case Stmt::Kind::CFor:
			case Stmt::Kind::Break:
			case Stmt::Kind::Continue:
			case Stmt::Kind::Goto: flow.summary_supported = false; return flow;
		}
		flow.summary_supported = false;
		return flow;
	}

	Prover::Facts Prover::BindCallFacts(
		const FunctionDecl& callee,
		const Expr&         call,
		const Facts&        caller_facts
	) const
	{
		Facts      bound;
		const auto function = m_model->functions.find(callee.name);
		if (function == m_model->functions.end() || function->second.declaration != &callee
		    || function->second.parameters.size() != call.arguments.size())
			return bound;

		std::vector<TermId> actual_terms;
		std::vector<TermId> formal_terms;
		actual_terms.reserve(call.arguments.size());
		formal_terms.reserve(call.arguments.size());
		for (std::size_t index = 0; index < call.arguments.size(); ++index)
		{
			const ParameterSymbol& parameter   = function->second.parameters[index];
			const Expr&            actual      = *call.arguments[index];
			const TermId           actual_term = TermFor(actual);
			const TermId           formal_term = SymbolTerm(parameter.symbol, parameter.type);
			actual_terms.push_back(actual_term);
			formal_terms.push_back(formal_term);

			Interval value = Evaluate(actual, caller_facts);
			if (!value.known)
				value = DeclaredInterval(parameter.type);
			if (value.known)
				bound.intervals[formal_term] = value;
			if (IsKnownNonzero(actual, caller_facts))
				bound.nonzero.push_back(formal_term);

			if (parameter.type.kind != Type::Kind::Slice
			    && parameter.type.kind != Type::Kind::Array)
				continue;
			const ExpressionInfo* actual_info = m_model->Get(&actual);
			if (actual_info && actual_info->type.kind == Type::Kind::Array)
				bound.length_intervals[formal_term] =
					Interval::Exact(actual_info->type.array_length);
			else
			{
				const Interval length = EvaluateLength(actual_term, caller_facts);
				if (length.known)
					bound.length_intervals[formal_term] = length;
			}
			if (const auto minimum = caller_facts.minimum_lengths.find(actual_term);
			    minimum != caller_facts.minimum_lengths.end())
				bound.minimum_lengths[formal_term] = minimum->second;
		}

		for (std::size_t left = 0; left < actual_terms.size(); ++left)
			for (std::size_t right = 0; right < actual_terms.size(); ++right)
			{
				if (left != right
				    && ProvesTermLessEqual(actual_terms[left], actual_terms[right], caller_facts))
					bound.less_equal.emplace_back(formal_terms[left], formal_terms[right]);

				if (actual_terms[left] == 0 || actual_terms[right] == 0)
					continue;
				for (const auto& [bounded_term, sequence_term]: caller_facts.less_than_length)
					if (sequence_term == actual_terms[right]
					    && ProvesTermLessEqual(actual_terms[left], bounded_term, caller_facts))
					{
						bound.less_than_length[formal_terms[left]] = formal_terms[right];
						break;
					}
			}

		for (std::size_t sequence = 0; sequence < actual_terms.size(); ++sequence)
		{
			const auto source = caller_facts.length_sources.find(actual_terms[sequence]);
			if (source == caller_facts.length_sources.end())
				continue;
			for (std::size_t scalar = 0; scalar < actual_terms.size(); ++scalar)
				if (source->second == actual_terms[scalar])
				{
					bound.length_sources[formal_terms[sequence]] = formal_terms[scalar];
					break;
				}
		}
		ReduceFacts(bound);
		return bound;
	}

	Prover::InferredResult Prover::InferCallResult(const Expr& call, const Facts& facts) const
	{
		if (call.kind != Expr::Kind::Call || !call.first || call.first->kind != Expr::Kind::Name)
			return {};
		const FunctionSymbol* function = ResolvedFunctionSymbol(&call, *m_model);
		if (!function || !function->declaration || !function->declaration->body)
			return {};
		const FunctionDecl& declaration = *function->declaration;
		if (declaration.parameters.size() != call.arguments.size()
		    || std::find(m_result_summary_stack.begin(), m_result_summary_stack.end(), &declaration)
		           != m_result_summary_stack.end())
			return {};

		m_result_summary_stack.push_back(&declaration);
		struct PopSummary
		{
			std::vector<const FunctionDecl*>& stack;
			~PopSummary() { stack.pop_back(); }
		} pop{m_result_summary_stack};

		Facts nested = BindCallFacts(declaration, call, facts);
		for (const auto& contract: declaration.contracts)
		{
			if (!ProveCondition(*contract, nested))
				return {};
			RefineTrue(*contract, nested);
		}

		std::vector<TermId> formal_candidates;
		formal_candidates.resize(function->parameters.size());
		EffectSummary effect_summary;
		CollectStatementEffects(declaration.body.get(), *m_model, effect_summary);
		std::vector<const void*> written_parameters;
		effect_summary.AppendWrittenPlaces(written_parameters);
		std::vector<TermId> stable_candidates;
		stable_candidates.reserve(function->parameters.size());
		for (std::size_t index = 0; index < function->parameters.size(); ++index)
		{
			const ParameterSymbol& parameter = function->parameters[index];
			if (parameter.out
			    || std::find(written_parameters.begin(), written_parameters.end(), parameter.symbol)
			           != written_parameters.end())
				continue;
			formal_candidates[index] = SymbolTerm(parameter.symbol, parameter.type);
			stable_candidates.push_back(formal_candidates[index]);
		}

		ResultFlow result = InferResultFlow(*declaration.body, nested, stable_candidates);
		if (!result.summary_supported || !result.has_result || result.falls_through)
			return {};

		InferredResult inferred;
		inferred.interval = result.result;
		EffectSummary call_effects;
		CollectExpressionEffects(&call, *m_model, call_effects);
		std::vector<const void*> written_arguments;
		call_effects.AppendWrittenPlaces(written_arguments);
		for (std::size_t index = 0; index < formal_candidates.size(); ++index)
			if (formal_candidates[index] != 0
			    && std::find(
					   result.result_upper_bounds.begin(),
					   result.result_upper_bounds.end(),
					   formal_candidates[index]
				   ) != result.result_upper_bounds.end())
			{
				const TermId actual             = TermFor(*call.arguments[index]);
				const bool   actual_was_written = std::any_of(
                    written_arguments.begin(),
                    written_arguments.end(),
                    [&](const void* symbol) { return TermDependsOn(actual, symbol); }
                );
				if (actual != 0 && !actual_was_written
				    && std::find(inferred.upper_bounds.begin(), inferred.upper_bounds.end(), actual)
				           == inferred.upper_bounds.end())
					inferred.upper_bounds.push_back(actual);
			}
		return inferred;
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
						if (child->kind == Stmt::Kind::Label)
						{
							const auto incoming = m_goto_edges.find(child.get());
							if (!reachable && incoming == m_goto_edges.end())
								continue;
							if (incoming != m_goto_edges.end())
								facts = reachable ? JoinFacts(std::move(facts), incoming->second)
								                  : incoming->second;
							reachable = true;
						}
						else if (!reachable)
							continue;
						ProveStatement(*child, facts);
						if (Terminates(child.get()))
							reachable = false;
					}
					break;
				}
			case Stmt::Kind::Variable:
				{
					const auto   type     = m_model->statement_types.find(&statement);
					const TermId variable = type == m_model->statement_types.end()
					                          ? 0
					                          : SymbolTerm(&statement, type->second);
					if (statement.array_extent)
					{
						ProveExpression(*statement.array_extent, facts);
						const Interval extent            = Evaluate(*statement.array_extent, facts);
						facts.length_intervals[variable] = extent;
						const TermId extent_term         = TermFor(*statement.array_extent);
						if (extent_term != 0 && facts.intervals.count(extent_term) != 0)
							facts.length_sources[variable] = extent_term;
						if (statement.array_extent->kind == Expr::Kind::Binary
						    && statement.array_extent->text == "+" && statement.array_extent->first
						    && statement.array_extent->second)
						{
							const TermId   base = TermFor(*statement.array_extent->first);
							const Interval addition =
								Evaluate(*statement.array_extent->second, facts);
							if (base != 0 && addition.known && addition.lower > 0)
								facts.less_than_length[base] = variable;
						}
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
						InferredResult inferred_value;
						if (statement.expression->kind == Expr::Kind::Call)
							inferred_value = InferCallResult(*statement.expression, facts);
						const Interval value      = inferred_value.interval.known
						                              ? inferred_value.interval
						                              : Evaluate(*statement.expression, facts);
						facts.intervals[variable] = value;
						if (value.known && value.lower > 0)
							facts.nonzero.push_back(variable);
						const Expr* relation_source = statement.expression.get();
						if (relation_source->kind == Expr::Kind::Call
						    && relation_source->arguments.size() == 1
						    && ProvesConversionPreservesValue(*relation_source, facts))
							relation_source = relation_source->arguments.front().get();
						const TermId source_term = TermFor(*relation_source);
						const auto   relation    = facts.less_than_length.find(source_term);
						if (relation != facts.less_than_length.end())
							facts.less_than_length[variable] = relation->second;
						if (source_term != 0)
						{
							facts.less_equal.emplace_back(variable, source_term);
							facts.less_equal.emplace_back(source_term, variable);
						}
						for (TermId upper_bound: inferred_value.upper_bounds)
							facts.less_equal.emplace_back(variable, upper_bound);
						ReduceFacts(facts);
					}
					else
						facts.intervals.erase(variable);
					break;
				}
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
					const ExpressionInfo* target        = m_model->Get(statement.condition.get());
					const void*           target_symbol = target ? target->symbol : nullptr;
					const TermId          target_term   = TermFor(*statement.condition);
					InferredResult        inferred_right;
					if (statement.operation == "="
					    && statement.expression->kind == Expr::Kind::Call)
						inferred_right = InferCallResult(*statement.expression, facts);
					const Interval right         = inferred_right.interval.known
					                                 ? inferred_right.interval
					                                 : Evaluate(*statement.expression, facts);
					const bool     right_nonzero = IsKnownNonzero(*statement.expression, facts);
					const auto     old           = facts.intervals.find(target_term);
					Interval       next          = Interval::Unknown();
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
					if (next.known && target
					    && (target->type.IsConcreteInteger()
					        || target->type.kind == Type::Kind::Enum)
					    && !FitsPositiveBits(next.upper, PositiveValueBits(target->type)))
						next = Interval::Unknown();
					TermId                                 preserved_length_bound = 0;
					std::vector<std::pair<TermId, TermId>> preserved_relations;
					const TermId assignment_source_term = TermFor(*statement.expression);
					const bool   plain_non_increasing =
						statement.operation == "=" && assignment_source_term != 0
						&& ProvesTermLessEqual(assignment_source_term, target_term, facts);
					const bool augmented_non_increasing =
						statement.operation == "&=" || statement.operation == "/="
						|| statement.operation == "%=" || statement.operation == ">>="
						|| (statement.operation == "-="
					        && (m_wrapping_depth == 0
					            || ProvesLessEqual(
									*statement.expression,
									*statement.condition,
									facts
								)));
					if (target && target->type.IsUnsignedInteger()
					    && (plain_non_increasing || augmented_non_increasing))
					{
						if (const auto relation = facts.less_than_length.find(target_term);
						    relation != facts.less_than_length.end())
							preserved_length_bound = relation->second;
						for (const auto& relation: facts.less_equal)
							if (relation.first == target_term
							    && !TermDependsOn(relation.second, target_symbol))
								preserved_relations.push_back(relation);
					}

					const void* assigned[]{target_symbol};
					ForgetAssigned(facts, assigned, 1);
					if (statement.operation == "=")
					{
						facts.intervals[target_term] = right;
						if (right_nonzero)
							facts.nonzero.push_back(target_term);
						const TermId source_term = TermFor(*statement.expression);
						if (source_term != 0 && !TermDependsOn(source_term, target_symbol))
						{
							facts.less_equal.emplace_back(target_term, source_term);
							facts.less_equal.emplace_back(source_term, target_term);
						}
						for (TermId upper_bound: inferred_right.upper_bounds)
							if (!TermDependsOn(upper_bound, target_symbol))
								facts.less_equal.emplace_back(target_term, upper_bound);
					}
					else if (next.known)
						facts.intervals[target_term] = next;
					if (preserved_length_bound != 0)
						facts.less_than_length[target_term] = preserved_length_bound;
					facts.less_equal.insert(
						facts.less_equal.end(),
						preserved_relations.begin(),
						preserved_relations.end()
					);
					ReduceFacts(facts);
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

					facts = JoinFacts(std::move(then_facts), else_facts);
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
					EffectSummary loop_effects;
					CollectStatementEffects(statement.then_branch.get(), *m_model, loop_effects);
					CollectExpressionEffects(statement.condition.get(), *m_model, loop_effects);
					std::vector<const void*> assigned;
					loop_effects.AppendWrittenPlaces(assigned);
					Facts body_facts = facts;
					ForgetLoopAssigned(
						body_facts,
						assigned.data(),
						assigned.size(),
						statement.then_branch.get(),
						nullptr,
						statement.condition.get()
					);
					if (statement.invariant)
						RefineTrue(*statement.invariant, body_facts);
					// The condition is evaluated at every loop header, not only with
					// first-iteration facts. Check it after loop-assigned values have
					// been forgotten and the invariant has been assumed.
					ProveExpression(*statement.condition, body_facts);
					Facts normal_exit = body_facts;
					RefineFalse(*statement.condition, normal_exit);
					RefineTrue(*statement.condition, body_facts);
					m_loop_contexts.push_back(
						LoopProofContext{statement.invariant.get(), true, {}, {}}
					);
					if (statement.then_branch)
						ProveStatement(*statement.then_branch, body_facts);
					LoopProofContext loop = std::move(m_loop_contexts.back());
					m_loop_contexts.pop_back();
					if (statement.invariant && !Terminates(statement.then_branch.get())
					    && !ProveCondition(*statement.invariant, body_facts))
						Obligation(
							statement.invariant->span,
							"cannot establish loop invariant on the back edge"
						);
					facts = std::move(normal_exit);
					if (loop.break_exit)
						facts = JoinFacts(std::move(facts), *loop.break_exit);
					break;
				}
			case Stmt::Kind::RangeFor:
				{
					ProveExpression(*statement.expression, facts);
					EffectSummary loop_effects;
					CollectStatementEffects(statement.then_branch.get(), *m_model, loop_effects);
					std::vector<const void*> assigned;
					loop_effects.AppendWrittenPlaces(assigned);
					Facts body_facts = facts;
					ForgetAssigned(body_facts, assigned.data(), assigned.size());
					const auto info = m_model->Get(statement.expression.get());
					if (info && info->type.element && info->type.element->IsUnsignedInteger()
					    && info->type.element->bit_width <= 64)
						body_facts.intervals[SymbolTerm(&statement, *info->type.element)] =
							Interval{true, 0, IntegerMaximum(*info->type.element)};
					m_loop_contexts.push_back(LoopProofContext{});
					if (statement.then_branch)
						ProveStatement(*statement.then_branch, body_facts);
					LoopProofContext loop = std::move(m_loop_contexts.back());
					m_loop_contexts.pop_back();
					ForgetAssigned(facts, assigned.data(), assigned.size());
					if (loop.break_exit)
						facts = JoinFacts(std::move(facts), *loop.break_exit);
					break;
				}
			case Stmt::Kind::CFor:
				{
					if (statement.initializer)
						ProveStatement(*statement.initializer, facts);
					if (statement.condition)
						DiagnoseImpossibleConditionTerms(*statement.condition, facts);
					if (statement.invariant && !ProveCondition(*statement.invariant, facts))
						Obligation(
							statement.invariant->span,
							"cannot establish loop invariant before the first iteration"
						);

					EffectSummary loop_effects;
					CollectStatementEffects(statement.then_branch.get(), *m_model, loop_effects);
					CollectStatementEffects(statement.iteration.get(), *m_model, loop_effects);
					CollectExpressionEffects(statement.condition.get(), *m_model, loop_effects);
					std::vector<const void*> assigned;
					loop_effects.AppendWrittenPlaces(assigned);
					Facts header_facts = facts;
					ForgetLoopAssigned(
						header_facts,
						assigned.data(),
						assigned.size(),
						statement.then_branch.get(),
						statement.iteration.get(),
						statement.condition.get()
					);
					if (statement.invariant)
						RefineTrue(*statement.invariant, header_facts);
					if (statement.condition)
					{
						ProveExpression(*statement.condition, header_facts);
					}
					std::optional<Facts> normal_exit;
					if (statement.condition)
					{
						normal_exit = header_facts;
						RefineFalse(*statement.condition, *normal_exit);
						RefineTrue(*statement.condition, header_facts);
					}

					Facts body_facts = header_facts;
					m_loop_contexts.push_back(
						LoopProofContext{statement.invariant.get(), false, {}, {}}
					);
					if (statement.then_branch)
						ProveStatement(*statement.then_branch, body_facts);
					LoopProofContext loop = std::move(m_loop_contexts.back());
					m_loop_contexts.pop_back();

					std::optional<Facts> iteration_facts;
					if (!Terminates(statement.then_branch.get()))
						iteration_facts = body_facts;
					if (loop.continue_back_edge)
						MergeEdgeFacts(iteration_facts, *loop.continue_back_edge);
					if (iteration_facts)
					{
						if (statement.iteration)
							ProveStatement(*statement.iteration, *iteration_facts);
						if (statement.invariant
						    && !ProveCondition(*statement.invariant, *iteration_facts))
							Obligation(
								statement.invariant->span,
								"cannot establish loop invariant on the back edge"
							);
					}

					if (loop.break_exit)
						MergeEdgeFacts(normal_exit, *loop.break_exit);
					facts = normal_exit ? std::move(*normal_exit) : Facts{};
					if (statement.initializer
					    && statement.initializer->kind == Stmt::Kind::Variable)
					{
						const void* local[]{statement.initializer.get()};
						ForgetAssigned(facts, local, 1);
					}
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
							const TermId subject = TermFor(*statement.expression);
							if (subject != 0)
							{
								if (pattern.kind == Expr::Kind::Range && pattern.first
								    && pattern.second)
								{
									Interval first = Evaluate(*pattern.first, arm_facts);
									Interval last  = Evaluate(*pattern.second, arm_facts);
									if (first.known && last.known && first.lower == first.upper
									    && last.lower == last.upper)
										arm_facts.intervals[subject] = Interval{
											true,
											first.lower,
											pattern.text == ".." ? last.lower - 1 : last.lower
										};
								}
								else
								{
									Interval exact = Evaluate(pattern, arm_facts);
									if (exact.known && exact.lower == exact.upper)
										arm_facts.intervals[subject] = exact;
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
			case Stmt::Kind::Break:
				if (!m_loop_contexts.empty())
					MergeEdgeFacts(m_loop_contexts.back().break_exit, facts);
				break;
			case Stmt::Kind::Continue:
				if (!m_loop_contexts.empty())
				{
					LoopProofContext& loop = m_loop_contexts.back();
					if (loop.check_on_continue && loop.invariant
					    && !ProveCondition(*loop.invariant, facts))
						Obligation(
							statement.span,
							"cannot establish loop invariant on `continue` edge"
						);
					MergeEdgeFacts(loop.continue_back_edge, facts);
				}
				break;
			case Stmt::Kind::Goto: MergeGotoEdge(statement, facts); break;
			case Stmt::Kind::Label: break;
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
			const Interval left          = Evaluate(*condition.first, facts);
			const Interval right         = Evaluate(*condition.second, facts);
			const TermId   left_term     = TermFor(*condition.first);
			const TermId   right_term    = TermFor(*condition.second);
			const bool     left_le_right = ProvesTermLessEqual(left_term, right_term, facts);
			const bool     right_le_left = ProvesTermLessEqual(right_term, left_term, facts);
			auto           describe      = [](const Interval& interval)
			{
				if (!interval.known)
					return std::string("unknown");
				if (interval.lower == interval.upper)
					return std::string("exactly ") + std::to_string(interval.lower);
				return std::to_string(interval.lower) + ".." + std::to_string(interval.upper);
			};
			if (condition.text == ">" && left_le_right)
				detail = "reaching facts prove the left operand is less than or equal to the "
						 "right operand; therefore `>` cannot be true";
			else if (condition.text == "<" && right_le_left)
				detail = "reaching facts prove the right operand is less than or equal to the "
						 "left operand; therefore `<` cannot be true";
			else if (condition.text == "!=" && left_le_right && right_le_left)
				detail = "reaching facts prove both operands are equal; therefore `!=` cannot be "
						 "true";
			else if (left.known && right.known)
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
			const Interval left_value   = Evaluate(*expression.first, facts);
			Facts          bypass_facts = facts;
			Facts          right_facts  = facts;
			if (expression.text == "&&")
			{
				RefineFalse(*expression.first, bypass_facts);
				RefineTrue(*expression.first, right_facts);
			}
			else
			{
				RefineTrue(*expression.first, bypass_facts);
				RefineFalse(*expression.first, right_facts);
			}
			const bool exact = left_value.known && left_value.lower == left_value.upper;
			const bool evaluates_right =
				expression.text == "&&" ? left_value.lower != 0 : left_value.lower == 0;
			if (exact && !evaluates_right)
			{
				facts = std::move(bypass_facts);
				return;
			}
			ProveExpression(*expression.second, right_facts);
			if (exact)
				facts = evaluates_right ? std::move(right_facts) : std::move(bypass_facts);
			else
				facts = JoinFacts(std::move(bypass_facts), right_facts);
			return;
		}
		if (expression.kind == Expr::Kind::Conditional && expression.first && expression.second
		    && expression.third)
		{
			DiagnoseImpossibleConditionTerms(*expression.first, facts);
			ProveExpression(*expression.first, facts);
			const Interval condition_value = Evaluate(*expression.first, facts);
			if (condition_value.known && condition_value.lower == condition_value.upper)
			{
				Facts       selected_facts = facts;
				const Expr* selected       = nullptr;
				if (condition_value.lower != 0)
				{
					RefineTrue(*expression.first, selected_facts);
					selected = expression.second.get();
				}
				else
				{
					RefineFalse(*expression.first, selected_facts);
					selected = expression.third.get();
				}
				ProveExpression(*selected, selected_facts);
				facts = std::move(selected_facts);
				return;
			}
			Facts then_facts = facts;
			RefineTrue(*expression.first, then_facts);
			ProveExpression(*expression.second, then_facts);
			Facts else_facts = facts;
			RefineFalse(*expression.first, else_facts);
			ProveExpression(*expression.third, else_facts);
			facts = JoinFacts(std::move(then_facts), else_facts);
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
			const FunctionSymbol* function = ResolvedFunctionSymbol(&expression, *m_model);
			if (function && function->declaration)
			{
				Facts call_facts = BindCallFacts(*function->declaration, expression, facts);
				for (const auto& contract: function->declaration->contracts)
				{
					if (!ProveCondition(*contract, call_facts))
						Obligation(
							expression.span,
							"cannot establish contract for call to `" + function->name + "`",
							"required expression begins at line "
								+ std::to_string(contract->span.begin.line)
						);
					RefineTrue(*contract, call_facts);
				}
				EffectSummary call_effects;
				CollectExpressionEffects(&expression, *m_model, call_effects, false);
				std::vector<const void*> written_arguments;
				call_effects.AppendWrittenPlaces(written_arguments);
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

		return ProvesTermLessEqual(TermFor(left), TermFor(right), facts);
	}

	Interval Prover::EvaluateTerm(TermId term, const Facts& facts) const
	{
		if (term == 0 || term >= m_terms.size())
			return Interval::Unknown();
		const ProofTerm& node       = m_terms[term];
		auto             fit_domain = [&](Interval value)
		{
			if (!value.known || node.operation == TermOperation::Constant)
				return value;
			const Interval domain = TaggedDeclaredInterval(node.type_tag);
			return domain.known && value.upper > domain.upper ? Interval::Unknown() : value;
		};

		if (node.operation == TermOperation::Length)
		{
			Interval value = EvaluateLength(node.left, facts);
			if (const auto found = facts.intervals.find(term); found != facts.intervals.end())
				value = IntersectIntervals(value, found->second);
			return fit_domain(value);
		}
		if (const auto found = facts.intervals.find(term);
		    found != facts.intervals.end() && found->second.known)
			return fit_domain(found->second);
		if (node.operation == TermOperation::Constant)
			return Interval::Exact(node.value);
		if (node.operation == TermOperation::Symbol)
			return TaggedDeclaredInterval(node.type_tag);
		if (node.operation == TermOperation::Convert)
			return fit_domain(EvaluateTerm(node.left, facts));
		if (node.left == 0 || node.right == 0)
			return Interval::Unknown();

		const Interval left  = EvaluateTerm(node.left, facts);
		const Interval right = EvaluateTerm(node.right, facts);
		if (!left.known || !right.known)
			return Interval::Unknown();
		switch (node.operation)
		{
			case TermOperation::Add:
				if (left.upper > std::numeric_limits<std::uint64_t>::max() - right.upper)
					return Interval::Unknown();
				return fit_domain(
					Interval{true, left.lower + right.lower, left.upper + right.upper}
				);
			case TermOperation::Subtract:
				return fit_domain(NonnegativeDifferenceInterval(
					left,
					right,
					TaggedIsUnsignedInteger(node.type_tag)
						&& ProvesTermLessEqual(node.right, node.left, facts)
				));
			case TermOperation::Multiply:
				if (right.upper != 0
				    && left.upper > std::numeric_limits<std::uint64_t>::max() / right.upper)
					return Interval::Unknown();
				return fit_domain(
					Interval{true, left.lower * right.lower, left.upper * right.upper}
				);
			case TermOperation::Divide:
				return right.lower == 0
				         ? Interval::Unknown()
				         : fit_domain(
							   Interval{true, left.lower / right.upper, left.upper / right.lower}
						   );
			case TermOperation::Remainder:
				return right.lower == 0 ? Interval::Unknown()
				                        : fit_domain(Interval{true, 0, right.upper - 1});
			case TermOperation::BitAnd:
				return fit_domain(Interval{true, 0, std::min(left.upper, right.upper)});
			case TermOperation::ShiftRight:
				return right.upper >= 64 ? Interval::Unknown()
				                         : fit_domain(Interval{true, 0, left.upper >> right.lower});
			case TermOperation::ShiftLeft:
				if (right.upper >= 64
				    || left.upper > (std::numeric_limits<std::uint64_t>::max() >> right.upper))
					return Interval::Unknown();
				return fit_domain(
					Interval{true, left.lower << right.lower, left.upper << right.upper}
				);
			default: return Interval::Unknown();
		}
	}

	bool Prover::ProvesTermLessEqual(TermId left, TermId right, const Facts& facts) const
	{
		if (left == 0 || right == 0)
			return false;

		struct AffineTerm
		{
			TermId        base   = 0;
			int           sign   = 0;
			std::uint64_t offset = 0;
		};
		auto wrapping_operation_is_exact = [&](const ProofTerm& node)
		{
			if (!node.is_wrapping)
				return true;
			const Interval left_value  = EvaluateTerm(node.left, facts);
			const Interval right_value = EvaluateTerm(node.right, facts);
			if (!left_value.known || !right_value.known)
				return false;
			if (node.operation == TermOperation::Subtract)
				return left_value.lower >= right_value.upper;
			if (node.operation != TermOperation::Add)
				return false;
			const Interval domain = TaggedDeclaredInterval(node.type_tag);
			return domain.known && right_value.upper <= domain.upper
			    && left_value.upper <= domain.upper - right_value.upper;
		};
		auto split_offset = [&](TermId term)
		{
			AffineTerm result{term, 0, 0};
			if (term >= m_terms.size())
				return result;
			const ProofTerm& node = m_terms[term];
			if (!wrapping_operation_is_exact(node)
			    || (node.operation != TermOperation::Add
			        && node.operation != TermOperation::Subtract)
			    || node.right == 0 || node.right >= m_terms.size()
			    || m_terms[node.right].operation != TermOperation::Constant)
				return result;
			result.base   = node.left;
			result.offset = m_terms[node.right].value;
			result.sign   = result.offset == 0 ? 0 : node.operation == TermOperation::Add ? 1 : -1;
			return result;
		};
		auto same_base_less_equal = [&](TermId candidate_left, TermId candidate_right)
		{
			const AffineTerm lhs = split_offset(candidate_left);
			const AffineTerm rhs = split_offset(candidate_right);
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

		std::vector<TermId> pending{left};
		std::vector<TermId> visited;
		while (!pending.empty())
		{
			const TermId current = pending.back();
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
		if (expression.kind != Expr::Kind::Call || !expression.first
		    || expression.first->kind != Expr::Kind::Name || expression.arguments.size() != 1)
			return false;
		const std::string& target_name = expression.first->text;
		if (!IsIntegerTypeName(target_name) && target_name != "bool"
		    && m_model->enums.count(target_name) == 0)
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
		const TermId term = TermFor(expression);
		return term != 0
		    && std::find(facts.nonzero.begin(), facts.nonzero.end(), term) != facts.nonzero.end();
	}

	Interval Prover::Evaluate(const Expr& expression, const Facts& facts) const
	{
		const ExpressionInfo* info            = m_model->Get(&expression);
		auto                  declared_domain = [&]() -> Interval
		{ return info ? DeclaredInterval(info->type) : Interval::Unknown(); };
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
		const TermId expression_term = TermFor(expression);
		if (expression.kind == Expr::Kind::Member && expression.text == "len" && expression.first)
		{
			Interval result = EvaluateLength(TermFor(*expression.first), facts);
			if (expression_term != 0)
				if (const auto found = facts.intervals.find(expression_term);
				    found != facts.intervals.end())
					result = IntersectIntervals(result, found->second);
			if (info)
				result = IntersectIntervals(result, info->interval);
			return fit_declared_width(result);
		}
		if (expression_term != 0)
		{
			const auto found = facts.intervals.find(expression_term);
			if (found != facts.intervals.end() && found->second.known)
				return fit_declared_width(found->second);
		}
		if (expression.kind == Expr::Kind::Call && expression.first
		    && expression.first->kind == Expr::Kind::Name)
		{
			const InferredResult inferred = InferCallResult(expression, facts);
			if (inferred.interval.known)
				return fit_declared_width(inferred.interval);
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
		const Interval left                  = Evaluate(*expression.first, facts);
		const Interval right                 = Evaluate(*expression.second, facts);
		const TermId   left_term             = TermFor(*expression.first);
		const TermId   right_term            = TermFor(*expression.second);
		const bool     left_less_equal_right = ProvesTermLessEqual(left_term, right_term, facts);
		const bool     right_less_equal_left = ProvesTermLessEqual(right_term, left_term, facts);
		if (expression.text == "<" && right_less_equal_left)
			return Interval::Exact(0);
		if (expression.text == "<=" && left_less_equal_right)
			return Interval::Exact(1);
		if (expression.text == ">" && left_less_equal_right)
			return Interval::Exact(0);
		if (expression.text == ">=" && right_less_equal_left)
			return Interval::Exact(1);
		if (expression.text == "==" && left_less_equal_right && right_less_equal_left)
			return Interval::Exact(1);
		if (expression.text == "!=" && left_less_equal_right && right_less_equal_left)
			return Interval::Exact(0);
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
			return fit_declared_width(NonnegativeDifferenceInterval(
				left,
				right,
				info && info->type.IsUnsignedInteger() && right_less_equal_left
			));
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
			if (right_less_equal_left)
				return Interval::Exact(0);
			if (left.upper < right.lower)
				return Interval::Exact(1);
			if (left.lower >= right.upper)
				return Interval::Exact(0);
		}
		if (expression.text == "<=")
		{
			if (left_less_equal_right)
				return Interval::Exact(1);
			if (left.upper <= right.lower)
				return Interval::Exact(1);
			if (left.lower > right.upper)
				return Interval::Exact(0);
		}
		if (expression.text == ">")
		{
			if (left_less_equal_right)
				return Interval::Exact(0);
			if (left.lower > right.upper)
				return Interval::Exact(1);
			if (left.upper <= right.lower)
				return Interval::Exact(0);
		}
		if (expression.text == ">=")
		{
			if (right_less_equal_left)
				return Interval::Exact(1);
			if (left.lower >= right.upper)
				return Interval::Exact(1);
			if (left.upper < right.lower)
				return Interval::Exact(0);
		}
		if (expression.text == "==")
		{
			if (left_less_equal_right && right_less_equal_left)
				return Interval::Exact(1);
			if (left.lower == left.upper && right.lower == right.upper && left.lower == right.lower)
				return Interval::Exact(1);
			if (left.upper < right.lower || right.upper < left.lower)
				return Interval::Exact(0);
		}
		if (expression.text == "!=")
		{
			if (left_less_equal_right && right_less_equal_left)
				return Interval::Exact(0);
			if (left.upper < right.lower || right.upper < left.lower)
				return Interval::Exact(1);
			if (left.lower == left.upper && right.lower == right.upper && left.lower == right.lower)
				return Interval::Exact(0);
		}
		return declared_domain();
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
		if (TermFor(*left) == 0 && TermFor(*right) != 0)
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

		const Interval right_value       = Evaluate(*right, facts);
		const TermId   refined_term      = TermFor(*left);
		const TermId   right_term        = TermFor(*right);
		auto           record_less_equal = [&](TermId relation_left, TermId relation_right)
		{
			if (relation_left == 0 || relation_right == 0)
				return;
			const std::pair<TermId, TermId> relation{relation_left, relation_right};
			if (std::find(facts.less_equal.begin(), facts.less_equal.end(), relation)
			    == facts.less_equal.end())
				facts.less_equal.push_back(relation);
		};
		if (operation == "<" || operation == "<=")
			record_less_equal(refined_term, right_term);
		else if (operation == ">" || operation == ">=")
			record_less_equal(right_term, refined_term);
		else if (operation == "==")
		{
			record_less_equal(refined_term, right_term);
			record_less_equal(right_term, refined_term);
		}
		if (refined_term != 0 && right_value.known && right_value.lower == 0
		    && right_value.upper == 0)
		{
			const auto known = std::find(facts.nonzero.begin(), facts.nonzero.end(), refined_term);
			if ((operation == "!=" || operation == "<" || operation == ">")
			    && known == facts.nonzero.end())
				facts.nonzero.push_back(refined_term);
			else if (operation == "==" && known != facts.nonzero.end())
				facts.nonzero.erase(known);
		}
		if (refined_term != 0 && right_value.known)
		{
			Interval*             value     = nullptr;
			const ExpressionInfo* left_info = m_model->Get(left);
			auto                  existing  = facts.intervals.find(refined_term);
			if (existing != facts.intervals.end() && existing->second.known)
				value = &existing->second;
			else if (left_info && left_info->type.IsUnsignedInteger())
			{
				if (left_info->type.bit_width <= 64)
					value = &facts.intervals
					             .insert_or_assign(
									 refined_term,
									 Interval{true, 0, IntegerMaximum(left_info->type)}
								 )
					             .first->second;
				else if (operation == "<" || operation == "<=" || operation == "==")
					value =
						&facts.intervals
							 .insert_or_assign(refined_term, Interval{true, 0, right_value.upper})
							 .first->second;
			}
			else if (left_info && left_info->type.IsConcreteInteger() && left_info->type.is_signed)
			{
				if (operation == "==" && right_value.lower == right_value.upper)
					value = &facts.intervals
					             .insert_or_assign(refined_term, Interval::Exact(right_value.lower))
					             .first->second;
				else if ((operation == ">" || operation == ">=") && left_info->type.bit_width <= 64)
					value = &facts.intervals
					             .insert_or_assign(
									 refined_term,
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

		auto length_term = [&](const Expr& expression) -> TermId
		{
			const Expr* value = &expression;
			if (value->kind == Expr::Kind::Call && value->arguments.size() == 1
			    && ProvesConversionPreservesValue(*value, facts))
				value = value->arguments.front().get();
			if (value->kind != Expr::Kind::Member || value->text != "len" || !value->first)
				return 0;
			return TermFor(*value->first);
		};
		const TermId   right_length = length_term(*right);
		const TermId   left_term    = TermFor(*left);
		const Interval left_value   = Evaluate(*left, facts);
		// A symbolic relation involving arithmetic is useful only when the
		// arithmetic itself cannot wrap under the current facts.
		if (left_term != 0 && right_length != 0 && operation == "<" && left_value.known)
			facts.less_than_length[left_term] = right_length;

		if (right_length != 0 && left_value.known && (operation == "<" || operation == "<="))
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

		const TermId left_length = length_term(*left);
		if (left_length != 0 && right_value.known)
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
		ReduceFacts(facts);
	}

	void Prover::ForgetAssigned(
		Facts&             facts,
		const void* const* symbols,
		std::size_t        symbol_count
	) const
	{
		auto depends_on = [&](TermId term)
		{
			for (std::size_t index = 0; index < symbol_count; ++index)
				if (TermDependsOn(term, symbols[index]))
					return true;
			return false;
		};

		for (auto interval = facts.intervals.begin(); interval != facts.intervals.end();)
		{
			if (depends_on(interval->first))
				interval = facts.intervals.erase(interval);
			else
				++interval;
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

	void Prover::ForgetLoopAssigned(
		Facts&             facts,
		const void* const* symbols,
		std::size_t        symbol_count,
		const Stmt*        body,
		const Stmt*        iteration,
		const Expr*        condition
	) const
	{
		struct PreservedInterval
		{
			TermId   term;
			Interval interval;
		};
		std::vector<PreservedInterval>         intervals;
		std::vector<std::pair<TermId, TermId>> less_equal;
		std::vector<std::pair<TermId, TermId>> less_than_length;
		std::vector<const void*>               considered;
		auto                                   depends_on_assigned = [&](TermId term)
		{
			for (std::size_t index = 0; index < symbol_count; ++index)
				if (symbols[index] && TermDependsOn(term, symbols[index]))
					return true;
			return false;
		};
		auto is_symbol_term = [&](TermId term, const void* symbol)
		{
			return term != 0 && term < m_terms.size()
			    && m_terms[term].operation == TermOperation::Symbol
			    && m_terms[term].symbol == symbol;
		};

		for (std::size_t index = 0; index < symbol_count; ++index)
		{
			const void* symbol = symbols[index];
			if (!symbol
			    || std::find(considered.begin(), considered.end(), symbol) != considered.end())
				continue;
			considered.push_back(symbol);
			const MonotonicWrite writes = CombineWrites(
				AnalyzeNonIncreasingWrites(body, symbol, *m_model),
				AnalyzeNonIncreasingWrites(iteration, symbol, *m_model)
			);
			if (writes != MonotonicWrite::NonIncreasing
			    || ExpressionWritesPlace(condition, symbol, *m_model))
				continue;

			for (const auto& [term, interval]: facts.intervals)
				if (is_symbol_term(term, symbol) && interval.known)
				{
					const PreservedInterval preserved{
						term,
						Interval{true, 0, interval.upper}
					};
					intervals.push_back(preserved);
				}
			for (const auto& relation: facts.less_equal)
				if (is_symbol_term(relation.first, symbol) && !depends_on_assigned(relation.second))
					less_equal.push_back(relation);
			for (const auto& relation: facts.less_than_length)
				if (is_symbol_term(relation.first, symbol) && !depends_on_assigned(relation.second))
					less_than_length.push_back(relation);
		}

		ForgetAssigned(facts, symbols, symbol_count);
		for (const PreservedInterval& preserved: intervals)
			facts.intervals[preserved.term] = preserved.interval;
		facts.less_equal.insert(facts.less_equal.end(), less_equal.begin(), less_equal.end());
		for (const auto& relation: less_than_length)
			facts.less_than_length[relation.first] = relation.second;
		ReduceFacts(facts);
	}

	bool Prover::ProveCondition(const Expr& condition, const Facts& facts) const
	{
		if (condition.kind == Expr::Kind::Binary && condition.text == "&&")
		{
			if (!ProveCondition(*condition.first, facts))
				return false;
			Facts right_facts = facts;
			RefineTrue(*condition.first, right_facts);
			return ProveCondition(*condition.second, right_facts);
		}
		if (condition.kind == Expr::Kind::Binary && condition.text == "||")
		{
			if (ProveCondition(*condition.first, facts))
				return true;
			Facts right_facts = facts;
			RefineFalse(*condition.first, right_facts);
			return ProveCondition(*condition.second, right_facts);
		}
		if (condition.kind == Expr::Kind::Binary && condition.text == "!=" && condition.first
		    && condition.second)
		{
			const Interval right = Evaluate(*condition.second, facts);
			if (right.known && right.lower == 0 && right.upper == 0
			    && IsKnownNonzero(*condition.first, facts))
				return true;
		}
		if (condition.kind == Expr::Kind::Binary && condition.first && condition.second)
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
		const TermId sequence_term = TermFor(*expression.first);
		const TermId index_term    = TermFor(*expression.second);
		return ProvesTermBelowLength(index_term, sequence_term, facts);
	}

	bool Prover::ProvesTermBelowLength(TermId index, TermId sequence, const Facts& facts) const
	{
		if (index == 0 || sequence == 0)
			return false;
		const auto direct = facts.less_than_length.find(index);
		if (direct != facts.less_than_length.end() && direct->second == sequence)
			return true;
		for (const auto& [bounded_term, length_term]: facts.less_than_length)
			if (length_term == sequence && ProvesTermLessEqual(index, bounded_term, facts))
				return true;
		const Interval index_value = EvaluateTerm(index, facts);
		const Interval length      = EvaluateLength(sequence, facts);
		if (index_value.known && length.known && index_value.upper < length.lower)
			return true;
		const auto minimum = facts.minimum_lengths.find(sequence);
		return index_value.known && minimum != facts.minimum_lengths.end()
		    && index_value.upper < minimum->second;
	}

	Interval Prover::EvaluateLength(TermId sequence, const Facts& facts) const
	{
		Interval result = Interval::Unknown();
		if (const auto length = facts.length_intervals.find(sequence);
		    length != facts.length_intervals.end())
			result = length->second;
		if (const auto source = facts.length_sources.find(sequence);
		    source != facts.length_sources.end())
			if (const auto value = facts.intervals.find(source->second);
			    value != facts.intervals.end() && value->second.known)
				result = IntersectIntervals(result, value->second);
		if (const auto minimum = facts.minimum_lengths.find(sequence);
		    minimum != facts.minimum_lengths.end())
			result = IntersectIntervals(
				result,
				Interval{true, minimum->second, std::numeric_limits<std::uint64_t>::max()}
			);
		return result;
	}

	void Prover::Obligation(
		const SourceSpan&  span,
		const std::string& message,
		const std::string& detail
	)
	{
		if (!m_emit_obligations)
			return;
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
