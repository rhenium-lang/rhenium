#include "Lexer.h"
#include "Parser.h"

#include <gtest/gtest.h>

#include <cstdint>
#include <cstdlib>
#include <new>
#include <string>
#include <string_view>
#include <type_traits>
#include <vector>

namespace
{
	thread_local bool        count_allocations = false;
	thread_local std::size_t allocation_count  = 0;

	class AllocationScope
	{
	public:
		AllocationScope()
		{
			allocation_count  = 0;
			count_allocations = true;
		}

		~AllocationScope() { count_allocations = false; }

		std::size_t Count() const { return allocation_count; }
	};

	void* Allocate(std::size_t size)
	{
		if (count_allocations)
			++allocation_count;
		if (void* memory = std::malloc(size == 0 ? 1 : size))
			return memory;
		throw std::bad_alloc();
	}
}  // namespace

void* operator new(std::size_t size) { return Allocate(size); }
void* operator new[](std::size_t size) { return Allocate(size); }
void  operator delete(void* memory) noexcept { std::free(memory); }
void  operator delete[](void* memory) noexcept { std::free(memory); }
void  operator delete(void* memory, std::size_t) noexcept { std::free(memory); }
void  operator delete[](void* memory, std::size_t) noexcept { std::free(memory); }

namespace
{
	using namespace Rhenium;

	static_assert(std::is_trivially_copyable_v<Token>);
	static_assert(sizeof(Token) <= 64);
	static_assert(!std::is_constructible_v<Lexer, std::string&&>);
	static_assert(!std::is_constructible_v<Parser, std::string&&>);

	std::string MillionLineSource()
	{
		constexpr std::string_view comment = "// ignored\n";
		std::string                source;
		source.reserve(1'000'000 * comment.size() + 32);
		for (std::size_t line = 0; line < 1'000'000; ++line)
			source.append(comment);
		source.append("i32 main() { return 0i32; }\n");
		return source;
	}

	TEST(RheniumFrontendAllocation, StreamsOneMillionLinesWithoutAllocating)
	{
		const std::string source = MillionLineSource();
		Lexer             lexer(source);
		std::size_t       token_count        = 0;
		std::uint32_t     first_token_line   = 0;
		bool              all_text_is_viewed = true;
		bool              trivia_is_viewed   = false;
		std::size_t       trivia_size        = 0;
		std::size_t       allocations;
		{
			AllocationScope measured;
			for (;;)
			{
				const Token token = lexer.Next();
				if (token_count == 0)
				{
					first_token_line = token.span.begin.line;
					trivia_size      = token.leading_trivia.size();
					trivia_is_viewed = token.leading_trivia.data() == source.data();
				}
				if (!token.text.empty())
				{
					all_text_is_viewed =
						all_text_is_viewed && token.text.data() >= source.data()
						&& token.text.data() + token.text.size() <= source.data() + source.size();
				}
				++token_count;
				if (token.kind == TokenKind::End)
					break;
			}
			allocations = measured.Count();
		}

		const std::vector<Diagnostic> diagnostics = lexer.TakeDiagnostics();
		EXPECT_TRUE(diagnostics.empty());
		EXPECT_EQ(allocations, 0u);
		EXPECT_EQ(first_token_line, 1'000'001u);
		EXPECT_EQ(trivia_size, 1'000'000u * std::string_view("// ignored\n").size());
		EXPECT_EQ(token_count, 10u);
		EXPECT_TRUE(all_text_is_viewed);
		EXPECT_TRUE(trivia_is_viewed);
	}

	TEST(RheniumFrontendAllocation, StreamsFloatingPointTokensWithoutAllocating)
	{
		std::string source;
		source.reserve(100'000 * std::string_view("1_2.5e-1float32 ").size());
		for (std::size_t index = 0; index < 100'000; ++index)
			source.append("1_2.5e-1float32 ");

		Lexer       lexer(source);
		std::size_t token_count = 0;
		bool        all_float   = true;
		std::size_t allocations;
		{
			AllocationScope measured;
			for (;;)
			{
				const Token token = lexer.Next();
				if (token.kind == TokenKind::End)
					break;
				all_float = all_float && token.kind == TokenKind::Float;
				++token_count;
			}
			allocations = measured.Count();
		}
		EXPECT_TRUE(lexer.TakeDiagnostics().empty());
		EXPECT_EQ(token_count, 100'000u);
		EXPECT_TRUE(all_float);
		EXPECT_EQ(allocations, 0u);
	}

	TEST(RheniumFrontendAllocation, ParserAllocationCountDoesNotGrowWithTrivia)
	{
		const std::string small = "i32 main() { return 0i32; }\n";
		const std::string large = MillionLineSource();

		ParseResult small_result;
		std::size_t small_allocations;
		{
			AllocationScope measured;
			small_result      = Parser(small).ParseModule();
			small_allocations = measured.Count();
		}

		ParseResult large_result;
		std::size_t large_allocations;
		{
			AllocationScope measured;
			large_result      = Parser(large).ParseModule();
			large_allocations = measured.Count();
		}

		ASSERT_FALSE(HasErrors(small_result.diagnostics));
		ASSERT_FALSE(HasErrors(large_result.diagnostics));
		ASSERT_NE(small_result.module, nullptr);
		ASSERT_NE(large_result.module, nullptr);
		EXPECT_EQ(small_allocations, 8u)
			<< "only the six AST nodes and two AST child arrays should allocate";
		EXPECT_EQ(small_allocations, large_allocations);
		EXPECT_EQ(small_result.module->declarations.size(), 1u);
		EXPECT_EQ(large_result.module->declarations.size(), 1u);
	}

	TEST(RheniumFrontendAllocation, RuntimeExtentParsingAllocatesOnlyItsAstShape)
	{
		const std::string small = "void use(usize count) { var u8[count + 1usize] values; }\n";
		std::string       large = "void use(usize count) { var u8[";
		large.reserve(8'000'128);
		for (std::size_t line = 0; line < 1'000'000; ++line)
			large.append("/*gap*/\n");
		large.append("count + 1usize] values; }\n");

		ParseResult small_result;
		std::size_t small_allocations;
		{
			AllocationScope measured;
			small_result      = Parser(small).ParseModule();
			small_allocations = measured.Count();
		}

		ParseResult large_result;
		std::size_t large_allocations;
		{
			AllocationScope measured;
			large_result      = Parser(large).ParseModule();
			large_allocations = measured.Count();
		}

		ASSERT_FALSE(HasErrors(small_result.diagnostics));
		ASSERT_FALSE(HasErrors(large_result.diagnostics));
		EXPECT_EQ(small_allocations, large_allocations);
		const Stmt& declaration =
			*large_result.module->declarations[0]->function->body->statements[0];
		ASSERT_NE(declaration.array_extent, nullptr);
		EXPECT_EQ(declaration.array_extent->kind, Expr::Kind::Binary);
	}

	TEST(RheniumFrontendAllocation, FixedArrayLengthsDoNotAllocateDiscardedExpressions)
	{
		const std::string scalar_source = "void use() { var u8 value; }\n";
		const std::string array_source  = "void use() { var u8[4] values; }\n";

		ParseResult scalar_result;
		std::size_t scalar_allocations;
		{
			AllocationScope measured;
			scalar_result      = Parser(scalar_source).ParseModule();
			scalar_allocations = measured.Count();
		}

		ParseResult array_result;
		std::size_t array_allocations;
		{
			AllocationScope measured;
			array_result      = Parser(array_source).ParseModule();
			array_allocations = measured.Count();
		}

		ASSERT_FALSE(HasErrors(scalar_result.diagnostics));
		ASSERT_FALSE(HasErrors(array_result.diagnostics));
		EXPECT_EQ(array_allocations, scalar_allocations + 1u)
			<< "the array's retained element TypeSyntax is its only extra allocation";
	}

	TEST(RheniumFrontendAllocation, CForDisambiguationDoesNotMaterializeLookaheadTokens)
	{
		const std::string small =
			"void use(usize count) { for (var usize index = 0usize; index < count; index += "
			"1usize) {} }\n";
		std::string large = "void use(usize count) { for (var usize index = 0usize";
		large.reserve(1'000'256);
		for (std::size_t line = 0; line < 100'000; ++line)
			large.append("/*gap*/\n");
		large.append("; index < count; index += 1usize) {} }\n");

		std::size_t small_allocations;
		ParseResult small_result;
		{
			AllocationScope measured;
			small_result      = Parser(small).ParseModule();
			small_allocations = measured.Count();
		}
		std::size_t large_allocations;
		ParseResult large_result;
		{
			AllocationScope measured;
			large_result      = Parser(large).ParseModule();
			large_allocations = measured.Count();
		}

		ASSERT_FALSE(HasErrors(small_result.diagnostics));
		ASSERT_FALSE(HasErrors(large_result.diagnostics));
		EXPECT_EQ(small_allocations, large_allocations)
			<< "C-style for lookahead must remain a streaming lexer cursor";
	}
}  // namespace
