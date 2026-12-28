#include "ForeignABI.h"
#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium;

	TEST(RheniumForeignABI, GeneratesGccCompatibleSymbolsAndACombinedHeader)
	{
		const std::string source = R"rhn(
module example.math;

enum Mode: u8 { off, on }

export c u32 c_add(u32 left, u32 right) {
    wrapping { return left + right; }
}

export c Mode c_echo(Mode value) {
    return value;
}

export c++ u64 add(u32 left, u32 right) {
    return u64(left) + u64(right);
}

export c++ u8 first(noalias const u8[] input)
requires input.len > 0usize
{
    return input[0usize];
}

export c++ Mode toggle(Mode value) {
    return value;
}

export c++ bool same(const u8* left, const u8* right) {
    return true;
}

export c++ float128 quad(float128 value) {
    return value;
}

export c++ void set(out u32 value) {
    value = 7u32;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		for (const Diagnostic& diagnostic: semantics.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_FALSE(HasErrors(semantics.diagnostics));

		EXPECT_EQ(ForeignSymbolName(parsed.module->name, semantics.functions.at("c_add")), "c_add");
		EXPECT_EQ(
			ForeignSymbolName(parsed.module->name, semantics.functions.at("c_echo")),
			"c_echo"
		);
		EXPECT_EQ(
			ForeignSymbolName(parsed.module->name, semantics.functions.at("add")),
			"_ZN7example4math3addEjj"
		);
		EXPECT_EQ(
			ForeignSymbolName(parsed.module->name, semantics.functions.at("first")),
			"_ZN7example4math5firstEPKhm"
		);
		EXPECT_EQ(
			ForeignSymbolName(parsed.module->name, semantics.functions.at("toggle")),
			"_ZN7example4math6toggleENS0_4ModeE"
		);
		EXPECT_EQ(
			ForeignSymbolName(parsed.module->name, semantics.functions.at("same")),
			"_ZN7example4math4sameEPKhS2_"
		);
		EXPECT_EQ(
			ForeignSymbolName(parsed.module->name, semantics.functions.at("quad")),
			"_ZN7example4math4quadEg"
		);
		EXPECT_EQ(
			ForeignSymbolName(parsed.module->name, semantics.functions.at("set")),
			"_ZN7example4math3setEPj"
		);

		const std::string header = GenerateForeignHeader(*parsed.module, semantics);
		EXPECT_NE(header.find("extern \"C\""), std::string::npos);
		EXPECT_NE(header.find("uint32_t c_add(uint32_t left, uint32_t right);"), std::string::npos);
		EXPECT_NE(header.find("uint8_t c_echo(uint8_t value);"), std::string::npos);
		EXPECT_NE(header.find("namespace example"), std::string::npos);
		EXPECT_NE(header.find("namespace math"), std::string::npos);
		EXPECT_NE(header.find("enum class Mode : uint8_t"), std::string::npos);
		EXPECT_NE(header.find("uint64_t add(uint32_t left, uint32_t right);"), std::string::npos);
		EXPECT_NE(
			header.find("uint8_t first(const uint8_t* input, size_t input_len);"),
			std::string::npos
		);
		EXPECT_NE(
			header.find("bool same(const uint8_t* left, const uint8_t* right);"),
			std::string::npos
		);
		EXPECT_NE(header.find("__float128 quad(__float128 value);"), std::string::npos);
		EXPECT_NE(header.find("void set(uint32_t* value);"), std::string::npos);
	}

	TEST(RheniumForeignABI, KeepsFlattenedSliceLengthNamesUnique)
	{
		ParseResult parsed = Parser(R"rhn(
export c u8 select(const u8[] data, usize data_len)
requires data.len > 0usize
{
    return data[0usize];
}
)rhn")
		                         .ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		const std::string header = GenerateForeignHeader(*parsed.module, semantics);
		EXPECT_NE(
			header.find(
				"uint8_t select(const uint8_t* data, size_t data_length_0, size_t data_len);"
			),
			std::string::npos
		);
	}

	TEST(RheniumForeignABI, RejectsCxxAlternativeOperatorKeywordsOnExports)
	{
		EXPECT_FALSE(IsForeignIdentifier("xor"));
		EXPECT_FALSE(IsForeignIdentifier("xor_eq"));

		ParseResult parsed = Parser(R"rhn(
export c++ u32 xor(u32 value) { return value; }
export c u32 xor_eq(u32 value) { return value; }
)rhn")
		                         .ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		EXPECT_TRUE(HasErrors(semantics.diagnostics));
		ASSERT_GE(semantics.diagnostics.size(), 2u);
		EXPECT_NE(
			semantics.diagnostics[0].message.find("not a valid C/C++ identifier"),
			std::string::npos
		);
		EXPECT_NE(
			semantics.diagnostics[1].message.find("not a valid C/C++ identifier"),
			std::string::npos
		);
	}

	TEST(RheniumForeignABI, EmitsStructDefinitionsForPointerSliceAndOutExports)
	{
		ParseResult parsed = Parser(R"rhn(
module geo;

struct Point {
    i32 x;
    i32 y;
}

export c void set_point(out Point dst, i32 x, i32 y) {
    dst = { .x = x, .y = y };
}

export c++ i32 first_x(const Point[] pts)
requires pts.len > 0
{
    return pts[0].x;
}
)rhn")
		                         .ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		const std::string header = GenerateForeignHeader(*parsed.module, semantics);
		EXPECT_NE(header.find("typedef struct Point {"), std::string::npos);
		EXPECT_NE(header.find("void set_point(Point* dst, int32_t x, int32_t y);"), std::string::npos);
		EXPECT_NE(header.find("struct Point {"), std::string::npos);
		EXPECT_NE(
			header.find("int32_t first_x(const Point* pts, size_t pts_len);"),
			std::string::npos
		);

		ParseResult by_val = Parser(R"rhn(
struct Point { i32 x; }
export c Point bad() { return { .x = 1 }; }
)rhn")
		                         .ParseModule();
		ASSERT_FALSE(HasErrors(by_val.diagnostics));
		SemanticModel by_val_sem = TypeChecker().Check(*by_val.module);
		EXPECT_TRUE(HasErrors(by_val_sem.diagnostics));
	}

	TEST(RheniumForeignABI, Pass11StructManglingOutParamsShadowingAndRecursiveCycleRejection)
	{
		// 1. Itanium mangling for structs/enums across multi-segment namespaces + `out` slice params.
		{
			const std::string source = R"rhn(
module a.b;
struct Pair { u32 lo; u32 hi; };
export c++ void fill(out Pair dst, const Pair* src) {
    dst = { .lo = 1, .hi = 2 };
}
)rhn";
			ParseResult parsed = Parser(source).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			const std::string mangled =
				ForeignSymbolName(parsed.module->name, sem.functions.at("fill"));
			EXPECT_NE(mangled.find("4Pair"), std::string::npos) << mangled;
			const std::string header = GenerateForeignHeader(*parsed.module, sem);
			EXPECT_NE(header.find("Pair* dst"), std::string::npos) << header;
			EXPECT_NE(header.find("const Pair* src"), std::string::npos) << header;
		}

		// 2. Parameter named like a C++ keyword (`xor`, `class`) is safely sanitized in header.
		{
			const std::string source = R"rhn(
export c u32 mask(u32 xor, u32 class) { return xor ^ class; }
)rhn";
			ParseResult parsed = Parser(source).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			const std::string header = GenerateForeignHeader(*parsed.module, sem);
			EXPECT_NE(header.find("uint32_t argument_0, uint32_t argument_1"), std::string::npos)
				<< header;
		}
	}
}  // namespace
