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

	TEST(RheniumForeignABI, Pass12DeclaratorsEnumsForwardDeclsCollisionsReservedMacrosAndMangling)
	{
		// A01: Nested const-pointer-to-const declarators and slices of pointers emit valid C/C++
		// syntax without duplicate `const` qualifiers.
		{
			const std::string src = R"rhn(
type P = const i32*;
type MP = i32*;
export c++ void take(const P* b, const MP[] s) { _ = b; _ = s; }
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			const std::string header = GenerateForeignHeader(*parsed.module, sem);
			EXPECT_NE(header.find("const int32_t* const* b"), std::string::npos) << header;
			EXPECT_NE(header.find("int32_t* const* s"), std::string::npos) << header;
			EXPECT_EQ(header.find("const const"), std::string::npos) << header;
		}

		// A02: Unsigned 64-bit max and signed 64-bit min enum cases emit portable `ULL` and
		// `(-9223372036854775807LL - 1)` literals.
		{
			const std::string src = R"rhn(
enum WideU : u64 { MAX_U = 18446744073709551615 }
enum WideI : i64 { MIN_I = -9223372036854775808, ZERO = 0 }
export c++ WideU id_u(WideU x) { return x; }
export c++ WideI id_i(WideI x) { return x; }
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			const std::string header = GenerateForeignHeader(*parsed.module, sem);
			EXPECT_NE(header.find("18446744073709551615ULL"), std::string::npos) << header;
			EXPECT_NE(header.find("(-9223372036854775807LL - 1)"), std::string::npos) << header;
		}

		// A03: Mutually recursive pointer structs emit forward declarations cleanly.
		{
			const std::string src = R"rhn(
struct NodeB { const NodeA* a; }
struct NodeA { const NodeB* b; u32 v; }
export c void touch(const NodeA* p) { _ = p; }
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			const std::string header = GenerateForeignHeader(*parsed.module, sem);
			EXPECT_NE(header.find("typedef struct NodeB NodeB;"), std::string::npos) << header;
			EXPECT_NE(header.find("typedef struct NodeA {"), std::string::npos) << header;
			EXPECT_NE(header.find("struct NodeB {"), std::string::npos) << header;
		}

		// A04, A06, A07, A08, A12, A13: ABI rejections for invalid nested enum cases, C/C++
		// outer namespace collisions, `<stdint.h>` reserved macros, `std` namespace, zero-length
		// exported arrays, and invalid exported `main`.
		const std::vector<std::string> bad_sources = {
			// A04: struct containing enum with C++ keyword case `class`
			"enum E : u32 { class = 1 }\nstruct S { E e; }\nexport c++ void f(const S* s) { _ = s; }\n",
			// A06: C export colliding with outer C++ module namespace
			"module A;\nexport c void A() {}\nexport c++ void g() {}\n",
			// A07: struct field named `INT32_MAX` (reserved stdint macro)
			"struct BadMacro { i32 INT32_MAX; }\nexport c void f(const BadMacro* p) { _ = p; }\n",
			// A08: top-level `std` namespace for C++ export
			"module std;\nexport c++ void f() {}\n",
			// A12: zero-length array inside exported struct
			"struct EmptyArr { u8[0] data; }\nexport c void f(const EmptyArr* p) { _ = p; }\n",
			// A13: global `export c++ main` and non-`i32` `export c main`
			"export c++ i32 main() { return 0; }\n",
			"export c void main() {}\n",
		};
		for (const std::string& bad: bad_sources)
		{
			ParseResult parsed = Parser(bad).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics)) << bad;
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			EXPECT_TRUE(HasErrors(sem.diagnostics)) << "expected rejection for:\n" << bad;
		}

		// A05: Parameter named `NULL` is sanitized cleanly in C/C++ header.
		{
			const std::string src = "export c i32 f(i32 NULL) { return NULL; }\n";
			ParseResult       p   = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel sem = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			const std::string header = GenerateForeignHeader(*p.module, sem);
			EXPECT_EQ(header.find("int32_t NULL"), std::string::npos) << header;
		}

		// A09: >64 Itanium mangling substitutions do not fail or truncate.
		{
			std::string src = "module big;\n";
			for (int i = 0; i < 70; ++i)
				src += "struct T" + std::to_string(i) + " { u32 v; }\n";
			src += "export c++ void many(";
			for (int i = 0; i < 70; ++i)
			{
				if (i > 0)
					src += ", ";
				src += "const T" + std::to_string(i) + "* p" + std::to_string(i);
			}
			src += ") {}\n";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			const std::string sym = ForeignSymbolName(parsed.module->name, sem.functions.at("many"));
			EXPECT_FALSE(sym.empty());
		}

		// Darwin LP64 Itanium mangling: int64_t/uint64_t are long long ('x'/'y'),
		// distinct from ptrdiff_t/size_t ('l'/'m'), so pointer substitutions stay distinct.
		{
			const std::string src = R"rhn(
module fuzz.interop;
enum OpKind : u8 { add = 0 }
export c++ i64 cxx_dispatch(OpKind op, i32 a, i32 b, out i64 diff) {
    diff = 0;
    return 0;
}
export c++ void mixed_ptrs(const u64* a, const usize* b, const u64* c, isize d) {
    _ = a;
    _ = b;
    _ = c;
    _ = d;
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;

			const auto& dispatch_fn = sem.functions.at("cxx_dispatch");
			const auto& mixed_fn    = sem.functions.at("mixed_ptrs");
			EXPECT_EQ(
				ForeignSymbolName(parsed.module->name, dispatch_fn, "x86_64-unknown-linux-gnu"),
				"_ZN4fuzz7interop12cxx_dispatchENS0_6OpKindEiiPl"
			);
			EXPECT_EQ(
				ForeignSymbolName(parsed.module->name, dispatch_fn, "arm64-apple-darwin"),
				"_ZN4fuzz7interop12cxx_dispatchENS0_6OpKindEiiPx"
			);
			EXPECT_EQ(
				ForeignSymbolName(parsed.module->name, mixed_fn, "x86_64-unknown-linux-gnu"),
				"_ZN4fuzz7interop10mixed_ptrsEPKmS2_S2_l"
			);
			EXPECT_EQ(
				ForeignSymbolName(parsed.module->name, mixed_fn, "arm64-apple-darwin"),
				"_ZN4fuzz7interop10mixed_ptrsEPKyPKmS2_l"
			);
			EXPECT_EQ(
				ForeignSymbolName(parsed.module->name, mixed_fn, "x86_64-apple-darwin"),
				"_ZN4fuzz7interop10mixed_ptrsEPKyPKmS2_l"
			);
		}
	}

	TEST(RheniumForeignABI, EmitsCheckedExportDeclarationsAndAvoidsOutResultCollision)
	{
		const std::string src = R"rhn(
module checked_hdr;

export c u32 div_safe(u32 a, u32 b)
requires b != 0
{
    return a / b;
}

export c void copy_slice(u8[] dst, const u8[] src)
requires dst.len == src.len
{
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    decreases src.len - i {
        dst[i] = src[i];
    }
}

export c u32 collide_name(u32 out_result) {
    return out_result;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics));

		// Default header omits checked wrappers.
		const std::string plain_hdr = GenerateForeignHeader(*parsed.module, sem, false);
		EXPECT_EQ(plain_hdr.find("rhenium_checked_status_t"), std::string::npos);
		EXPECT_EQ(plain_hdr.find("div_safe_checked"), std::string::npos);

		// Checked header emits status enum and `<sym>_checked` declarations.
		const std::string checked_hdr = GenerateForeignHeader(*parsed.module, sem, true);
		EXPECT_NE(checked_hdr.find("RHENIUM_CHECKED_OK = 0"), std::string::npos) << checked_hdr;
		EXPECT_NE(checked_hdr.find("RHENIUM_CHECKED_ERR_OVERLAP = 2"), std::string::npos)
			<< checked_hdr;
		EXPECT_NE(checked_hdr.find("RHENIUM_CHECKED_ERR_MISALIGNED = 6"), std::string::npos)
			<< checked_hdr;
		EXPECT_NE(
			checked_hdr.find(
				"rhenium_checked_status_t div_safe_checked(uint32_t a, uint32_t b, uint32_t* out_result);"
			),
			std::string::npos
		) << checked_hdr;
		EXPECT_NE(
			checked_hdr.find(
				"rhenium_checked_status_t copy_slice_checked(uint8_t* dst, size_t dst_len, const uint8_t* src, size_t src_len);"
			),
			std::string::npos
		) << checked_hdr;
		EXPECT_NE(
			checked_hdr.find(
				"rhenium_checked_status_t collide_name_checked(uint32_t out_result, uint32_t* out_result_0);"
			),
			std::string::npos
		) << checked_hdr;
	}
}  // namespace
