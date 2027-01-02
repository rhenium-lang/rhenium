#include "Formatter.h"
#include "Parser.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium;

	TEST(RheniumFormatter, IsParseStableIdempotentAndPreservesComments)
	{
		const std::string source = R"rhn(module formatting.test; // module comment
i32 main(){i32 x=1i32;x+=2i32; // keep this
if(x==3i32){return 0i32;}else{return -1i32;}})rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("// module comment"), std::string::npos);
		EXPECT_NE(formatted.find("// keep this"), std::string::npos);
		EXPECT_NE(formatted.find("x += 2i32;"), std::string::npos);

		ParseResult second_parsed = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(second_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *second_parsed.module), formatted);
	}

	TEST(RheniumFormatter, PreservesPostfixTypeCompositionWithoutCDeclaratorSpacing)
	{
		const std::string source = R"rhn(
extern void use(noalias const u8[]bytes,u8*pointer,u8*[64]table,u8[64]*block);
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("const u8[] bytes"), std::string::npos);
		EXPECT_NE(formatted.find("u8* pointer"), std::string::npos);
		EXPECT_NE(formatted.find("u8*[64] table"), std::string::npos);
		EXPECT_NE(formatted.find("u8[64]* block"), std::string::npos);
		ParseResult second_parsed = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(second_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *second_parsed.module), formatted);
	}

	TEST(RheniumFormatter, KeepsForeignExportLinkageCanonicalAndIdempotent)
	{
		const std::string source = R"rhn(
export c u32 c_add(u32 left,u32 right){wrapping{return left+right;}}
export c++ u64 cpp_add(u32 left,u32 right){return u64(left)+u64(right);}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("export c u32 c_add"), std::string::npos);
		EXPECT_NE(formatted.find("export c++ u64 cpp_add"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsLookupTablesAndMatchArmsIdempotently)
	{
		const std::string source = R"rhn(
const u8[4]map=lut(default=9u8){0usize..=1usize=>2u8..=3u8;};
i32 main(){match(map[0usize]){2u8=>{return 0i32;}_=>{return 1i32;}}}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("lut(default = 9u8)"), std::string::npos);
		EXPECT_NE(formatted.find("0usize ..= 1usize => 2u8 ..= 3u8;"), std::string::npos);
		EXPECT_NE(formatted.find("match (map[0usize])"), std::string::npos);
		ParseResult second_parsed = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(second_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *second_parsed.module), formatted);
	}

	TEST(RheniumFormatter, WrapsLongParameterAndArgumentListsAtTheRequestedWidth)
	{
		const std::string source =
			R"rhn(extern i32 combine(i32 first_value,i32 second_value,i32 third_value,i32 fourth_value);
i32 main(){return combine(1i32,2i32,3i32,4i32);}
)rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string narrow = Formatter().Format(source, *parsed.module, 32);
		EXPECT_NE(narrow.find("combine(\n    i32 first_value,"), std::string::npos);
		EXPECT_NE(narrow.find("return combine(\n        1i32,"), std::string::npos);
		EXPECT_NE(narrow.find("\n    );"), std::string::npos);

		ParseResult narrow_parsed = Parser(narrow).ParseModule();
		ASSERT_FALSE(HasErrors(narrow_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(narrow, *narrow_parsed.module, 32), narrow);

		const std::string wide = Formatter().Format(source, *parsed.module, 240);
		EXPECT_NE(wide.find("combine(i32 first_value, i32 second_value"), std::string::npos);
	}

	TEST(RheniumFormatter, PlacesFunctionContractsAndTheirBodyBraceOnDedicatedLines)
	{
		const std::string source =
			R"rhn(usize encode(noalias const u8[]source,noalias u8[]destination)requires source.len<=3*(usize.max/4)requires destination.len>=encoded_len(source.len)requires destination.len<=usize.max-3{return 0;})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_EQ(
			formatted,
			R"rhn(usize encode(noalias const u8[] source, noalias u8[] destination)
requires source.len <= 3 * (usize.max / 4)
requires destination.len >= encoded_len(source.len)
requires destination.len <= usize.max - 3
{
    return 0;
}
)rhn"
		);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, PlacesExternFunctionContractsOnDedicatedLines)
	{
		const std::string source =
			R"rhn(extern bool accepts(u32 value)requires value>0 requires value<u32.max;)rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_EQ(
			formatted,
			R"rhn(extern bool accepts(u32 value)
requires value > 0
requires value < u32.max;
)rhn"
		);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, SeparatesBodyBraceAfterVerticallyWrappedFunctionParameters)
	{
		const std::string source =
			R"rhn(usize copy(noalias const u8[]source,noalias u8[]destination){return source.len;})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string narrow = Formatter().Format(source, *parsed.module, 48);
		EXPECT_EQ(
			narrow,
			R"rhn(usize copy(
    noalias const u8[] source,
    noalias u8[] destination
)
{
    return source.len;
}
)rhn"
		);
		ParseResult again = Parser(narrow).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(narrow, *again.module, 48), narrow);

		const std::string wide = Formatter().Format(source, *parsed.module, 120);
		EXPECT_NE(
			wide.find("usize copy(noalias const u8[] source, noalias u8[] destination) {"),
			std::string::npos
		);
	}

	TEST(RheniumFormatter, FormatsUnaryBinaryConditionalAndAssignmentOperatorsUnambiguously)
	{
		const std::string source =
			R"rhn(i32 calculate(i32 value){i32 result=-value;result<<=1u8;result=(result>0i32)?~result:+result;return result;})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("result = -value;"), std::string::npos);
		EXPECT_NE(formatted.find("result <<= 1u8;"), std::string::npos);
		EXPECT_NE(formatted.find("(result > 0i32) ? ~result : +result"), std::string::npos);
	}

	TEST(RheniumFormatter, PreservesConciseUnsuffixedIntegerLiterals)
	{
		const std::string source =
			R"rhn(bool leap(u32 year){return year%400==0||year%4==0&&year%100!=0;})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(
			formatted.find("return year % 400 == 0 || year % 4 == 0 && year % 100 != 0;"),
			std::string::npos
		);
		EXPECT_EQ(formatted.find("400u32"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, KeepsFloatingPointLiteralsAtomicAndIdempotent)
	{
		const std::string source =
			R"rhn(float64 scale(float64 value){float64 result=value*1.25e-2float64+.5;result/=2.0;return result;})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("value * 1.25e-2float64 + .5"), std::string::npos);
		EXPECT_NE(formatted.find("result /= 2.0;"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, PlacesLabelsOnTheirOwnLinesAndFormatsGoto)
	{
		const std::string source =
			R"rhn(i32 main(){i32 value=0i32;again:value+=1i32;if(value<2i32){goto again;}return value;})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("again:\n    value += 1i32;"), std::string::npos);
		EXPECT_NE(formatted.find("goto again;"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsWrappingBlocksIdempotently)
	{
		const std::string source =
			R"rhn(u8 increment(u8 value){wrapping{value+=1u8;}return value;})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("wrapping {\n        value += 1u8;\n    }"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, RetainsLineAndBlockCommentsAtStableIndentation)
	{
		const std::string source = R"rhn(/* module */
i32 main(){/* body */i32 value=0i32;// inline
// standalone
return value;}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("/* module */\n"), std::string::npos);
		EXPECT_NE(formatted.find("    /* body */\n"), std::string::npos);
		EXPECT_NE(formatted.find("// inline\n"), std::string::npos);
		EXPECT_NE(formatted.find("    // standalone\n"), std::string::npos);
		ParseResult again_parsed = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again_parsed.module), formatted);
	}

	TEST(RheniumFormatter, FormatsRuntimeArrayExtentExpressionsIdempotently)
	{
		const std::string source =
			R"rhn(u8 first(usize count)requires count>0usize{u8[count+1usize]values;return values[0usize];})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("u8[count + 1usize] values;"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, KeepsCForClausesInOneCanonicalHeader)
	{
		const std::string source =
			R"rhn(void visit(usize count){for(usize index=0usize;index<count;index+=1usize){if(index==3usize){continue;}}for(;;){break;}})rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(
			formatted.find("for (usize index = 0usize; index < count; index += 1usize) {"),
			std::string::npos
		);
		EXPECT_NE(formatted.find("for (;;) {"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, PreservesSpaceAfterReturnBeforeParenthesesAndEnumShorthand)
	{
		const std::string source = R"rhn(
enum Status: u8 { ok, bad }
Status check(u32 value) {
    if ((value & 1) == 0) {
        return.ok;
    }
    return.bad;
}
u32 scale(u32 count) {
    return((count + 2) / 3) * 4;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("return .ok;"), std::string::npos);
		EXPECT_NE(formatted.find("return .bad;"), std::string::npos);
		EXPECT_NE(formatted.find("return ((count + 2) / 3) * 4;"), std::string::npos);
		EXPECT_EQ(formatted.find("return."), std::string::npos);
		EXPECT_EQ(formatted.find("return("), std::string::npos);

		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, KeepsStandaloneCommentsSeparateFromPrecedingClosingBraces)
	{
		const std::string source = R"rhn(
u32 first() {
    return 1;
}

// Doc line 1
// Doc line 2
u32 second(bool flag) {
    if (flag) {
        return 1;
    }
    // Nested standalone comment
    return 2;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("}\n\n// Doc line 1\n// Doc line 2\nu32 second"), std::string::npos);
		EXPECT_NE(
			formatted.find("    }\n    // Nested standalone comment\n    return 2;"),
			std::string::npos
		);
		EXPECT_EQ(formatted.find("} // Doc"), std::string::npos);
		EXPECT_EQ(formatted.find("} // Nested"), std::string::npos);

		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsBareDeclarationsIncrementDecrementAndSizeofAlignof)
	{
		const std::string source = R"rhn(
export c++ usize demo(usize n){u32 x=0;for(usize i=0;i<n;i++){x++;x--;}return sizeof(const u8*)+alignof(u64);}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("export c++ usize demo(usize n) {"), std::string::npos);
		EXPECT_NE(formatted.find("for (usize i = 0; i < n; i++) {"), std::string::npos);
		EXPECT_NE(formatted.find("x++;"), std::string::npos);
		EXPECT_NE(formatted.find("x--;"), std::string::npos);
		EXPECT_NE(formatted.find("return sizeof(const u8*) + alignof(u64);"), std::string::npos);

		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsStructsAndInlineCompoundLiteralsIdempotently)
	{
		const std::string source = R"rhn(
struct Point{const i32 x;i32 y;invariant x>=0;}
Point make(){Point p={.x=1,.y=2};u8[3] arr=u8[3]{1,2,3};return Point{.x=p.x,.y=i32(arr[0])};}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("struct Point {\n    const i32 x;\n    i32 y;\n    invariant x >= 0;\n}"), std::string::npos);
		EXPECT_NE(formatted.find("Point p = { .x = 1, .y = 2 };"), std::string::npos);
		EXPECT_NE(formatted.find("u8[3] arr = u8[3]{ 1, 2, 3 };"), std::string::npos);
		EXPECT_NE(formatted.find("return Point{ .x = p.x, .y = i32(arr[0]) };"), std::string::npos);

		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsTaggedUnionsAndPayloadMatchIdempotently)
	{
		const std::string source = R"rhn(
union Res{void empty;u32 ok;}
u32 f(Res r){match(r){.empty=>{return 0;}.ok(v)=>{return v;}}}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("union Res {\n    void empty;\n    u32 ok;\n}"), std::string::npos);
		EXPECT_NE(formatted.find(".ok(v) => {"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsConsumeStructsParametersAndDeferStatementsIdempotently)
	{
		const std::string source = R"rhn(
enum Mode: u8 { fast, safe, }
consume struct Handle{u32 fd;}
void close_h(consume Handle h){}
void run(){Handle h={.fd=1};defer close_h(h);defer{u32 x=h.fd;}}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(
			formatted.find("enum Mode: u8 {\n    fast,\n    safe,\n}\n\nconsume struct Handle"),
			std::string::npos
		);
		EXPECT_NE(formatted.find("consume struct Handle {\n    u32 fd;\n}"), std::string::npos);
		EXPECT_NE(formatted.find("void close_h(consume Handle h) {"), std::string::npos);
		EXPECT_NE(formatted.find("defer close_h(h);"), std::string::npos);
		EXPECT_NE(formatted.find("defer {\n        u32 x = h.fd;\n    }"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsEnumsOneVariantPerLineWithCommentsIdempotently)
	{
		const std::string source = R"rhn(
pub enum Err: u8 {
    invalid_arg = 1, // bad input
    not_found = 2, permission_denied = 3,
    // terminal status
    io_error = 4, // I/O failure
}

enum Bare: u8 { alpha, beta }
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		const std::string expected  =
			"pub enum Err: u8 {\n"
			"    invalid_arg = 1, // bad input\n"
			"    not_found = 2,\n"
			"    permission_denied = 3,\n"
			"    // terminal status\n"
			"    io_error = 4, // I/O failure\n"
			"}\n"
			"\n"
			"enum Bare: u8 {\n"
			"    alpha,\n"
			"    beta\n"
			"}\n";
		EXPECT_EQ(formatted, expected);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsEnsuresOldAndAssertIdempotently)
	{
		const std::string source = R"rhn(
void bump(out u32 x)requires x<u32.max ensures x==old(x)+1{x=x+1;assert x==old(x)+1;}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(
			formatted.find(
				"void bump(out u32 x)\nrequires x < u32.max\nensures x == old(x) + 1\n{\n"
			),
			std::string::npos
		);
		EXPECT_NE(formatted.find("assert x == old(x) + 1;"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsModifiesReadsAndDecreasesIdempotently)
	{
		const std::string source = R"rhn(
void f(u8[] a,const u8[] b,usize n)modifies a reads b decreases n{while(n>0)decreases n{n=n-1;}}
void g()modifies;reads;{}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(
			formatted.find(
				"void f(u8[] a, const u8[] b, usize n)\nmodifies a\nreads b\ndecreases n\n{\n"
			),
			std::string::npos
		);
		EXPECT_NE(formatted.find("decreases n {"), std::string::npos);
		EXPECT_NE(formatted.find("modifies;\nreads;\n{\n}"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsSpecLemmaForallAndMultipleInvariantsIdempotently)
	{
		const std::string source = R"rhn(
spec u32 id_spec(u32 x){return x;}
lemma id_lem(u32 x)ensures id_spec(x)==x{}
void fill(u32[] xs)requires forall(usize i in 0..xs.len)xs[i]==0{for(usize i=0;i<xs.len;i+=1)invariant i<=xs.len invariant forall(usize j in 0..i)xs[j]==1 decreases xs.len-i{xs[i]=1;}}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("spec u32 id_spec(u32 x) {"), std::string::npos);
		EXPECT_NE(formatted.find("lemma id_lem(u32 x)\nensures id_spec(x) == x\n{\n}"), std::string::npos);
		EXPECT_NE(formatted.find("forall (usize i in 0 .. xs.len) xs[i] == 0"), std::string::npos);
		EXPECT_NE(formatted.find("invariant i <= xs.len"), std::string::npos);
		EXPECT_NE(formatted.find("invariant forall (usize j in 0 .. i) xs[j] == 1"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsImportsPubVisibilityAndQualifiedTypesIdempotently)
	{
		const std::string source = R"rhn(
module app.main;
import math.bounds;
import core.util as u;
pub enum Kind:u8{a=0,b=1,}
pub struct Box{bounds.Span span;}
pub consume struct Handle{u32 fd;}
pub union Opt{void none;bounds.Span some;}
pub const u32 k_one=1;
pub spec u32 id(u32 x){return x;}
pub lemma id_lem(u32 x)ensures id(x)==x{}
pub bounds.Span make(const bounds.Span[]items){bounds.Span s=bounds.Span{.lo=0,.hi=1};return s;}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("import math.bounds;\n"), std::string::npos);
		EXPECT_NE(formatted.find("import core.util as u;\n"), std::string::npos);
		EXPECT_NE(formatted.find("pub enum Kind: u8 {"), std::string::npos);
		EXPECT_NE(formatted.find("pub struct Box {\n    bounds.Span span;\n}"), std::string::npos);
		EXPECT_NE(formatted.find("pub consume struct Handle {"), std::string::npos);
		EXPECT_NE(formatted.find("pub union Opt {"), std::string::npos);
		EXPECT_NE(formatted.find("pub const u32 k_one = 1;"), std::string::npos);
		EXPECT_NE(formatted.find("pub spec u32 id(u32 x) {"), std::string::npos);
		EXPECT_NE(formatted.find("pub lemma id_lem(u32 x)"), std::string::npos);
		EXPECT_NE(
			formatted.find("pub bounds.Span make(const bounds.Span[] items) {"),
			std::string::npos
		);
		EXPECT_NE(formatted.find("bounds.Span s = bounds.Span{"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, FormatsFallibleRuntimeArraysAndStackLimitIdempotently)
	{
		const std::string source = R"rhn(
i32 work(usize n)requires n<=1024 stack_limit 512{u8[n]buf else{return -1;};return 0;}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(
			formatted.find("i32 work(usize n)\nrequires n <= 1024\nstack_limit 512\n{\n"),
			std::string::npos
		);
		EXPECT_NE(formatted.find("    u8[n] buf else {\n        return -1;\n    };\n"), std::string::npos);
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, AuditRemediationInvariantUnaryArrayExtentAndSubSliceSpacing)
	{
		const std::string source = R"rhn(
struct Box { u32 x; invariant x <= 10; }
u8 work(const u8[] s, usize a, usize b)
requires a<=10 && b<=10 && a*b<=s.len
{
    u8[a*b] tmp else { return 0; };
    const u8[] sub = s[0..a];
    assert -1 < 0;
    return sub.len > 0 ? sub[0] : tmp[0];
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("\n    invariant x <= 10;\n"), std::string::npos) << formatted;
		EXPECT_NE(formatted.find("u8[a * b] tmp"), std::string::npos) << formatted;
		EXPECT_NE(formatted.find("s[0..a]"), std::string::npos) << formatted;
		EXPECT_NE(formatted.find("assert -1 < 0;"), std::string::npos) << formatted;
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics));
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);
	}

	TEST(RheniumFormatter, Pass11PreservesCommentsConditionsUnaryAndLinearScaling)
	{
		// 1. Inline block comments, unary ops, parenthesized conditions, and empty frame clauses.
		const std::string source = R"rhn(
void f(bool a, bool b) reads; stack_limit 64 {
    if (a) && b { /* keep */ }
    while (a) && b { break; }
    match (a) && b { _ => {} }
}
u32 g(u32 x) {
    return (/* note */ x);
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(source, *parsed.module);
		EXPECT_NE(formatted.find("/* keep */"), std::string::npos) << formatted;
		EXPECT_NE(formatted.find("/* note */"), std::string::npos) << formatted;
		EXPECT_NE(formatted.find("reads;"), std::string::npos) << formatted;
		ParseResult again = Parser(formatted).ParseModule();
		ASSERT_FALSE(HasErrors(again.diagnostics)) << formatted;
		EXPECT_EQ(Formatter().Format(formatted, *again.module), formatted);

		// 2. Deeply nested parenthesized groups format linearly without quadratic blowup.
		std::string nested = "u32 deep(u32 x) { return ";
		for (int i = 0; i < 64; ++i)
			nested += "(";
		nested += "x";
		for (int i = 0; i < 64; ++i)
			nested += ")";
		nested += "; }\n";
		ParseResult nested_parsed = Parser(nested).ParseModule();
		ASSERT_FALSE(HasErrors(nested_parsed.diagnostics));
		const std::string nested_fmt = Formatter().Format(nested, *nested_parsed.module);
		ParseResult       nested_re  = Parser(nested_fmt).ParseModule();
		ASSERT_FALSE(HasErrors(nested_re.diagnostics));
		EXPECT_EQ(Formatter().Format(nested_fmt, *nested_re.module), nested_fmt);
	}

	TEST(RheniumFormatter, Pass12IdempotenceTokenFusionCommentsLineEndingsAndWrapping)
	{
		// F01 & F10: Wide and >8-element initializers format idempotently in 1 pass and wrap <=120 cols.
		{
			const std::string src = R"rhn(
const u32[16] tbl = { 1000, 2000, 3000, 4000, 5000, 6000, 7000, 8000, 9000, 10000, 11000, 12000, 13000, 14000, 15000, 16000 };
)rhn";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			ParseResult       p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics)) << f1;
			const std::string f2 = Formatter().Format(f1, *p2.module);
			EXPECT_EQ(f1, f2);
			std::istringstream lines(f1);
			std::string        line;
			while (std::getline(lines, line))
				EXPECT_LE(line.size(), 120u) << line;
		}

		// F03, F04, F06, F07, F08, F09, L28: Struct literal in ternary/old/forall, CRLF comments,
		// trailing EOF block comment, block comment before `{`, and trailing param comment.
		{
			const std::string src =
				"struct S { i32 x; }\r\n"
				"// header comment\r\n"
				"S make(\r\n"
				"    bool c, // cond\r\n"
				"    i32 a\r\n"
				") {\r\n"
				"    S v = c ? S /*note*/ { .x = a } : S { .x = 0 };\r\n"
				"    return v;\r\n"
				"}\r\n"
				"const u8 k = 0; /* eof */";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics)) << p1.diagnostics.front().message;
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_EQ(f1.find('\r'), std::string::npos) << f1;
			EXPECT_NE(f1.find("/* eof */"), std::string::npos) << f1;
			EXPECT_NE(f1.find("/*note*/"), std::string::npos) << f1;
			EXPECT_NE(f1.find("// cond"), std::string::npos) << f1;
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics)) << f1;
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}
	}

	TEST(RheniumFormatter, PreservesSpdxLicenseHeadersAndModuleDocstringsIdempotently)
	{
		// 1. SPDX immediately followed by `//!`.
		{
			const std::string src =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"//! Module overview.\n"
				"module demo.spdx;\n"
				"pub u32 id(u32 x){return x;}\n";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_NE(
				f1.find("// SPDX-License-Identifier: Apache-2.0 OR MIT\n//! Module overview.\nmodule demo.spdx;\n"),
				std::string::npos
			) << f1;
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}

		// 2. Multi-line license header + blank line(s) + `//!` preserves a single blank line.
		{
			const std::string src =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"// Copyright (c) 2026 Rhenium Contributors\n"
				"\n"
				"\n"
				"//! Module overview.\n"
				"module demo.spdx_blank;\n"
				"pub u32 id(u32 x){return x;}\n";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_NE(
				f1.find(
					"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
					"// Copyright (c) 2026 Rhenium Contributors\n"
					"\n"
					"//! Module overview.\n"
					"module demo.spdx_blank;\n"
				),
				std::string::npos
			) << f1;
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}

		// 3. Block license header + single newline vs blank line before `//!`.
		{
			const std::string no_blank =
				"/* SPDX-License-Identifier: Apache-2.0 OR MIT */\n"
				"//! Immediate after block.\n"
				"module demo.blk1;\n";
			ParseResult p1 = Parser(no_blank).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(no_blank, *p1.module);
			EXPECT_EQ(f1, no_blank);
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);

			const std::string with_blank =
				"/* SPDX-License-Identifier: Apache-2.0 OR MIT */\n"
				"\n"
				"//! After block and blank.\n"
				"module demo.blk2;\n";
			ParseResult q1 = Parser(with_blank).ParseModule();
			ASSERT_FALSE(HasErrors(q1.diagnostics));
			const std::string g1 = Formatter().Format(with_blank, *q1.module);
			EXPECT_EQ(g1, with_blank);
			ParseResult q2 = Parser(g1).ParseModule();
			ASSERT_FALSE(HasErrors(q2.diagnostics));
			EXPECT_EQ(Formatter().Format(g1, *q2.module), g1);
		}

		// 4. `//!` on line 1 followed by `// SPDX...`.
		{
			const std::string src =
				"//! Module overview.\n"
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"module demo.spdx_after;\n";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_EQ(f1, src);
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}

		// 5. Multi-paragraph header before `//!` preserves single blank separators; mid-file `//!`
		//    does not gain header-only blank-line preservation.
		{
			const std::string src =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"\n"
				"// Copyright (c) 2026 Rhenium Contributors\n"
				"\n"
				"//! Module overview.\n"
				"module demo.multi_para;\n"
				"pub void a() {}\n"
				"// note\n"
				"\n"
				"//! late\n"
				"pub void b() {}\n";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_NE(
				f1.find(
					"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
					"\n"
					"// Copyright (c) 2026 Rhenium Contributors\n"
					"\n"
					"//! Module overview.\n"
				),
				std::string::npos
			) << f1;
			EXPECT_NE(f1.find("// note\n//! late\npub void b()"), std::string::npos) << f1;
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}

		// 6. Multiline CRLF / bare-CR block license headers normalize completely to LF.
		for (const std::string& src: {
				 std::string("/* A\r\n * B\r\n */\r\n\r\n//! M\r\nmodule m;\r\n"),
				 std::string("/* A\r * B\r */\r\r//! M\rmodule m;\r"),
			 })
		{
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_EQ(f1.find('\r'), std::string::npos) << f1;
			EXPECT_EQ(f1, "/* A\n * B\n */\n\n//! M\nmodule m;\n");
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}

		// 7. Form-feed / vertical-tab before trailing `///` keeps the comment trailing on the
		//    same physical line so it never mutates attachment of a following item docstring.
		for (char ws: {'\f', '\v'})
		{
			const std::string src =
				std::string("// SPDX-License-Identifier: Apache-2.0 OR MIT\n")
				+ "//! Header\n"
				+ "module review;" + ws + "/// fake\n"
				+ "/// real\n"
				+ "pub void b() {}\n";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_NE(f1.find("module review; /// fake\n/// real\npub void b()"), std::string::npos)
				<< f1;
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}

		// 8. Consecutive same-line block comments + trailing `//!` stay intact on one line.
		{
			const std::string src =
				"/* A */ /* B */ //! trailing\n"
				"module demo.blocks;\n";
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string f1 = Formatter().Format(src, *p1.module);
			EXPECT_EQ(f1, src);
			ParseResult p2 = Parser(f1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
		}
	}

	TEST(RheniumFormatter, FormatsNoinlineColdAndNounrollIdempotently)
	{
		const std::string src =
			"module demo.hints;\n\n"
			"pub cold noinline u32 slow_scan(const u8[] xs)\n"
			"{\n"
			"    u32 acc = 0;\n"
			"    nounroll while (acc < 10) {\n"
			"        acc += 1;\n"
			"    }\n"
			"    nounroll for (usize i = 0; i < xs.len; i += 1) {\n"
			"        acc += u32(xs[i]);\n"
			"    }\n"
			"    return acc;\n"
			"}\n";
		ParseResult p1 = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(p1.diagnostics));
		const std::string f1 = Formatter().Format(src, *p1.module);
		EXPECT_NE(f1.find("pub cold noinline u32 slow_scan("), std::string::npos) << f1;
		EXPECT_NE(f1.find("nounroll while ("), std::string::npos) << f1;
		EXPECT_NE(f1.find("nounroll for ("), std::string::npos) << f1;
		ParseResult p2 = Parser(f1).ParseModule();
		ASSERT_FALSE(HasErrors(p2.diagnostics));
		EXPECT_EQ(Formatter().Format(f1, *p2.module), f1);
	}
}  // namespace
