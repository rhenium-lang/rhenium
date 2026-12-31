#include "Compiler.h"
#include "DocComments.h"
#include "Formatter.h"
#include "Json.h"
#include "Lexer.h"
#include "LSP.h"
#include "ModuleInterface.h"
#include "Parser.h"

#include <gtest/gtest.h>
#include <unistd.h>

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace
{
	using namespace Rhenium;
	namespace fs = std::filesystem;
	using json   = Rhenium::JsonValue;

	class ScopedTempDir
	{
	public:
		ScopedTempDir()
		{
			std::string       tmpl = (fs::temp_directory_path() / "rhenium_doc_test_XXXXXX").string();
			std::vector<char> buf(tmpl.begin(), tmpl.end());
			buf.push_back('\0');
			char* created = mkdtemp(buf.data());
			if (created == nullptr)
				throw std::runtime_error("mkdtemp failed");
			m_path = created;
		}
		~ScopedTempDir()
		{
			std::error_code ec;
			fs::remove_all(m_path, ec);
		}
		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	std::string CollectDocSnapshot(const Module& mod, std::string_view src)
	{
		std::string out = "MOD=" + NormalizeDocumentation(src, mod.doc) + "\n";
		for (const auto& d: mod.declarations)
		{
			if (!d)
				continue;
			if (d->function)
				out += "FN:" + d->function->name + "=" + NormalizeDocumentation(src, d->doc) + "\n";
			else if (d->structure)
			{
				out += "ST:" + d->structure->name + "=" + NormalizeDocumentation(src, d->doc) + "\n";
				for (const auto& f: d->structure->fields)
					out += "FL:" + d->structure->name + "." + f.name + "="
					     + NormalizeDocumentation(src, f.doc) + "\n";
			}
			else if (d->enumeration)
			{
				out += "EN:" + d->enumeration->name + "=" + NormalizeDocumentation(src, d->doc) + "\n";
				for (const auto& c: d->enumeration->cases)
					out += "EC:" + d->enumeration->name + "." + c.name + "="
					     + NormalizeDocumentation(src, c.doc) + "\n";
			}
			else if (d->tagged_union)
			{
				out += "UN:" + d->tagged_union->name + "=" + NormalizeDocumentation(src, d->doc) + "\n";
				for (const auto& v: d->tagged_union->variants)
					out += "UV:" + d->tagged_union->name + "." + v.name + "="
					     + NormalizeDocumentation(src, v.doc) + "\n";
			}
			else if (d->type_alias)
				out += "TY:" + d->type_alias->name + "=" + NormalizeDocumentation(src, d->doc) + "\n";
			else if (d->global)
				out += "GL:" + d->global->name + "=" + NormalizeDocumentation(src, d->doc) + "\n";
		}
		return out;
	}

	std::string FrameLsp(const json& payload)
	{
		const std::string body = payload.Dump();
		return "Content-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
	}

	std::vector<json> ParseLspResponses(const std::string& raw)
	{
		std::vector<json> out;
		std::size_t       pos = 0;
		while (pos < raw.size())
		{
			const std::size_t hdr_end = raw.find("\r\n\r\n", pos);
			if (hdr_end == std::string::npos)
				break;
			const std::string header = raw.substr(pos, hdr_end - pos);
			const std::size_t cl     = header.find("Content-Length:");
			if (cl == std::string::npos)
				break;
			const std::size_t len = std::stoull(header.substr(cl + 15));
			const std::size_t bs  = hdr_end + 4;
			if (bs + len > raw.size())
				break;
			out.push_back(json::Parse(raw.substr(bs, len)));
			pos = bs + len;
		}
		return out;
	}

	TEST(RheniumDocComments, AttachesModuleItemAndMemberDocsWithExactBoundaries)
	{
		const std::string source = R"rhn(//! Module overview.
//!
//! Second paragraph with `code`.
module demo.docs;

/// Function doc line 1.
///   indented code line
pub u32 add(u32 a, u32 b)
requires a <= 100 && b <= 100
{
    return a + b;
}

/// Detached doc comment!

pub u32 detached() { return 0; }

//// Ordinary banner comment (4 slashes).
pub u32 banner() { return 1; }

/// Broken by ordinary comment.
// ordinary separator
pub u32 broken_by_comment() { return 2; }

/* block comment
/// fake doc inside block comment
*/
pub u32 inside_block() { return 3; }

void trailing_host() {} /* note */ /// trailing doc
pub u32 after_trailing() { return 4; }

/// Point struct doc.
pub struct Point {
    /// X coordinate.
    u32 x;
    /// Y coordinate.
    u32 y;
    invariant x <= 1000;
}

/// Color enum doc.
pub enum Color : u8 {
    /// Red channel.
    red = 0,
    /// Blue channel.
    blue = 1,
}

/// Value union doc.
pub union Value {
    /// Integer payload.
    u32 num;
    /// Empty payload.
    void none;
}

/// Bounded byte alias.
pub type SmallByte = u8 where self < 128;

/// Global limit constant.
pub const u32 kLimit = 64;
)rhn";

		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		ASSERT_NE(parsed.module, nullptr);

		EXPECT_EQ(
			NormalizeDocumentation(source, parsed.module->doc),
			"Module overview.\n\nSecond paragraph with `code`."
		);

		auto doc_of = [&](std::string_view name) -> std::string
		{
			for (const auto& d: parsed.module->declarations)
			{
				if (d->function && d->function->name == name)
					return NormalizeDocumentation(source, d->doc);
				if (d->structure && d->structure->name == name)
					return NormalizeDocumentation(source, d->doc);
				if (d->enumeration && d->enumeration->name == name)
					return NormalizeDocumentation(source, d->doc);
				if (d->tagged_union && d->tagged_union->name == name)
					return NormalizeDocumentation(source, d->doc);
				if (d->type_alias && d->type_alias->name == name)
					return NormalizeDocumentation(source, d->doc);
				if (d->global && d->global->name == name)
					return NormalizeDocumentation(source, d->doc);
			}
			return "<missing>";
		};

		EXPECT_EQ(doc_of("add"), "Function doc line 1.\n  indented code line");
		EXPECT_EQ(doc_of("detached"), "");
		EXPECT_EQ(doc_of("banner"), "");
		EXPECT_EQ(doc_of("broken_by_comment"), "");
		EXPECT_EQ(doc_of("inside_block"), "");
		EXPECT_EQ(doc_of("after_trailing"), "");
		EXPECT_EQ(doc_of("Point"), "Point struct doc.");
		EXPECT_EQ(doc_of("Color"), "Color enum doc.");
		EXPECT_EQ(doc_of("Value"), "Value union doc.");
		EXPECT_EQ(doc_of("SmallByte"), "Bounded byte alias.");
		EXPECT_EQ(doc_of("kLimit"), "Global limit constant.");

		// Verify struct field, enum case, and union variant docs.
		for (const auto& d: parsed.module->declarations)
		{
			if (d->structure && d->structure->name == "Point")
			{
				ASSERT_EQ(d->structure->fields.size(), 2u);
				EXPECT_EQ(NormalizeDocumentation(source, d->structure->fields[0].doc), "X coordinate.");
				EXPECT_EQ(NormalizeDocumentation(source, d->structure->fields[1].doc), "Y coordinate.");
			}
			if (d->enumeration && d->enumeration->name == "Color")
			{
				ASSERT_EQ(d->enumeration->cases.size(), 2u);
				EXPECT_EQ(NormalizeDocumentation(source, d->enumeration->cases[0].doc), "Red channel.");
				EXPECT_EQ(NormalizeDocumentation(source, d->enumeration->cases[1].doc), "Blue channel.");
			}
			if (d->tagged_union && d->tagged_union->name == "Value")
			{
				ASSERT_EQ(d->tagged_union->variants.size(), 2u);
				EXPECT_EQ(NormalizeDocumentation(source, d->tagged_union->variants[0].doc), "Integer payload.");
				EXPECT_EQ(NormalizeDocumentation(source, d->tagged_union->variants[1].doc), "Empty payload.");
			}
		}

		// Anonymous module supports BOTH `//!` and `///` before first declaration.
		const std::string anon = "//! Anon mod.\n/// First fn.\npub void f() {}\n";
		ParseResult       ap   = Parser(anon).ParseModule();
		ASSERT_FALSE(HasErrors(ap.diagnostics));
		EXPECT_EQ(NormalizeDocumentation(anon, ap.module->doc), "Anon mod.");
		ASSERT_EQ(ap.module->declarations.size(), 1u);
		EXPECT_EQ(NormalizeDocumentation(anon, ap.module->declarations[0]->doc), "First fn.");
	}

	TEST(RheniumDocComments, FormatterPreservesDocSemanticsBlankLinesHardBreaksAndIdempotence)
	{
		const std::string source =
			"//! Module doc.\n"
			"\n"
			"/// Detached doc\n"
			"\n"
			"/// Attached line with hard break  \n"
			"///     indented example\n"
			"pub void f() {}\n"
			"void g() {} /* note */ /// trailing\n"
			"pub void h() {}\n";

		ParseResult p1 = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(p1.diagnostics));
		const std::string snap1 = CollectDocSnapshot(*p1.module, source);

		const std::string fmt1 = Formatter().Format(source, *p1.module);
		EXPECT_NE(fmt1.find("/// Attached line with hard break  \n"), std::string::npos);

		ParseResult p2 = Parser(fmt1).ParseModule();
		ASSERT_FALSE(HasErrors(p2.diagnostics));
		const std::string snap2 = CollectDocSnapshot(*p2.module, fmt1);
		EXPECT_EQ(snap1, snap2);

		const std::string fmt2 = Formatter().Format(fmt1, *p2.module);
		EXPECT_EQ(fmt1, fmt2);

		// Standalone CR input must also preserve doc attachment & format idempotently.
		const std::string cr_src = "/// Doc A\rpub void a() {}\r/// Detached\r\rpub void b() {}\r";
		ParseResult       cr_p1  = Parser(cr_src).ParseModule();
		ASSERT_FALSE(HasErrors(cr_p1.diagnostics));
		const std::string cr_fmt1 = Formatter().Format(cr_src, *cr_p1.module);
		ParseResult       cr_p2   = Parser(cr_fmt1).ParseModule();
		ASSERT_FALSE(HasErrors(cr_p2.diagnostics));
		EXPECT_EQ(CollectDocSnapshot(*cr_p1.module, cr_src), CollectDocSnapshot(*cr_p2.module, cr_fmt1));
		EXPECT_EQ(Formatter().Format(cr_fmt1, *cr_p2.module), cr_fmt1);
	}

	TEST(RheniumDocComments, InterfaceBytesStayInvariantAndCompanionRoundTrips)
	{
		const std::string src_plain = R"rhn(
module demo.math;
pub u32 clamp(u32 x, u32 hi)
ensures result <= hi
{
    return x > hi ? hi : x;
}
)rhn";
		const std::string src_docs = R"rhn(
//! Math helpers.
module demo.math;
/// Clamp `x` to `[0, hi]`.
pub u32 clamp(u32 x, u32 hi)
ensures result <= hi
{
    return x > hi ? hi : x;
}
)rhn";
		ParseResult p1 = Parser(src_plain).ParseModule();
		ParseResult p2 = Parser(src_docs).ParseModule();
		ASSERT_FALSE(HasErrors(p1.diagnostics));
		ASSERT_FALSE(HasErrors(p2.diagnostics));

		const InterfaceEmitResult i1 = SerializeModuleInterface(*p1.module);
		const InterfaceEmitResult i2 = SerializeModuleInterface(*p2.module);
		EXPECT_EQ(i1.interface_hash, i2.interface_hash);
		EXPECT_EQ(i1.bytes, i2.bytes);

		const std::vector<std::uint8_t> comp_bytes =
			SerializeModuleDocCompanion(*p2.module, src_docs, i2.interface_hash);
		std::string err;
		const auto  loaded = DeserializeModuleDocCompanion(comp_bytes.data(), comp_bytes.size(), err);
		ASSERT_TRUE(loaded.has_value()) << err;
		EXPECT_EQ(loaded->interface_hash, i2.interface_hash);
		EXPECT_EQ(loaded->module_name, "demo.math");
		EXPECT_EQ(loaded->module_documentation, "Math helpers.");
		ASSERT_EQ(loaded->item_documentation.count("clamp"), 1u);
		EXPECT_EQ(loaded->item_documentation.at("clamp"), "Clamp `x` to `[0, hi]`.");

		// EmitModuleDocIR captures contracts + docstrings cleanly.
		const std::string doc_ir = EmitModuleDocIR(*p2.module, src_docs);
		EXPECT_NE(doc_ir.find("RHNDOC1\n"), std::string::npos);
		EXPECT_NE(doc_ir.find("MODULE demo.math\n"), std::string::npos);
		EXPECT_NE(doc_ir.find("ENSURES result <= hi\n"), std::string::npos);
		EXPECT_NE(doc_ir.find("D|Clamp `x` to `[0, hi]`.\n"), std::string::npos);
	}

	TEST(RheniumDocComments, LspHoverShowsLocalWorkspaceAndBinaryCompanionDocs)
	{
		const fs::path tmp = fs::temp_directory_path() / "rhenium_doc_lsp_test";
		std::error_code ec;
		fs::remove_all(tmp, ec);
		fs::create_directories(tmp / "ifaces");

		// 1. Emit binary-only module (.rhi + .rhidoc) with NO .rhn source in search path.
		const std::string bin_src = R"rhn(//! Binary-only module docs.
module ext.binmod;

/// Doubles a bounded integer.
pub u32 twice(u32 x)
requires x <= 1000
{
    return x + x;
}
)rhn";
		CompileOptions copts;
		copts.input_name     = "binmod.rhn";
		copts.check_only     = false;
		copts.link           = false;
		copts.interface_path = (tmp / "ifaces" / "ext.binmod.rhi").string();
		const CompileResult cres = Compiler().Compile(bin_src, copts);
		ASSERT_FALSE(HasErrors(cres.diagnostics));
		ASSERT_TRUE(cres.interface_emitted);
		ASSERT_TRUE(fs::exists(tmp / "ifaces" / "ext.binmod.rhidoc"));

		// 2. Write a caller file using both local docs and the binary-only imported module.
		const std::string caller_src = R"rhn(import ext.binmod;

/// Local entry doc.
pub u32 run(u32 v)
requires v <= 1000
{
    return binmod.twice(v);
}
)rhn";
		const fs::path caller_path = tmp / "caller.rhn";
		{
			std::ofstream out(caller_path);
			out << caller_src;
		}
		const std::string caller_uri = "file://" + caller_path.string();

		std::string input;
		input += FrameLsp({
			{"jsonrpc", "2.0"},
			{"id", 1},
			{"method", "initialize"},
			{"params", {{"rootUri", "file://" + tmp.string()}}}
		});
		input += FrameLsp({
			{"jsonrpc", "2.0"},
			{"method", "textDocument/didOpen"},
			{"params", {{"textDocument", {{"uri", caller_uri}, {"languageId", "rhenium"}, {"version", 1}, {"text", caller_src}}}}}
		});
		// Hover on local `run` (line 3, col 9)
		input += FrameLsp({
			{"jsonrpc", "2.0"},
			{"id", 2},
			{"method", "textDocument/hover"},
			{"params", {{"textDocument", {{"uri", caller_uri}}}, {"position", {{"line", 3}, {"character", 9}}}}}
		});
		// Hover on imported `twice` (line 6, col 19)
		input += FrameLsp({
			{"jsonrpc", "2.0"},
			{"id", 3},
			{"method", "textDocument/hover"},
			{"params", {{"textDocument", {{"uri", caller_uri}}}, {"position", {{"line", 6}, {"character", 19}}}}}
		});
		// Hover on imported module `ext.binmod` (line 0, col 10)
		input += FrameLsp({
			{"jsonrpc", "2.0"},
			{"id", 4},
			{"method", "textDocument/hover"},
			{"params", {{"textDocument", {{"uri", caller_uri}}}, {"position", {{"line", 0}, {"character", 10}}}}}
		});
		input += FrameLsp({{"jsonrpc", "2.0"}, {"id", 5}, {"method", "shutdown"}, {"params", nullptr}});
		input += FrameLsp({{"jsonrpc", "2.0"}, {"method", "exit"}, {"params", nullptr}});

		std::istringstream in(input);
		std::ostringstream out;
		LspOptions         lopts;
		lopts.module_paths.push_back((tmp / "ifaces").string());
		ASSERT_EQ(RunLspServer(in, out, lopts), 0);

		const std::vector<json> responses = ParseLspResponses(out.str());
		auto find_hover = [&](int id) -> std::string
		{
			for (const json& msg: responses)
				if (msg.Contains("id") && msg["id"] == id && msg.Contains("result")
				    && msg["result"].IsObject() && msg["result"].Contains("contents"))
					return msg["result"]["contents"].Value("value", "");
			return "";
		};

		EXPECT_NE(find_hover(2).find("Local entry doc."), std::string::npos);
		EXPECT_NE(find_hover(3).find("Doubles a bounded integer."), std::string::npos);
		EXPECT_NE(find_hover(4).find("Binary-only module docs."), std::string::npos);

		fs::remove_all(tmp, ec);
	}

	TEST(RheniumDocComments, PrecedenceAwareDocIrSeparateMemberDocsFormFeedAndDeletedSourceDocs)
	{
		// 1. Precedence-aware array extent, comment inside multiline contract, separate MEMBER_DOC.
		const std::string src = R"rhn(//! Module header.
module demo.hardened;

/// Bounded struct.
pub struct S {
    /// Array with parenthesized extent.
    u8[(1 + 2) * 3] arr;
}

/// Checked fn with multiline commented contract and stack limit.
pub u32 check_it(u32 x)
requires x < 50 // inline note
      && x > 1
ensures forall (u32 i in 0 ..= 3) i <= 3
stack_limit 512
{
    return x;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string ir = EmitModuleDocIR(*parsed.module, src);
		EXPECT_NE(ir.find("MEMBER u8[(1 + 2) * 3] arr\n"), std::string::npos) << ir;
		EXPECT_NE(ir.find("MEMBER_DOC Array with parenthesized extent.\n"), std::string::npos) << ir;
		EXPECT_NE(ir.find("REQUIRES x < 50 && x > 1\n"), std::string::npos) << ir;
		EXPECT_EQ(ir.find("inline note"), std::string::npos) << ir;
		EXPECT_NE(ir.find("ENSURES forall (u32 i in 0 ..= 3) i <= 3\n"), std::string::npos) << ir;
		EXPECT_NE(ir.find("STACK_LIMIT 512\n"), std::string::npos) << ir;
		EXPECT_NE(ir.find("RHNDOC_END\n"), std::string::npos) << ir;

		// 2. Form-feed line whitespace preserves doc attachment across formatting.
		const std::string ff_src = "/// Doc line\n\f\npub u8 f(u8 x) { return x; }\n";
		ParseResult ff_parsed = Parser(ff_src).ParseModule();
		ASSERT_FALSE(HasErrors(ff_parsed.diagnostics));
		const bool attached_before = !ff_parsed.module->declarations[0]->doc.Empty();
		const std::string ff_fmt = Formatter().Format(ff_src, *ff_parsed.module);
		ParseResult ff_after = Parser(ff_fmt).ParseModule();
		ASSERT_FALSE(HasErrors(ff_after.diagnostics));
		EXPECT_EQ(!ff_after.module->declarations[0]->doc.Empty(), attached_before);

		// 3. Deleting docstrings in workspace source suppresses stale `.rhidoc` fallback in LSP.
		const fs::path tmp = fs::temp_directory_path() / "rhenium_doc_delete_lsp_test";
		std::error_code ec;
		fs::remove_all(tmp, ec);
		fs::create_directories(tmp / "ifaces");
		const std::string orig_mod = R"rhn(//! Stale module doc.
module ext.live;

/// Stale fn doc.
pub u32 ping(u32 x) { return x; }
)rhn";
		CompileOptions copts;
		copts.input_name     = "live.rhn";
		copts.check_only     = false;
		copts.link           = false;
		copts.interface_path = (tmp / "ifaces" / "ext.live.rhi").string();
		const CompileResult cres = Compiler().Compile(orig_mod, copts);
		ASSERT_FALSE(HasErrors(cres.diagnostics));

		// Write updated workspace source with ALL doc comments deleted (keeping original .rhi/.rhidoc).
		const std::string stripped_mod = "module ext.live;\n\npub u32 ping(u32 x) { return x; }\n";
		const fs::path mod_path = tmp / "live.rhn";
		{
			std::ofstream out(mod_path);
			out << stripped_mod;
		}
		const std::string caller_src = "import ext.live;\npub u32 f(u32 v) { return live.ping(v); }\n";
		const fs::path caller_path = tmp / "caller.rhn";
		{
			std::ofstream out(caller_path);
			out << caller_src;
		}
		const std::string caller_uri = "file://" + caller_path.string();
		std::string lsp_in;
		lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 1}, {"method", "initialize"}, {"params", {{"rootUri", "file://" + tmp.string()}}}});
		lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"method", "textDocument/didOpen"}, {"params", {{"textDocument", {{"uri", caller_uri}, {"languageId", "rhenium"}, {"version", 1}, {"text", caller_src}}}}}});
		lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 2}, {"method", "textDocument/hover"}, {"params", {{"textDocument", {{"uri", caller_uri}}}, {"position", {{"line", 0}, {"character", 12}}}}}});
		lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 3}, {"method", "textDocument/hover"}, {"params", {{"textDocument", {{"uri", caller_uri}}}, {"position", {{"line", 1}, {"character", 32}}}}}});
		lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 4}, {"method", "shutdown"}, {"params", nullptr}});
		lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"method", "exit"}, {"params", nullptr}});
		std::istringstream in(lsp_in);
		std::ostringstream out;
		LspOptions lopts;
		lopts.module_paths.push_back((tmp / "ifaces").string());
		ASSERT_EQ(RunLspServer(in, out, lopts), 0);
		const std::vector<json> responses = ParseLspResponses(out.str());
		auto find_hover = [&](int id) -> std::string
		{
			for (const json& msg: responses)
				if (msg.Contains("id") && msg["id"] == id && msg.Contains("result")
				    && msg["result"].IsObject() && msg["result"].Contains("contents"))
					return msg["result"]["contents"].Value("value", "");
			return "";
		};
		EXPECT_EQ(find_hover(2).find("Stale module doc."), std::string::npos);
		EXPECT_EQ(find_hover(3).find("Stale fn doc."), std::string::npos);
		fs::remove_all(tmp, ec);
	}

	TEST(RheniumDocComments, LeadingSpdxAndLicenseHeadersPreserveModuleDocsAcrossDocIrLspAndFormatter)
	{
		// 1. SPDX header on line 1 + `//!` immediately on line 2.
		const std::string spdx_immediate =
			"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
			"//! Module doc right after SPDX.\n"
			"module demo.spdx_imm;\n"
			"\n"
			"/// Public identity.\n"
			"pub u32 id(u32 x) { return x; }\n";

		// 2. Multi-line license header + blank line + multi-line `//!`.
		const std::string multiline_license =
			"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
			"// Copyright (c) 2026 Rhenium Contributors\n"
			"\n"
			"//! Multi-line module overview.\n"
			"//!\n"
			"//! Second paragraph.\n"
			"module demo.spdx_multi;\n"
			"\n"
			"pub u32 id(u32 x) { return x; }\n";

		// 3. Block-comment license header + blank line + `//!`.
		const std::string block_license =
			"/*\n"
			" * SPDX-License-Identifier: Apache-2.0 OR MIT\n"
			" * Copyright (c) 2026 Rhenium Contributors\n"
			" */\n"
			"\n"
			"//! Module doc after block license.\n"
			"module demo.spdx_block;\n"
			"\n"
			"pub u32 id(u32 x) { return x; }\n";

		// 4. `//!` on line 1 + `// SPDX...` after `//!` (immediately and after a blank line).
		const std::string doc_before_spdx =
			"//! Module doc before SPDX.\n"
			"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
			"module demo.spdx_after;\n"
			"\n"
			"pub u32 id(u32 x) { return x; }\n";

		const std::string doc_blank_spdx =
			"//! Module doc before blank + SPDX.\n"
			"\n"
			"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
			"module demo.spdx_blank_after;\n"
			"\n"
			"pub u32 id(u32 x) { return x; }\n";

		// 5. Anonymous module with leading SPDX + `//!` + `///` before first declaration.
		const std::string anon_spdx =
			"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
			"//! Anonymous module doc.\n"
			"/// First fn doc.\n"
			"pub u32 id(u32 x) { return x; }\n";

		// 5b. Inline `//!` after block comment followed by genuine standalone `//!`.
		const std::string after_inline_mod_doc =
			"/* SPDX-License-Identifier: Apache-2.0 OR MIT */ //! inline note\n"
			"//! Genuine standalone module doc.\n"
			"module demo.after_inline_mod;\n"
			"\n"
			"pub u32 id(u32 x) { return x; }\n";

		struct PositiveCase
		{
			const char* name;
			std::string source;
			std::string expected_mod_doc;
			std::string expected_ir_line;
			bool        expect_blank_before_mod_doc;
		};
		const std::vector<PositiveCase> cases{
			{"spdx_immediate", spdx_immediate, "Module doc right after SPDX.", "D|Module doc right after SPDX.\n", false},
			{"multiline_license", multiline_license, "Multi-line module overview.\n\nSecond paragraph.", "D|Multi-line module overview.\nD|\nD|Second paragraph.\n", true},
			{"block_license", block_license, "Module doc after block license.", "D|Module doc after block license.\n", true},
			{"doc_before_spdx", doc_before_spdx, "Module doc before SPDX.", "D|Module doc before SPDX.\n", false},
			{"doc_blank_spdx", doc_blank_spdx, "Module doc before blank + SPDX.", "D|Module doc before blank + SPDX.\n", false},
			{"anon_spdx", anon_spdx, "Anonymous module doc.", "D|Anonymous module doc.\n", false},
			{"after_inline_mod_doc", after_inline_mod_doc, "Genuine standalone module doc.", "D|Genuine standalone module doc.\n", false},
		};

		ScopedTempDir  temp_dir;
		const fs::path tmp = temp_dir.Path();
		fs::create_directories(tmp / "ifaces");

		for (const PositiveCase& tc: cases)
		{
			SCOPED_TRACE(tc.name);
			ParseResult parsed = Parser(tc.source).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			ASSERT_NE(parsed.module, nullptr);
			EXPECT_EQ(NormalizeDocumentation(tc.source, parsed.module->doc), tc.expected_mod_doc);
			if (std::string(tc.name) == "anon_spdx")
			{
				ASSERT_EQ(parsed.module->declarations.size(), 1u);
				EXPECT_EQ(
					NormalizeDocumentation(tc.source, parsed.module->declarations[0]->doc),
					"First fn doc."
				);
			}

			// Verify `--check --emit-doc-ir=...` (Compiler::Compile) emits module doc.
			const fs::path ir_path = tmp / (std::string(tc.name) + ".docir");
			CompileOptions copts;
			copts.input_name  = std::string(tc.name) + ".rhn";
			copts.check_only  = true;
			copts.link        = false;
			copts.doc_ir_path = ir_path.string();
			const CompileResult cres = Compiler().Compile(tc.source, copts);
			ASSERT_FALSE(HasErrors(cres.diagnostics));
			ASSERT_TRUE(fs::exists(ir_path));
			std::ifstream ir_in(ir_path);
			const std::string ir((std::istreambuf_iterator<char>(ir_in)), {});
			const std::string expected_block = "DOC_BEGIN\n" + tc.expected_ir_line + "DOC_END\n";
			const std::size_t mod_pos        = ir.find("MODULE ");
			const std::size_t item_pos       = ir.find("ITEM_BEGIN\n");
			const std::size_t doc_pos        = ir.find(expected_block);
			ASSERT_NE(mod_pos, std::string::npos) << ir;
			ASSERT_NE(item_pos, std::string::npos) << ir;
			ASSERT_NE(doc_pos, std::string::npos) << ir;
			EXPECT_GT(doc_pos, mod_pos);
			EXPECT_LT(doc_pos, item_pos);

			// Verify `rhenium-fmt` preserves both SPDX header and `//!` doc semantics idempotently.
			const std::string snap1 = CollectDocSnapshot(*parsed.module, tc.source);
			const std::string fmt1  = Formatter().Format(tc.source, *parsed.module);
			EXPECT_NE(fmt1.find("SPDX-License-Identifier: Apache-2.0 OR MIT"), std::string::npos)
				<< fmt1;
			EXPECT_NE(fmt1.find("//!"), std::string::npos) << fmt1;
			if (tc.expect_blank_before_mod_doc)
			{
				EXPECT_NE(fmt1.find("\n\n//!"), std::string::npos) << fmt1;
			}

			ParseResult reparsed = Parser(fmt1).ParseModule();
			ASSERT_FALSE(HasErrors(reparsed.diagnostics)) << fmt1;
			EXPECT_EQ(CollectDocSnapshot(*reparsed.module, fmt1), snap1);
			const std::string fmt2 = Formatter().Format(fmt1, *reparsed.module);
			EXPECT_EQ(fmt1, fmt2);
		}

		// 5c. Comment-only EOF file (no module/declarations) preserves SPDX + `//!` doc.
		{
			const std::string eof_doc =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"\n"
				"//! Comment-only module doc.\n";
			ParseResult p = Parser(eof_doc).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			EXPECT_EQ(NormalizeDocumentation(eof_doc, p.module->doc), "Comment-only module doc.");
			const std::string ir = EmitModuleDocIR(*p.module, eof_doc);
			EXPECT_NE(
				ir.find("MODULE anonymous\nDOC_BEGIN\nD|Comment-only module doc.\nDOC_END\nRHNDOC_END\n"),
				std::string::npos
			) << ir;
			const std::string fmt1 = Formatter().Format(eof_doc, *p.module);
			EXPECT_EQ(fmt1, eof_doc);
			ParseResult p2 = Parser(fmt1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_EQ(Formatter().Format(fmt1, *p2.module), fmt1);
		}

		// 6. Negative cases: `//!` after `module ...;`, after declarations / mid-file, after `///`
		//    (standalone or inline after `/* ... */`), inline after `/* ... */`, or in a second
		//    disconnected `//!` block must NOT mis-attach, even across two formatting passes.
		auto verify_format_invariant = [&](const std::string& src)
		{
			ParseResult p1 = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			const std::string snap1 = CollectDocSnapshot(*p1.module, src);
			const std::string ir1   = EmitModuleDocIR(*p1.module, src);
			const std::string fmt1  = Formatter().Format(src, *p1.module);
			ParseResult       p2    = Parser(fmt1).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics)) << fmt1;
			EXPECT_EQ(CollectDocSnapshot(*p2.module, fmt1), snap1) << fmt1;
			EXPECT_EQ(EmitModuleDocIR(*p2.module, fmt1), ir1) << fmt1;
			const std::string fmt2 = Formatter().Format(fmt1, *p2.module);
			EXPECT_EQ(fmt1, fmt2);
		};
		{
			const std::string after_module =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"module demo.after_mod;\n"
				"//! Must not attach after module declaration.\n"
				"pub u32 f() { return 0; }\n";
			ParseResult p = Parser(after_module).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			EXPECT_TRUE(p.module->doc.Empty());
			ASSERT_EQ(p.module->declarations.size(), 1u);
			EXPECT_TRUE(p.module->declarations[0]->doc.Empty());
			verify_format_invariant(after_module);
		}
		{
			const std::string mid_file =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"pub u32 first() { return 1; }\n"
				"//! Must not attach mid-file.\n"
				"pub u32 second() { return 2; }\n";
			ParseResult p = Parser(mid_file).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			EXPECT_TRUE(p.module->doc.Empty());
			ASSERT_EQ(p.module->declarations.size(), 2u);
			EXPECT_TRUE(p.module->declarations[0]->doc.Empty());
			EXPECT_TRUE(p.module->declarations[1]->doc.Empty());
			verify_format_invariant(mid_file);

			// Calling FindLeadingDocumentation(later_token, DocKind::Module, ...) directly on the
			// `pub` token whose leading_trivia actually contains `//!` must reject non-zero offsets.
			Lexer lexer(mid_file);
			Token tok = lexer.Next();
			while (tok.kind != TokenKind::End
			       && tok.leading_trivia.find("//!") == std::string_view::npos)
				tok = lexer.Next();
			ASSERT_EQ(tok.kind, TokenKind::KwPub);
			ASSERT_NE(tok.leading_trivia.find("//!"), std::string_view::npos);
			ASSERT_NE(tok.leading_trivia.data(), mid_file.data());
			EXPECT_TRUE(FindLeadingDocumentation(tok, DocKind::Module, mid_file).Empty());
		}
		{
			const std::string item_doc_before_mod_doc =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"/// Outer item doc before inner module doc.\n"
				"//! Should not claim module doc after `///`.\n"
				"pub u32 f() { return 0; }\n";
			ParseResult p = Parser(item_doc_before_mod_doc).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			EXPECT_TRUE(p.module->doc.Empty());
			ASSERT_EQ(p.module->declarations.size(), 1u);
			EXPECT_TRUE(p.module->declarations[0]->doc.Empty());
			verify_format_invariant(item_doc_before_mod_doc);
		}
		{
			const std::string inline_item_doc_before_mod_doc =
				"/* license */ /// Item marker after block comment.\n"
				"//! Must not attach after inline `///`.\n"
				"module demo.after_inline_item;\n"
				"pub u32 f() { return 0; }\n";
			ParseResult p = Parser(inline_item_doc_before_mod_doc).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			EXPECT_TRUE(p.module->doc.Empty());
			verify_format_invariant(inline_item_doc_before_mod_doc);
		}
		{
			const std::string inline_after_block =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"/* note */ //! inline trailing must not attach\n"
				"module demo.inline_doc;\n"
				"pub u32 f() { return 0; }\n";
			ParseResult p = Parser(inline_after_block).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			EXPECT_TRUE(p.module->doc.Empty());
			verify_format_invariant(inline_after_block);
		}
		{
			const std::string split_blocks =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"//! First module doc block.\n"
				"// Separator comment.\n"
				"//! Second block ignored.\n"
				"module demo.split;\n";
			ParseResult p = Parser(split_blocks).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			EXPECT_EQ(NormalizeDocumentation(split_blocks, p.module->doc), "First module doc block.");
			verify_format_invariant(split_blocks);
		}

		// 7. `.rhidoc` companion and `rhenium-lsp` hover (imported + local module declaration,
		//    including when the module name matches a builtin) preserve module doc after SPDX.
		{
			const std::string mod_src =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"// Copyright (c) 2026 Rhenium Contributors\n"
				"\n"
				"//! SPDX-prefixed binary module doc.\n"
				"module ext.spdxmod;\n"
				"\n"
				"/// Increment by one.\n"
				"pub u32 inc(u32 x) requires x < 1000 { return x + 1; }\n";
			CompileOptions copts;
			copts.input_name     = "spdxmod.rhn";
			copts.check_only     = false;
			copts.link           = false;
			copts.interface_path = (tmp / "ifaces" / "ext.spdxmod.rhi").string();
			const CompileResult cres = Compiler().Compile(mod_src, copts);
			ASSERT_FALSE(HasErrors(cres.diagnostics));
			ASSERT_TRUE(fs::exists(tmp / "ifaces" / "ext.spdxmod.rhidoc"));

			const std::string caller_src =
				"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
				"//! Local builtin-named module doc.\n"
				"module load_le32;\n"
				"import ext.spdxmod;\n"
				"pub u32 run(u32 x) requires x < 1000 { return spdxmod.inc(x); }\n";
			const fs::path caller_path = tmp / "caller_spdx.rhn";
			{
				std::ofstream out(caller_path);
				out << caller_src;
			}
			const std::string caller_uri = "file://" + caller_path.string();
			std::string lsp_in;
			lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 1}, {"method", "initialize"}, {"params", {{"rootUri", "file://" + tmp.string()}}}});
			lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"method", "textDocument/didOpen"}, {"params", {{"textDocument", {{"uri", caller_uri}, {"languageId", "rhenium"}, {"version", 1}, {"text", caller_src}}}}}});
			// Hover on imported `ext.spdxmod` (line 3, col 12)
			lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 2}, {"method", "textDocument/hover"}, {"params", {{"textDocument", {{"uri", caller_uri}}}, {"position", {{"line", 3}, {"character", 12}}}}}});
			// Hover on local `module load_le32;` (line 2, col 9) — must show local module doc, not builtin!
			lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 3}, {"method", "textDocument/hover"}, {"params", {{"textDocument", {{"uri", caller_uri}}}, {"position", {{"line", 2}, {"character", 9}}}}}});
			lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"id", 4}, {"method", "shutdown"}, {"params", nullptr}});
			lsp_in += FrameLsp({{"jsonrpc", "2.0"}, {"method", "exit"}, {"params", nullptr}});
			std::istringstream in(lsp_in);
			std::ostringstream out;
			LspOptions lopts;
			lopts.module_paths.push_back((tmp / "ifaces").string());
			ASSERT_EQ(RunLspServer(in, out, lopts), 0);
			const std::vector<json> responses = ParseLspResponses(out.str());
			auto hover_for = [&](int id) -> std::string
			{
				for (const json& msg: responses)
					if (msg.Contains("id") && msg["id"] == id && msg.Contains("result")
					    && msg["result"].IsObject() && msg["result"].Contains("contents"))
						return msg["result"]["contents"].Value("value", "");
				return "";
			};
			EXPECT_NE(hover_for(2).find("SPDX-prefixed binary module doc."), std::string::npos)
				<< hover_for(2);
			EXPECT_NE(hover_for(3).find("module load_le32"), std::string::npos) << hover_for(3);
			EXPECT_NE(hover_for(3).find("Local builtin-named module doc."), std::string::npos)
				<< hover_for(3);
		}
	}
}  // namespace
