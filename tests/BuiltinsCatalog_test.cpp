#include "Json.h"
#include "LSP.h"
#include "Parser.h"
#include "Semantics.h"
#include "StandardLibrary.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <gtest/gtest.h>

#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace
{
	using namespace Rhenium;
	using json = Rhenium::JsonValue;

	std::string ReadWholeFile(const std::string& rel_path)
	{
		std::vector<std::string> candidates;
		if (const char* root = std::getenv("RHENIUM_RESOURCE_ROOT");
		    root != nullptr && root[0] != '\0')
		{
			std::string prefix(root);
			if (prefix.back() != '/')
				prefix.push_back('/');
			candidates.push_back(prefix + rel_path);
		}
		candidates.push_back(rel_path);
		for (const std::string& candidate: candidates)
		{
			std::ifstream in(candidate, std::ios::binary);
			if (in)
			{
				std::ostringstream ss;
				ss << in.rdbuf();
				return ss.str();
			}
		}
		ADD_FAILURE() << "cannot open resource: " << rel_path;
		return {};
	}

	std::string Trim(std::string_view s)
	{
		std::size_t a = 0;
		while (a < s.size() && (s[a] == ' ' || s[a] == '\t' || s[a] == '\r' || s[a] == '\n'))
			++a;
		std::size_t b = s.size();
		while (b > a && (s[b - 1] == ' ' || s[b - 1] == '\t' || s[b - 1] == '\r' || s[b - 1] == '\n'))
			--b;
		return std::string(s.substr(a, b - a));
	}

	std::string EscapeCString(std::string_view s)
	{
		std::string out = "\"";
		for (char c: s)
		{
			if (c == '\\')
				out += "\\\\";
			else if (c == '"')
				out += "\\\"";
			else
				out.push_back(c);
		}
		out.push_back('"');
		return out;
	}

	struct DefRecord
	{
		std::unordered_map<std::string, std::string> fields;
		std::vector<std::pair<std::string, std::string>> examples; // (mode, code)
	};

	std::vector<DefRecord> ParseBuiltinsDef(const std::string& text)
	{
		std::vector<DefRecord> records;
		DefRecord              cur;
		bool                   have_cur = false;
		bool                   in_ex    = false;
		std::string            ex_mode;
		std::string            ex_code;

		std::istringstream in(text);
		std::string        raw;
		while (std::getline(in, raw))
		{
			if (!raw.empty() && raw.back() == '\r')
				raw.pop_back();
			const std::string t = Trim(raw);
			if (in_ex)
			{
				if (t == "example_end")
				{
					cur.examples.emplace_back(ex_mode, ex_code);
					in_ex = false;
				}
				else
				{
					ex_code += raw;
					ex_code.push_back('\n');
				}
				continue;
			}
			if (t.empty() || t[0] == '#')
				continue;
			if (t == "[[builtin]]")
			{
				if (have_cur)
					records.push_back(std::move(cur));
				cur      = DefRecord{};
				have_cur = true;
				continue;
			}
			if (have_cur && t.rfind("example_begin", 0) == 0)
			{
				in_ex   = true;
				ex_mode = Trim(std::string_view(t).substr(13));
				ex_code.clear();
				continue;
			}
			if (have_cur)
			{
				const std::size_t eq = t.find('=');
				if (eq != std::string::npos)
					cur.fields[Trim(std::string_view(t).substr(0, eq))] =
						Trim(std::string_view(t).substr(eq + 1));
			}
		}
		if (have_cur)
			records.push_back(std::move(cur));
		return records;
	}

	bool ProvesCleanly(const std::string& source)
	{
		ParseResult parsed = Parser(source).ParseModule();
		if (!parsed.module || HasErrors(parsed.diagnostics))
			return false;
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		if (HasErrors(sem.diagnostics))
			return false;
		VerificationBuildResult vir = BuildVerificationIR(*parsed.module, sem);
		if (HasErrors(vir.diagnostics))
			return false;
		VerificationProofResult proof = ProveVerificationIR(vir.module);
		return !HasErrors(proof.diagnostics) && proof.unresolved_count == 0;
	}

	TEST(RheniumBuiltinsCatalog, GeneratedIncMatchesSpecByteForByteAndHasNoDrift)
	{
		const std::string def_text = ReadWholeFile("spec/builtins.def");
		const std::string inc_text = ReadWholeFile("include/generated/BuiltinsCatalog.inc");
		const std::vector<DefRecord> records = ParseBuiltinsDef(def_text);
		ASSERT_EQ(records.size(), 140u);

		std::unordered_set<std::string> ids;
		std::unordered_set<std::string> names;
		std::size_t                     n_intr = 0, n_pure = 0, n_io = 0, n_type = 0, n_res = 0;

		std::ostringstream gen;
		gen << "// AUTO-GENERATED FROM spec/builtins.def — DO NOT EDIT BY HAND.\n"
		    << "// Regenerate via `rhenium-doc --emit-builtins-inc spec/builtins.def include/generated/BuiltinsCatalog.inc`.\n\n"
		    << "#ifndef RHN_INTRINSIC\n"
		    << "#define RHN_INTRINSIC(id, name, category, signature, is_pure, is_unsafe, summary)\n"
		    << "#endif\n"
		    << "#ifndef RHN_HOSTED_IO\n"
		    << "#define RHN_HOSTED_IO(id, name, signature, summary, writes_stderr, appends_newline)\n"
		    << "#endif\n"
		    << "#ifndef RHN_TYPE\n"
		    << "#define RHN_TYPE(id, name, signature, summary)\n"
		    << "#endif\n"
		    << "#ifndef RHN_RESERVED\n"
		    << "#define RHN_RESERVED(id, name)\n"
		    << "#endif\n\n";

		for (const DefRecord& r: records)
		{
			ASSERT_EQ(r.fields.count("id"), 1u);
			ASSERT_EQ(r.fields.count("name"), 1u);
			ASSERT_EQ(r.fields.count("kind"), 1u);
			ASSERT_EQ(r.fields.count("summary"), 1u);
			const std::string& id   = r.fields.at("id");
			const std::string& name = r.fields.at("name");
			const std::string& kind = r.fields.at("kind");
			EXPECT_TRUE(ids.insert(id).second) << "duplicate builtin id: " << id;
			EXPECT_TRUE(names.insert(name).second) << "duplicate builtin name: " << name;

			if (kind == "intrinsic")
			{
				++n_intr;
				ASSERT_EQ(r.fields.count("category"), 1u) << name;
				ASSERT_EQ(r.fields.count("signature"), 1u) << name;
				ASSERT_EQ(r.fields.count("pure"), 1u) << name;
				ASSERT_EQ(r.fields.count("unsafe"), 1u) << name;
				ASSERT_EQ(r.fields.count("obligations"), 1u) << name;
				ASSERT_EQ(r.fields.count("secret"), 1u) << name;
				ASSERT_EQ(r.fields.count("x86_64"), 1u) << name;
				ASSERT_EQ(r.fields.count("aarch64"), 1u) << name;
				if (r.fields.at("pure") == "true")
					++n_pure;
				gen << "RHN_INTRINSIC(" << id << ", " << EscapeCString(name) << ", "
				    << EscapeCString(r.fields.at("category")) << ", "
				    << EscapeCString(r.fields.at("signature")) << ", " << r.fields.at("pure")
				    << ", " << r.fields.at("unsafe") << ", "
				    << EscapeCString(r.fields.at("summary")) << ")\n";
			}
			else if (kind == "hosted_io")
			{
				++n_io;
				gen << "RHN_HOSTED_IO(" << id << ", " << EscapeCString(name) << ", "
				    << EscapeCString(r.fields.at("signature")) << ", "
				    << EscapeCString(r.fields.at("summary")) << ", " << r.fields.at("stderr")
				    << ", " << r.fields.at("newline") << ")\n";
			}
			else if (kind == "type")
			{
				++n_type;
				gen << "RHN_TYPE(" << id << ", " << EscapeCString(name) << ", "
				    << EscapeCString(r.fields.at("signature")) << ", "
				    << EscapeCString(r.fields.at("summary")) << ")\n";
			}
			else if (kind == "reserved")
			{
				++n_res;
				gen << "RHN_RESERVED(" << id << ", " << EscapeCString(name) << ")\n";
			}
			else
				FAIL() << "unexpected kind: " << kind;
		}
		gen << "\n#undef RHN_INTRINSIC\n#undef RHN_HOSTED_IO\n#undef RHN_TYPE\n#undef RHN_RESERVED\n";

		EXPECT_EQ(n_intr, 99u);
		EXPECT_EQ(n_pure, 78u);
		EXPECT_EQ(n_io, 4u);
		EXPECT_EQ(n_type, 33u);
		EXPECT_EQ(n_res, 4u);
		EXPECT_EQ(gen.str(), inc_text)
			<< "include/generated/BuiltinsCatalog.inc is stale relative to spec/builtins.def";

		// Every `example_begin check` inside spec/builtins.def MUST prove cleanly!
		std::size_t checked_examples = 0;
		for (const DefRecord& r: records)
		{
			for (const auto& [mode, code]: r.examples)
			{
				if (mode == "check")
				{
					++checked_examples;
					EXPECT_TRUE(ProvesCleanly(code))
						<< "spec/builtins.def example failed for builtin " << r.fields.at("name")
						<< ":\n"
						<< code;
				}
			}
		}
		EXPECT_GE(checked_examples, 10u);
	}

	TEST(RheniumBuiltinsCatalog, CompilerSignaturesMatchCatalogAndLspHover)
	{
		// Permanent regressions for the 3 signature drifts caught during catalog audit:
		// 1. rotl64 / rotr64 take `u32 shift`, NOT `u64 shift`.
		EXPECT_TRUE(ProvesCleanly("u64 f(u64 x, u32 k) requires k < 64 { return rotl64(x, k); }\n"));
		EXPECT_TRUE(ProvesCleanly("u64 f(u64 x, u32 k) requires k < 64 { return rotr64(x, k); }\n"));
		EXPECT_FALSE(ProvesCleanly("u64 f(u64 x, u64 k) requires k < 64 { return rotl64(x, k); }\n"));
		EXPECT_FALSE(ProvesCleanly("u64 f(u64 x, u64 k) requires k < 64 { return rotr64(x, k); }\n"));

		// 2. clmul_u64x2 takes `u32 imm` in {0x00, 0x01, 0x10, 0x11}.
		EXPECT_TRUE(ProvesCleanly("u64x2 f(u64x2 a, u64x2 b) { return clmul_u64x2(a, b, 0x11); }\n"));
		EXPECT_FALSE(ProvesCleanly("u64x2 f(u64x2 a, u64x2 b) { return clmul_u64x2(a, b, 0x02); }\n"));

		// 3. Hosted I/O & reserved runtime names match StandardLibrary.h.
		EXPECT_TRUE(IsHostedIOFunction("write_stdout"));
		EXPECT_TRUE(IsHostedIOFunction("eprint"));
		EXPECT_TRUE(IsRuntimeReservedName("calloc"));
		EXPECT_TRUE(IsRuntimeReservedName("abort"));
		EXPECT_FALSE(IsRuntimeReservedName("vload"));

		// 4. LSP hover on `rotl64` now reflects the corrected signature `u64 rotl64(u64 x, u32 shift)`.
		LspSession session(false);
		const std::string uri = "file:///catalog_probe.rhn";
		const std::string src = "u64 f(u64 x, u32 k) requires k < 64 { return rotl64(x, k); }\n";
		(void)session.HandleMessage(
			json{{"jsonrpc", "2.0"}, {"id", 1}, {"method", "initialize"}, {"params", json::Object()}}
				.Dump()
		);
		(void)session.HandleMessage(
			json{{"jsonrpc", "2.0"},
			     {"method", "textDocument/didOpen"},
			     {"params",
			      {{"textDocument",
			        {{"uri", uri}, {"languageId", "rhenium"}, {"version", 1}, {"text", src}}}}}}
				.Dump()
		);
		const std::string raw = session.HandleMessage(
			json{{"jsonrpc", "2.0"},
			     {"id", 2},
			     {"method", "textDocument/hover"},
			     {"params",
			      {{"textDocument", {{"uri", uri}}}, {"position", {{"line", 0}, {"character", 47}}}}}}
				.Dump()
		);
		EXPECT_NE(raw.find("u64 rotl64(u64 x, u32 shift)"), std::string::npos) << raw;
	}

	TEST(RheniumBuiltinsCatalog, ShadowedPureBuiltinDoesNotInheritPurityAndCTypeCastsArePure)
	{
		// P0 regression: a user-defined impure function shadowing `ctz32` must NOT inherit
		// builtin purity inside a `requires` contract!
		const std::string shadowed_impure = R"rhn(
u32 ctz32(u32 x) {
    print(b"side effect");
    return x;
}

bool pred(u32 x) {
    return ctz32(x) == 0;
}

u32 use_it(u32 x)
requires pred(x)
{
    return x;
}
)rhn";
		EXPECT_FALSE(ProvesCleanly(shadowed_impure));

		// P2 regression: C numeric alias casts (e.g. `c_uint(x)`) are pure inside contracts.
		const std::string c_cast_pure = R"rhn(
bool is_zero_c(u32 x) {
    return c_uint(x) == 0;
}

u32 ok(u32 x)
requires is_zero_c(x)
{
    return x;
}
)rhn";
		EXPECT_TRUE(ProvesCleanly(c_cast_pure));
	}
}  // namespace
