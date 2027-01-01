#include "Json.h"
#include "LSP.h"
#include "ModuleInterface.h"
#include "Parser.h"
#include "Semantics.h"
#include "StandardLibrary.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace
{
	namespace fs = std::filesystem;
	using namespace Rhenium;
	using json = Rhenium::JsonValue;

	fs::path FindResource(const std::string& rel_path)
	{
		if (rel_path == "gen_builtins")
		{
			if (const char* env_bin = std::getenv("RHENIUM_GEN_BUILTINS");
			    env_bin != nullptr && env_bin[0] != '\0' && fs::exists(env_bin))
				return fs::path(env_bin);
		}
		std::vector<fs::path> candidates;
		if (const char* root = std::getenv("RHENIUM_RESOURCE_ROOT");
		    root != nullptr && root[0] != '\0')
			candidates.push_back(fs::path(root) / rel_path);
		candidates.push_back(fs::path(rel_path));
		candidates.push_back(fs::path("build/bin") / rel_path);
		for (const fs::path& candidate: candidates)
			if (fs::exists(candidate))
				return candidate;
		std::error_code   ec;
		const std::string fname = fs::path(rel_path).filename().string();
		for (const auto& entry: fs::recursive_directory_iterator(fs::current_path(), ec))
			if (entry.is_regular_file(ec) && entry.path().filename() == fname)
				return entry.path();
		return {};
	}

	std::string ReadWholeFile(const fs::path& path)
	{
		std::ifstream in(path, std::ios::binary);
		EXPECT_TRUE(in.good()) << "cannot open file: " << path;
		std::ostringstream ss;
		ss << in.rdbuf();
		return ss.str();
	}

	void WriteFile(const fs::path& path, const std::string& content)
	{
		fs::create_directories(path.parent_path());
		std::ofstream out(path, std::ios::binary);
		ASSERT_TRUE(out.good()) << "cannot write file: " << path;
		out << content;
	}

	int RunProcess(const std::vector<std::string>& args)
	{
		std::vector<char*> argv;
		argv.reserve(args.size() + 1);
		for (const std::string& s: args)
			argv.push_back(const_cast<char*>(s.c_str()));
		argv.push_back(nullptr);

		const pid_t pid = fork();
		if (pid == 0)
		{
			execv(argv[0], argv.data());
			_exit(127);
		}
		if (pid < 0)
			return -1;
		int status = 0;
		if (waitpid(pid, &status, 0) < 0 || !WIFEXITED(status))
			return -1;
		return WEXITSTATUS(status);
	}

	struct ScopedTempDir
	{
		fs::path path;

		ScopedTempDir()
		{
			std::string tmpl = (fs::temp_directory_path() / "rhenium_builtins_test_XXXXXX").string();
			std::vector<char> buf(tmpl.begin(), tmpl.end());
			buf.push_back('\0');
			char* made = mkdtemp(buf.data());
			EXPECT_NE(made, nullptr);
			if (made)
				path = made;
		}

		~ScopedTempDir()
		{
			if (!path.empty())
			{
				std::error_code ec;
				fs::remove_all(path, ec);
			}
		}
	};

	std::string Trim(std::string_view s)
	{
		std::size_t a = 0;
		while (a < s.size() && (s[a] == ' ' || s[a] == '\t' || s[a] == '\r' || s[a] == '\n'))
			++a;
		std::size_t b = s.size();
		while (b > a
		       && (s[b - 1] == ' ' || s[b - 1] == '\t' || s[b - 1] == '\r' || s[b - 1] == '\n'))
			--b;
		return std::string(s.substr(a, b - a));
	}

	struct DefRecord
	{
		std::unordered_map<std::string, std::string>      fields;
		std::vector<std::pair<std::string, std::string>> examples;  // (mode, code)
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

	TEST(RheniumBuiltinsCatalog, CatalogValidatesAndAllExamplesProveCleanly)
	{
		const fs::path def_path = FindResource("spec/builtins.def");
		ASSERT_FALSE(def_path.empty());
		const std::string            def_text = ReadWholeFile(def_path);
		const std::vector<DefRecord> records  = ParseBuiltinsDef(def_text);
		ASSERT_EQ(records.size(), 144u);

		std::unordered_set<std::string> ids;
		std::unordered_set<std::string> names;
		std::size_t                     n_intr = 0, n_pure = 0, n_unsafe = 0;
		std::size_t                     n_io = 0, n_type = 0, n_res = 0;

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
				if (r.fields.at("pure") == "true")
					++n_pure;
				if (r.fields.at("unsafe") == "true")
					++n_unsafe;
			}
			else if (kind == "hosted_io")
				++n_io;
			else if (kind == "type")
				++n_type;
			else if (kind == "reserved")
				++n_res;
			else
				FAIL() << "unexpected kind: " << kind;
		}

		EXPECT_EQ(n_intr, 103u);
		EXPECT_EQ(n_pure, 82u);
		EXPECT_EQ(n_unsafe, 1u);
		EXPECT_EQ(n_io, 4u);
		EXPECT_EQ(n_type, 33u);
		EXPECT_EQ(n_res, 4u);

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

	TEST(RheniumBuiltinsCatalog, GenBuiltinsEmitsDeterministicIncAndRejectsMalformedDefs)
	{
		const fs::path gen_bin  = FindResource("gen_builtins");
		const fs::path def_path = FindResource("spec/builtins.def");
		ASSERT_FALSE(gen_bin.empty());
		ASSERT_FALSE(def_path.empty());

		ScopedTempDir  tmp;
		const fs::path out1 = tmp.path / "out1/BuiltinsCatalog.inc";
		const fs::path out2 = tmp.path / "out2/BuiltinsCatalog.inc";
		ASSERT_EQ(RunProcess({gen_bin.string(), def_path.string(), out1.string()}), 0);
		ASSERT_EQ(RunProcess({gen_bin.string(), def_path.string(), out2.string()}), 0);
		const std::string emitted = ReadWholeFile(out1);
		EXPECT_EQ(emitted, ReadWholeFile(out2));
		EXPECT_NE(
			emitted.find("// AUTO-GENERATED FROM spec/builtins.def by tools/gen_builtins.cpp"),
			std::string::npos
		);
		EXPECT_NE(emitted.find("RHN_INTRINSIC(RawPtr, \"raw_ptr\""), std::string::npos);

		// Negative validation tests for hardened gen_builtins parser.
		auto expect_reject = [&](const std::string& label, const std::string& bad_def)
		{
			SCOPED_TRACE(label);
			const fs::path bad_path = tmp.path / (label + ".def");
			const fs::path bad_out  = tmp.path / (label + ".inc");
			WriteFile(bad_path, bad_def);
			EXPECT_NE(RunProcess({gen_bin.string(), bad_path.string(), bad_out.string()}), 0);
			EXPECT_FALSE(fs::exists(bad_out));
		};

		const std::string valid_rec =
			"[[builtin]]\n"
			"id = DemoA\n"
			"name = demo_a\n"
			"kind = type\n"
			"category = builtin_types\n"
			"signature = demo_a\n"
			"summary = Demo.\n";

		expect_reject(
			"dup_id",
			valid_rec
				+ "\n[[builtin]]\nid = DemoA\nname = demo_b\nkind = type\n"
				  "category = builtin_types\nsignature = demo_b\nsummary = Dup id.\n"
		);
		expect_reject(
			"dup_name",
			valid_rec
				+ "\n[[builtin]]\nid = DemoB\nname = demo_a\nkind = type\n"
				  "category = builtin_types\nsignature = demo_a\nsummary = Dup name.\n"
		);
		expect_reject("dup_field", valid_rec + "summary = Duplicate.\n");
		expect_reject("unknown_field", valid_rec + "bogus = 1\n");
		expect_reject("malformed_line", valid_rec + "not_a_kv_pair\n");
		expect_reject(
			"missing_field",
			"[[builtin]]\nid = DemoA\nname = demo_a\nkind = type\n"
			"category = builtin_types\nsignature = demo_a\n"
		);
		expect_reject(
			"unknown_kind",
			"[[builtin]]\nid = DemoA\nname = demo_a\nkind = widget\n"
			"category = builtin_types\nsignature = demo_a\nsummary = Bad kind.\n"
		);
		expect_reject(
			"invalid_bool",
			"[[builtin]]\nid = DemoI\nname = demo_i\nkind = intrinsic\n"
			"category = memory_endian\nsignature = void demo_i()\n"
			"pure = yes\nunsafe = false\nobligations = None\nsecret = None\n"
			"x86_64 = nop\naarch64 = nop\nsummary = Bad bool.\n"
		);
		expect_reject(
			"unterminated_example",
			valid_rec + "example_begin check\npub void f() {}\n"
		);
		expect_reject(
			"empty_example",
			valid_rec + "example_begin check\n\nexample_end\n"
		);
		expect_reject(
			"dup_example",
			valid_rec
				+ "example_begin check\npub void f() {}\nexample_end\n"
				  "example_begin check\npub void g() {}\nexample_end\n"
		);
		expect_reject(
			"invalid_name_ident",
			"[[builtin]]\nid = DemoBad\nname = raw-ptr\nkind = type\n"
			"category = builtin_types\nsignature = raw-ptr\nsummary = Bad name.\n"
		);
		expect_reject(
			"cpp_keyword_id",
			"[[builtin]]\nid = class\nname = demo_kw\nkind = type\n"
			"category = builtin_types\nsignature = demo_kw\nsummary = C++ keyword id.\n"
		);
		expect_reject(
			"hosted_io_none_id",
			"[[builtin]]\nid = None\nname = demo_io\nkind = hosted_io\n"
			"category = hosted_io\nsignature = void demo_io(const u8[] s)\n"
			"pure = false\nunsafe = false\nstderr = false\nnewline = false\n"
			"obligations = None\nsecret = None\nx86_64 = call\naarch64 = bl\nsummary = Bad id.\n"
		);
		expect_reject(
			"hosted_io_unsafe_true",
			"[[builtin]]\nid = DemoIo\nname = demo_io\nkind = hosted_io\n"
			"category = hosted_io\nsignature = void demo_io(const u8[] s)\n"
			"pure = false\nunsafe = true\nstderr = false\nnewline = false\n"
			"obligations = None\nsecret = None\nx86_64 = call\naarch64 = bl\nsummary = Bad unsafe.\n"
		);
		expect_reject(
			"embedded_nul",
			std::string("[[builtin]]\nid = DemoNul\nname = demo") + '\0'
				+ "nul\nkind = type\ncategory = builtin_types\nsignature = demo\nsummary = Nul.\n"
		);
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

		// 4. LSP hover on `rotl64` reflects the signature `u64 rotl64(u64 x, u32 shift)`.
		LspSession        session(false);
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
		// A user-defined impure function shadowing `ctz32` must NOT inherit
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

		// C numeric alias casts (e.g. `c_uint(x)`) are pure inside contracts.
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

	TEST(RheniumBuiltinsCatalog, UnsafeIntrinsicEnforcedDeclarativelyAndShadowingPreserved)
	{
		auto check_errors = [](const std::string& source) -> std::string
		{
			ParseResult parsed = Parser(source).ParseModule();
			std::string out;
			for (const Diagnostic& d: parsed.diagnostics)
				if (d.severity == DiagnosticSeverity::Error)
					out += d.message + "\n";
			if (!parsed.module || !out.empty())
				return out;
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			for (const Diagnostic& d: sem.diagnostics)
				if (d.severity == DiagnosticSeverity::Error)
					out += d.message + "\n";
			return out;
		};

		// Calling builtin `raw_ptr` outside `unsafe { ... }` must be rejected.
		const std::string outside_unsafe = R"rhn(
u32 leak_ptr(u8[] buf) {
    u8* p = raw_ptr(buf);
    return p != null ? 1 : 0;
}
)rhn";
		EXPECT_NE(
			check_errors(outside_unsafe).find("`raw_ptr` requires an `unsafe { ... }` block"),
			std::string::npos
		);

		// Calling builtin `raw_ptr` inside an `unsafe` function WITHOUT an `unsafe { ... }`
		// block must ALSO be rejected (matches spec/builtins.def and Semantics.cpp).
		const std::string unsafe_fn_without_block = R"rhn(
unsafe u32 leak_ptr(u8[] buf) {
    u8* p = raw_ptr(buf);
    return p != null ? 1 : 0;
}
)rhn";
		EXPECT_NE(
			check_errors(unsafe_fn_without_block)
				.find("`raw_ptr` requires an `unsafe { ... }` block"),
			std::string::npos
		);

		// Calling builtin `raw_ptr` inside an explicit `unsafe { ... }` block succeeds.
		const std::string inside_unsafe_block = R"rhn(
u32 ok_ptr(u8[] buf) {
    u32 res = 0;
    unsafe {
        u8* p = raw_ptr(buf);
        res = p != null ? 1 : 0;
    }
    return res;
}
)rhn";
		EXPECT_EQ(check_errors(inside_unsafe_block), "");
		EXPECT_TRUE(ProvesCleanly(inside_unsafe_block));

		// Calling builtin `raw_ptr` inside a spec/contract must be rejected.
		const std::string in_contract = R"rhn(
u32 bad(u8[] buf)
requires raw_ptr(buf) != null
{
    return 0;
}
)rhn";
		EXPECT_NE(
			check_errors(in_contract)
				.find("`raw_ptr` cannot be used inside specifications, contracts, or lemmas"),
			std::string::npos
		);

		// A user-defined safe function shadowing `raw_ptr` MUST remain callable without `unsafe`.
		const std::string shadowed_safe = R"rhn(
u32 raw_ptr(u32 x) {
    return x;
}

u32 use_shadow(u32 x) {
    return raw_ptr(x);
}
)rhn";
		EXPECT_EQ(check_errors(shadowed_safe), "");
		EXPECT_TRUE(ProvesCleanly(shadowed_safe));

		// A local type alias named `raw_ptr` MUST convert as a type alias, not trigger unsafe intrinsic.
		const std::string shadowed_type_alias = R"rhn(
type raw_ptr = u32;

raw_ptr wrap(u16 x) {
    return raw_ptr(x);
}
)rhn";
		EXPECT_EQ(check_errors(shadowed_type_alias), "");
		EXPECT_TRUE(ProvesCleanly(shadowed_type_alias));
	}

	TEST(RheniumBuiltinsCatalog, ConsumerShadowingDoesNotBreakImportedContractBuiltins)
	{
		// Library module `lib` uses builtin `ctz32` inside a `pub spec` and a `pub` `requires`.
		const std::string lib_src = R"rhn(
module lib;

pub spec bool has_bounded_tz(u32 y) {
    return ctz32(y) <= 32;
}

pub u32 require_direct_tz(u32 y)
requires ctz32(y) == 1
{
    return y;
}

pub u32 require_spec_tz(u32 y)
requires has_bounded_tz(y)
requires ctz32(y) <= 32
{
    return y;
}
)rhn";
		ParseResult lib_parsed = Parser(lib_src).ParseModule();
		ASSERT_NE(lib_parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(lib_parsed.diagnostics));
		SemanticModel lib_sem = TypeChecker().Check(*lib_parsed.module);
		ASSERT_FALSE(HasErrors(lib_sem.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*lib_parsed.module);
		ASSERT_TRUE(emitted.error.empty()) << emitted.error;
		ASSERT_FALSE(emitted.bytes.empty());

		std::string err;
		auto        loaded_opt =
			DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
		ASSERT_TRUE(loaded_opt.has_value()) << err;
		auto loaded   = std::make_shared<LoadedModuleInterface>(std::move(*loaded_opt));
		loaded->alias = "l";

		// Consumer defines its own impure `ctz32`; imported `lib`'s spec/requires must still
		// resolve `ctz32` to the builtin inside `lib`'s scope.
		const std::string consumer_src = R"rhn(
import lib as l;

u32 ctz32(u32 y) {
    print(b"consumer shadow");
    return y;
}

u32 call_lib_direct() {
    return l.require_direct_tz(2);
}

u32 call_lib_spec(u32 y)
requires l.has_bounded_tz(y)
{
    return l.require_spec_tz(y);
}
)rhn";
		auto format_diags = [](const std::vector<Diagnostic>& diags)
		{
			std::string out;
			for (const Diagnostic& d: diags)
			{
				out += d.message;
				if (!d.detail.empty())
					out += " (" + d.detail + ")";
				out += "\n";
			}
			return out;
		};
		ParseResult consumer_parsed = Parser(consumer_src).ParseModule();
		ASSERT_NE(consumer_parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(consumer_parsed.diagnostics))
			<< format_diags(consumer_parsed.diagnostics);
		SemanticModel consumer_sem = TypeChecker().Check(*consumer_parsed.module, {loaded});
		EXPECT_FALSE(HasErrors(consumer_sem.diagnostics))
			<< format_diags(consumer_sem.diagnostics);
		VerificationBuildResult vir = BuildVerificationIR(*consumer_parsed.module, consumer_sem);
		ASSERT_FALSE(HasErrors(vir.diagnostics)) << format_diags(vir.diagnostics);
		VerificationProofResult proof = ProveVerificationIR(vir.module);
		EXPECT_FALSE(HasErrors(proof.diagnostics)) << format_diags(proof.diagnostics);
		EXPECT_EQ(proof.unresolved_count, 0u);
	}
}  // namespace
