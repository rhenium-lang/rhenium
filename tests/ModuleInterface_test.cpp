#include "ModuleInterface.h"
#include "Parser.h"
#include "VerificationProver.h"
#include "Semantics.h"

#include <gtest/gtest.h>
#include <unistd.h>

#include <cstdio>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace
{
	using namespace Rhenium;

	class TempDirectory
	{
	public:
		TempDirectory()
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'r', 'h', 'i', '-',
			                          'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			char*             created = mkdtemp(pattern.data());
			if (created == nullptr)
				throw std::runtime_error("mkdtemp failed");
			m_path = created;
		}

		~TempDirectory()
		{
			std::error_code error;
			fs::remove_all(m_path, error);
		}

		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	TEST(RheniumModuleInterface, ManglesModuleSymbolsWithoutSegmentCollisions)
	{
		const std::string clamped = MangleModuleSymbol("math.bounds", "clamp");
		const std::string helper  = MangleModuleSymbol("", "helper");
		EXPECT_EQ(clamped, "__rhn_4math6bounds__clamp");
		EXPECT_EQ(helper, "__rhn_0__helper");
		EXPECT_EQ(clamped.rfind("__rhn_", 0), 0u);
		EXPECT_EQ(helper.rfind("__rhn_", 0), 0u);
		EXPECT_EQ(clamped.find("__tn_"), std::string::npos);
		EXPECT_EQ(helper.find("__tn_"), std::string::npos);
		EXPECT_NE(MangleModuleSymbol("a_b.c", "f"), MangleModuleSymbol("a.b_c", "f"));
		EXPECT_NE(MangleModuleSymbol("ab.c", "f"), MangleModuleSymbol("a.bc", "f"));
	}

	TEST(RheniumModuleInterface, PublicRheniumSymbolsMangleWithRhnPrefixWhileForeignExportsKeepAbiNames)
	{
		const std::string src = R"rhn(
module math.bounds;

pub const u32 k_limit = 100;
const u32 k_priv = 7;

extern u32 ext_helper(u32 x);

u32 private_helper(u32 x) { return x; }

pub u32 clamp(u32 x, u32 hi) { return x > hi ? hi : x; }

export c u32 c_clamp(u32 x, u32 hi) { return x > hi ? hi : x; }

export c++ u32 cxx_clamp(u32 x, u32 hi) { return x > hi ? hi : x; }

i32 main() { return 0; }
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics));

		EXPECT_EQ(sem.functions.at("clamp").link_name, "__rhn_4math6bounds__clamp");
		EXPECT_EQ(sem.globals.at("k_limit").link_name, "__rhn_4math6bounds__k_limit");
		EXPECT_EQ(sem.globals.at("k_priv").link_name, "k_priv");
		EXPECT_EQ(sem.functions.at("private_helper").link_name, "private_helper");
		EXPECT_EQ(sem.functions.at("ext_helper").link_name, "ext_helper");
		EXPECT_EQ(sem.functions.at("main").link_name, "main");
		// Foreign exports keep their unmangled C / Itanium C++ ABI names.
		EXPECT_EQ(sem.functions.at("c_clamp").link_name, "c_clamp");
		EXPECT_EQ(sem.functions.at("cxx_clamp").link_name, "_ZN4math6bounds9cxx_clampEjj");

		for (const auto& [name, fn]: sem.functions)
			EXPECT_EQ(fn.link_name.find("__tn_"), std::string::npos) << name << " -> " << fn.link_name;
		for (const auto& [name, glob]: sem.globals)
			EXPECT_EQ(glob.link_name.find("__tn_"), std::string::npos)
				<< name << " -> " << glob.link_name;

		// Anonymous module public functions use `__rhn_0__<name>`.
		const std::string anon_src = "pub u32 anon_fn(u32 x) { return x; }\n";
		ParseResult       anon_p   = Parser(anon_src).ParseModule();
		ASSERT_FALSE(HasErrors(anon_p.diagnostics));
		SemanticModel anon_sem = TypeChecker().Check(*anon_p.module);
		ASSERT_FALSE(HasErrors(anon_sem.diagnostics));
		EXPECT_EQ(anon_sem.functions.at("anon_fn").link_name, "__rhn_0__anon_fn");
	}

	TEST(RheniumModuleInterface, SerializesAndDeserializesPublicInterfaceExcludingBodies)
	{
		const std::string source = R"rhn(
module math.bounds;

enum HiddenMode: u8 { raw = 0, };
pub enum ClampMode: u8 { low = 0, high = 1, };

struct PrivateBox { u32 x; };
pub struct Span {
    u32 lo;
    u32 hi;
    invariant lo <= hi;
};

pub consume struct Token {
    u32 id;
};

pub union MaybeSpan {
    void none;
    Span some;
};

const u32 k_private = 99;
pub const u32 k_limit = 1000;

u32 private_helper(u32 x) {
    return x;
}

pub spec u32 span_width(Span s) {
    return s.hi - s.lo;
}

pub lemma width_nonneg(Span s)
ensures span_width(s) <= s.hi
{
    assert s.lo <= s.hi;
}

pub u32 clamp(u32 value, Span s)
requires s.hi <= k_limit
ensures result >= s.lo
ensures result <= s.hi
modifies;
reads k_limit
decreases value
{
    if (value < s.lo) {
        return s.lo;
    }
    if (value > s.hi) {
        return s.hi;
    }
    return value;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		ASSERT_NE(parsed.module, nullptr);

		const std::vector<InterfaceDependency> deps{
			InterfaceDependency{"core.base", 0x123456789abcdef0ULL},
		};
		const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module, deps);
		ASSERT_FALSE(emitted.bytes.empty());
		ASSERT_NE(emitted.interface_hash, 0u);

		std::string                          error;
		std::optional<LoadedModuleInterface> loaded =
			DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), error);
		ASSERT_TRUE(loaded.has_value()) << error;
		EXPECT_EQ(loaded->module_name, "math.bounds");
		EXPECT_EQ(loaded->interface_hash, emitted.interface_hash);
		ASSERT_EQ(loaded->dependencies.size(), 1u);
		EXPECT_EQ(loaded->dependencies[0].module_name, "core.base");
		EXPECT_EQ(loaded->dependencies[0].interface_hash, 0x123456789abcdef0ULL);
		ASSERT_NE(loaded->module, nullptr);

		// Expect exactly 8 public declarations (3 private items excluded).
		ASSERT_EQ(loaded->module->declarations.size(), 8u);
		bool saw_enum   = false;
		bool saw_span   = false;
		bool saw_token  = false;
		bool saw_union  = false;
		bool saw_global = false;
		bool saw_spec   = false;
		bool saw_lemma  = false;
		bool saw_clamp  = false;
		for (const auto& decl: loaded->module->declarations)
		{
			if (decl->enumeration)
			{
				EXPECT_EQ(decl->enumeration->name, "ClampMode");
				EXPECT_TRUE(decl->enumeration->is_pub);
				saw_enum = true;
			}
			else if (decl->structure && decl->structure->name == "Span")
			{
				EXPECT_TRUE(decl->structure->is_pub);
				EXPECT_FALSE(decl->structure->is_consume);
				EXPECT_EQ(decl->structure->invariants.size(), 1u);
				saw_span = true;
			}
			else if (decl->structure && decl->structure->name == "Token")
			{
				EXPECT_TRUE(decl->structure->is_pub);
				EXPECT_TRUE(decl->structure->is_consume);
				saw_token = true;
			}
			else if (decl->tagged_union)
			{
				EXPECT_EQ(decl->tagged_union->name, "MaybeSpan");
				EXPECT_TRUE(decl->tagged_union->is_pub);
				EXPECT_EQ(decl->tagged_union->variants.size(), 2u);
				saw_union = true;
			}
			else if (decl->global)
			{
				EXPECT_EQ(decl->global->name, "k_limit");
				EXPECT_TRUE(decl->global->is_pub);
				EXPECT_NE(decl->global->value, nullptr);
				saw_global = true;
			}
			else if (decl->function && decl->function->name == "span_width")
			{
				EXPECT_TRUE(decl->function->is_pub);
				EXPECT_TRUE(decl->function->is_spec);
				EXPECT_NE(decl->function->body, nullptr);
				saw_spec = true;
			}
			else if (decl->function && decl->function->name == "width_nonneg")
			{
				EXPECT_TRUE(decl->function->is_pub);
				EXPECT_TRUE(decl->function->is_lemma);
				EXPECT_EQ(decl->function->body, nullptr);
				EXPECT_EQ(decl->function->ensures.size(), 1u);
				saw_lemma = true;
			}
			else if (decl->function && decl->function->name == "clamp")
			{
				EXPECT_TRUE(decl->function->is_pub);
				EXPECT_EQ(decl->function->body, nullptr);
				EXPECT_EQ(decl->function->contracts.size(), 1u);
				EXPECT_EQ(decl->function->ensures.size(), 2u);
				EXPECT_TRUE(decl->function->has_modifies);
				EXPECT_TRUE(decl->function->has_reads);
				EXPECT_NE(decl->function->decreases, nullptr);
				saw_clamp = true;
			}
			else
			{
				ADD_FAILURE() << "unexpected declaration in deserialized interface";
			}
		}
		EXPECT_TRUE(saw_enum);
		EXPECT_TRUE(saw_span);
		EXPECT_TRUE(saw_token);
		EXPECT_TRUE(saw_union);
		EXPECT_TRUE(saw_global);
		EXPECT_TRUE(saw_spec);
		EXPECT_TRUE(saw_lemma);
		EXPECT_TRUE(saw_clamp);
	}

	TEST(RheniumModuleInterface, InterfaceHashIgnoresPrivateItemsAndRuntimeBodies)
	{
		const std::string v1 = R"rhn(
module math.inc;

u32 helper(u32 x) { return x; }

pub spec u32 bump_spec(u32 x) requires x < 100 { return x + 1; }

pub lemma bump_pos(u32 x) requires x < 100 ensures bump_spec(x) >= 1 {
    assert x + 1 >= 1;
}

pub u32 bump(u32 x)
requires x < 100
ensures result == bump_spec(x)
{
    return x + 1;
}
)rhn";
		// Change private helper, lemma body, and runtime body while keeping interface identical.
		const std::string v2 = R"rhn(
module math.inc;

const u32 k_hidden = 77;
u32 helper_renamed(u32 x) requires x < 100 { return x + 1; }

pub spec u32 bump_spec(u32 x) requires x < 100 { return x + 1; }

pub lemma bump_pos(u32 x) requires x < 100 ensures bump_spec(x) >= 1 {
    assert x >= 0;
    assert x + 1 >= 1;
}

pub u32 bump(u32 x)
requires x < 100
ensures result == bump_spec(x)
{
    const u32 y = helper_renamed(x);
    return y;
}
)rhn";
		// Change public contract (`ensures`).
		const std::string v3 = R"rhn(
module math.inc;

pub spec u32 bump_spec(u32 x) requires x < 100 { return x + 1; }

pub lemma bump_pos(u32 x) requires x < 100 ensures bump_spec(x) >= 1 {}

pub u32 bump(u32 x)
requires x < 100
ensures result >= 1
{
    return x + 1;
}
)rhn";
		// Change public spec body.
		const std::string v4 = R"rhn(
module math.inc;

pub spec u32 bump_spec(u32 x) requires x < 100 { return 1 + x; }

pub lemma bump_pos(u32 x) requires x < 100 ensures bump_spec(x) >= 1 {}

pub u32 bump(u32 x)
requires x < 100
ensures result == bump_spec(x)
{
    return x + 1;
}
)rhn";

		auto hash_of = [](const std::string& src) -> std::uint64_t
		{
			ParseResult parsed = Parser(src).ParseModule();
			EXPECT_FALSE(HasErrors(parsed.diagnostics));
			return SerializeModuleInterface(*parsed.module, {}).interface_hash;
		};

		const std::uint64_t h1 = hash_of(v1);
		const std::uint64_t h2 = hash_of(v2);
		const std::uint64_t h3 = hash_of(v3);
		const std::uint64_t h4 = hash_of(v4);
		EXPECT_EQ(h1, h2);
		EXPECT_NE(h1, h3);
		EXPECT_NE(h1, h4);
	}

	TEST(RheniumModuleInterface, RejectsCorruptedTruncatedAndBadHeaderFiles)
	{
		ParseResult parsed = Parser("module demo;\npub u32 f() { return 1; }\n").ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module, {});

		std::string error;
		{
			std::vector<std::uint8_t> bad_magic = emitted.bytes;
			bad_magic[0]                        = 'X';
			EXPECT_FALSE(
				DeserializeModuleInterface(bad_magic.data(), bad_magic.size(), error).has_value()
			);
			EXPECT_NE(error.find("magic"), std::string::npos);
		}
		{
			std::vector<std::uint8_t> old_v5 = emitted.bytes;
			old_v5[4]                        = 5;
			EXPECT_FALSE(
				DeserializeModuleInterface(old_v5.data(), old_v5.size(), error).has_value()
			);
			EXPECT_NE(error.find("version 5"), std::string::npos);
		}
		{
			std::vector<std::uint8_t> old_v6 = emitted.bytes;
			old_v6[4]                        = 6;
			EXPECT_FALSE(
				DeserializeModuleInterface(old_v6.data(), old_v6.size(), error).has_value()
			);
			EXPECT_NE(error.find("version 6"), std::string::npos);
		}
		{
			std::vector<std::uint8_t> bad_ver = emitted.bytes;
			bad_ver[4]                        = 99;
			EXPECT_FALSE(
				DeserializeModuleInterface(bad_ver.data(), bad_ver.size(), error).has_value()
			);
			EXPECT_NE(error.find("version"), std::string::npos);
		}
		{
			std::vector<std::uint8_t> truncated(emitted.bytes.begin(), emitted.bytes.begin() + 12);
			EXPECT_FALSE(
				DeserializeModuleInterface(truncated.data(), truncated.size(), error).has_value()
			);
		}
		{
			std::vector<std::uint8_t> flipped = emitted.bytes;
			flipped.back() ^= 0xffu;
			EXPECT_FALSE(
				DeserializeModuleInterface(flipped.data(), flipped.size(), error).has_value()
			);
			EXPECT_NE(error.find("hash mismatch"), std::string::npos);
		}

		TempDirectory     temp;
		const std::string missing = (temp.Path() / "does_not_exist.rhi").string();
		EXPECT_FALSE(ReadModuleInterfaceFile(missing, error).has_value());
	}

	TEST(RheniumModuleInterface, ResolvesFlatAndNestedInterfacePaths)
	{
		TempDirectory temp;
		ParseResult   parsed = Parser("module math.bounds;\npub const u32 k = 1;\n").ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module, {});

		const fs::path flat_dir   = temp.Path() / "flat";
		const fs::path nested_dir = temp.Path() / "nested";
		fs::create_directories(flat_dir);
		fs::create_directories(nested_dir / "math");

		std::string    err;
		const fs::path flat_file = flat_dir / "math.bounds.rhi";
		ASSERT_TRUE(WriteModuleInterfaceFile(flat_file.string(), emitted.bytes, err)) << err;
		EXPECT_EQ(
			ResolveModuleInterfacePath("math.bounds", {flat_dir.string()}),
			flat_file.string()
		);

		const fs::path nested_file = nested_dir / "math" / "bounds.rhi";
		ASSERT_TRUE(WriteModuleInterfaceFile(nested_file.string(), emitted.bytes, err)) << err;
		EXPECT_EQ(
			ResolveModuleInterfacePath("math.bounds", {nested_dir.string()}),
			nested_file.string()
		);
		EXPECT_FALSE(ResolveModuleInterfacePath("math.missing", {flat_dir.string()}).has_value());
	}

	TEST(RheniumModuleInterface, RoundTripsPublicRefinementTypesAndMustUseFlags)
	{
		const std::string src = R"rhn(
module cal.types;

pub type Month = u8 where 1..=12;
pub must_use type NonEmpty = const u8[] where len > 0;
pub must_use u8 first(NonEmpty s) { return s[0]; }
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module, {});
		std::string               err;
		auto                      loaded =
			DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
		ASSERT_TRUE(loaded.has_value()) << err;
		ASSERT_EQ(loaded->module->declarations.size(), 3u);
		EXPECT_EQ(loaded->module->declarations[0]->kind, Decl::Kind::TypeAlias);
		EXPECT_EQ(loaded->module->declarations[0]->type_alias->name, "Month");
		EXPECT_NE(loaded->module->declarations[0]->type_alias->predicate, nullptr);
		EXPECT_TRUE(loaded->module->declarations[1]->type_alias->is_must_use);
		EXPECT_TRUE(loaded->module->declarations[2]->function->is_must_use);
	}

	TEST(RheniumModuleInterface, RoundTripsStackLimitAndComputedStackBytes)
	{
		const std::string src = R"rhn(
module stack.meta;

pub u8 leaf(u8 x)
stack_limit 512
{
    return x;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		std::unordered_map<std::string, std::uint64_t> stack_map{{"leaf", 128u}};
		const InterfaceEmitResult emitted =
			SerializeModuleInterface(*parsed.module, {}, {}, stack_map);
		std::string err;
		auto        loaded =
			DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
		ASSERT_TRUE(loaded.has_value()) << err;
		ASSERT_EQ(loaded->module->declarations.size(), 1u);
		ASSERT_TRUE(loaded->module->declarations[0]->function->stack_limit.has_value());
		EXPECT_EQ(*loaded->module->declarations[0]->function->stack_limit, 512u);
		EXPECT_EQ(loaded->module->declarations[0]->function->computed_stack_bytes, 128u);
	}

	TEST(RheniumModuleInterface, InterfaceHashTracksBodyDerivedStackAndOutFieldMetadata)
	{
		const std::string src = R"rhn(
module body.meta;

pub struct S { u32 a; u32 b; }
pub void touch(out S s) { s.a = 1; }
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		std::unordered_map<std::string, std::uint64_t> stack1{{"touch", 128u}};
		std::unordered_map<std::string, std::uint64_t> stack2{{"touch", 512u}};
		FunctionOutFieldMaskMap                        mask1{{"touch", {{true, 1u}}}};
		FunctionOutFieldMaskMap                        mask2{{"touch", {{true, 3u}}}};
		const InterfaceEmitResult e1 =
			SerializeModuleInterface(*parsed.module, {}, {}, stack1, mask1);
		const InterfaceEmitResult e2 =
			SerializeModuleInterface(*parsed.module, {}, {}, stack2, mask2);
		const InterfaceEmitResult e1_mask2 =
			SerializeModuleInterface(*parsed.module, {}, {}, stack1, mask2);
		EXPECT_NE(e1.interface_hash, e2.interface_hash);
		EXPECT_NE(e1.interface_hash, e1_mask2.interface_hash);

		std::string err;
		auto        l2 = DeserializeModuleInterface(e2.bytes.data(), e2.bytes.size(), err);
		ASSERT_TRUE(l2.has_value()) << err;
		EXPECT_EQ(l2->module->declarations[1]->function->computed_stack_bytes, 512u);
		EXPECT_TRUE(l2->module->declarations[1]->function->parameters[0].out_fields_known);
		EXPECT_EQ(l2->module->declarations[1]->function->parameters[0].out_written_field_mask, 3u);
	}

	TEST(RheniumModuleInterface, RoundTripsPass9SecretQualifiersAndTargetFeaturesV5)
	{
		const std::string src = R"rhn(
module crypto.iface;

pub target_feature("avx2,pclmul") secret u32x4 mix_block(const secret u8[] key, secret u32x4 v)
requires key.len == 32
{
    return v ^ vload_bytes(u32x4, key, 0);
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module, {});
		std::string               err;
		auto                      loaded =
			DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
		ASSERT_TRUE(loaded.has_value()) << err;
		ASSERT_EQ(loaded->module->declarations.size(), 1u);
		const FunctionDecl& fn = *loaded->module->declarations[0]->function;
		ASSERT_EQ(fn.target_features.size(), 2u);
		EXPECT_EQ(fn.target_features[0], "avx2");
		EXPECT_EQ(fn.target_features[1], "pclmul");
		EXPECT_TRUE(fn.return_type.is_secret);
		EXPECT_EQ(fn.return_type.name, "u32x4");
		ASSERT_EQ(fn.parameters.size(), 2u);
		EXPECT_TRUE(fn.parameters[0].type.is_const);
		ASSERT_NE(fn.parameters[0].type.element, nullptr);
		EXPECT_TRUE(fn.parameters[0].type.element->is_secret);
		EXPECT_TRUE(fn.parameters[1].type.is_secret);
	}

	TEST(RheniumModuleInterface, Pass11CfgFoldingAliasCanonAndMetadataHashInvalidation)
	{
		// 1. `cfg(...)` conditions inside `pub spec` are folded against the emit-time flags.
		{
			const std::string src = R"rhn(
module demo.cfgmod;
pub spec u32 limit() {
    if (cfg("WIDE")) { return 100; }
    return 10;
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));

			const std::unordered_map<std::string, bool> wide_cfg{{"WIDE", true}};
			const std::unordered_map<std::string, bool> narrow_cfg{{"WIDE", false}};
			auto em_wide = SerializeModuleInterface(*parsed.module, {}, {}, {}, {}, wide_cfg);
			auto em_narrow = SerializeModuleInterface(*parsed.module, {}, {}, {}, {}, narrow_cfg);
			ASSERT_TRUE(em_wide.error.empty()) << em_wide.error;
			ASSERT_TRUE(em_narrow.error.empty()) << em_narrow.error;
			EXPECT_NE(em_wide.interface_hash, em_narrow.interface_hash);

			std::string err;
			auto        loaded_wide =
				DeserializeModuleInterface(em_wide.bytes.data(), em_wide.bytes.size(), err);
			ASSERT_TRUE(loaded_wide.has_value()) << err;
			ASSERT_EQ(loaded_wide->module->declarations.size(), 1u);
		}

		// 2. Imported aliases in public signatures are canonicalized to their target module name.
		{
			const std::string mid_src = R"rhn(
module demo.mid;
import demo.base as b;
pub u32 read_box(b.Box x) { return x.v; }
)rhn";
			ParseResult mid_parsed = Parser(mid_src).ParseModule();
			ASSERT_FALSE(HasErrors(mid_parsed.diagnostics));
			auto mid_em = SerializeModuleInterface(*mid_parsed.module);
			ASSERT_TRUE(mid_em.error.empty()) << mid_em.error;
			std::string err;
			auto        mid_loaded =
				DeserializeModuleInterface(mid_em.bytes.data(), mid_em.bytes.size(), err);
			ASSERT_TRUE(mid_loaded.has_value()) << err;
			ASSERT_EQ(mid_loaded->module->declarations.size(), 1u);
			const FunctionDecl& fn = *mid_loaded->module->declarations[0]->function;
			ASSERT_EQ(fn.parameters.size(), 1u);
			EXPECT_EQ(fn.parameters[0].type.name, "demo.base.Box");
		}

		// 3. Interface metadata (target triple / link libraries) participates in interface hash.
		{
			ParseResult parsed = Parser("module demo.meta;\npub u32 f() { return 1; }\n").ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			InterfaceMetadata m1{"x86_64-unknown-linux-gnu", {"z"}, {}};
			InterfaceMetadata m2{"aarch64-unknown-linux-gnu", {"z"}, {}};
			auto e1 = SerializeModuleInterface(*parsed.module, {}, m1);
			auto e2 = SerializeModuleInterface(*parsed.module, {}, m2);
			ASSERT_TRUE(e1.error.empty());
			ASSERT_TRUE(e2.error.empty());
			EXPECT_NE(e1.interface_hash, e2.interface_hash);
		}

		// 4. Private constants referenced in `pub` contracts are rejected by TypeChecker.
		{
			const std::string bad_src = R"rhn(
module demo.leak;
const u32 k_secret = 42;
pub u32 f(u32 x) requires x < k_secret { return x; }
)rhn";
			ParseResult parsed = Parser(bad_src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			EXPECT_TRUE(HasErrors(sem.diagnostics));
		}
	}

	TEST(RheniumModuleInterface, Pass12CanonicalizesSpecCallAliasesAndChecksPublicVisibility)
	{
		// P12-M1: Qualified `spec` call targets inside `pub` contracts and `pub spec` bodies
		// canonicalize their local import alias (`b.f(...)` -> `demo.base.f(...)`) on emit.
		{
			const std::string src = R"rhn(
module demo.mid;
import demo.base as b;
pub spec u32 wrap(u32 x) { return b.inc(x); }
pub u32 api(u32 x) requires b.inc(x) < 100 { return x; }
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module);
			ASSERT_TRUE(emitted.error.empty()) << emitted.error;
			std::string err;
			auto        loaded =
				DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
			ASSERT_TRUE(loaded.has_value()) << err;
			ASSERT_EQ(loaded->module->declarations.size(), 2u);
			// Verify `api`'s requires clause has canonical `demo.base.inc`, not alias `b.inc`.
			const FunctionDecl& api = *loaded->module->declarations[1]->function;
			ASSERT_EQ(api.contracts.size(), 1u);
			const Expr* lhs = api.contracts[0]->first.get();
			ASSERT_NE(lhs, nullptr);
			ASSERT_EQ(lhs->kind, Expr::Kind::Call);
			ASSERT_NE(lhs->first, nullptr);
			ASSERT_EQ(lhs->first->kind, Expr::Kind::Member);
			EXPECT_EQ(lhs->first->text, "inc");
			ASSERT_NE(lhs->first->first, nullptr);
			ASSERT_EQ(lhs->first->first->kind, Expr::Kind::Member);
			EXPECT_EQ(lhs->first->first->text, "base");
			ASSERT_NE(lhs->first->first->first, nullptr);
			EXPECT_EQ(lhs->first->first->first->text, "demo");
		}

		// P12-M2: Private `spec` functions or private globals referenced in `pub` contracts /
		// `pub` struct invariants are rejected by TypeChecker.
		{
			const std::string bad_spec = R"rhn(
module demo.vis;
spec u32 secret_bound(u32 x) { return x + 1; }
pub u32 f(u32 x) requires secret_bound(x) < 10 { return x; }
)rhn";
			ParseResult p1 = Parser(bad_spec).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			EXPECT_TRUE(HasErrors(TypeChecker().Check(*p1.module).diagnostics));

			const std::string bad_inv = R"rhn(
module demo.vis2;
const u32 k_priv = 8;
pub struct Box { u32 x; invariant x < k_priv; }
)rhn";
			ParseResult p2 = Parser(bad_inv).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			EXPECT_TRUE(HasErrors(TypeChecker().Check(*p2.module).diagnostics));
		}
	}

	TEST(RheniumModuleInterface, RejectsLocalExternCollisionsWithImportedMangledSymbols)
	{
		const std::string lib_src = R"rhn(
module smt.status;

pub const u32 SOLVER_VERSION = 1;
pub u32 fuel_init(u64 limit) { return limit > 0 ? 1 : 0; }
)rhn";
		ParseResult lib_parsed = Parser(lib_src).ParseModule();
		ASSERT_FALSE(HasErrors(lib_parsed.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*lib_parsed.module);
		ASSERT_TRUE(emitted.error.empty()) << emitted.error;
		std::string err;
		auto        loaded =
			DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
		ASSERT_TRUE(loaded.has_value()) << err;

		auto make_import = [&]()
		{
			std::vector<std::shared_ptr<LoadedModuleInterface>> imports;
			auto reparsed =
				DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
			EXPECT_TRUE(reparsed.has_value()) << err;
			auto imp   = std::make_shared<LoadedModuleInterface>(std::move(*reparsed));
			imp->alias = "status";
			imports.push_back(std::move(imp));
			return imports;
		};

		// 1. Local `extern` colliding with imported mangled `pub` function must be rejected.
		{
			const std::string bad_fn = R"rhn(
import smt.status;

extern u32 __rhn_3smt6status__fuel_init();

pub u32 f() { return __rhn_3smt6status__fuel_init(); }
)rhn";
			ParseResult p = Parser(bad_fn).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel sem = TypeChecker().Check(*p.module, make_import());
			ASSERT_TRUE(HasErrors(sem.diagnostics));
			EXPECT_NE(sem.diagnostics.front().message.find("__rhn_3smt6status__fuel_init"),
			          std::string::npos);
		}

		// 2. Local `extern` colliding with imported mangled `pub const` global must be rejected.
		{
			const std::string bad_glob = R"rhn(
import smt.status;

extern u32 __rhn_3smt6status__SOLVER_VERSION();

pub u32 g() { return __rhn_3smt6status__SOLVER_VERSION(); }
)rhn";
			ParseResult p = Parser(bad_glob).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel sem = TypeChecker().Check(*p.module, make_import());
			ASSERT_TRUE(HasErrors(sem.diagnostics));
			EXPECT_NE(sem.diagnostics.front().message.find("__rhn_3smt6status__SOLVER_VERSION"),
			          std::string::npos);
		}
	}

	TEST(RheniumModuleInterface, RoundTripsNoinlineAndColdFunctionModifiers)
	{
		const std::string src = R"rhn(
module demo.attrs;

pub noinline u32 hot_engine(u32 x) { return x; }
pub cold u32 cold_handler(u32 x) { return x; }
pub cold noinline u32 cold_noinline_fn(u32 x) { return x; }
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module);
		ASSERT_TRUE(emitted.error.empty()) << emitted.error;

		std::string err;
		auto        loaded =
			DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
		ASSERT_TRUE(loaded.has_value()) << err;
		ASSERT_EQ(loaded->module->declarations.size(), 3u);

		const auto& f0 = *loaded->module->declarations[0]->function;
		EXPECT_EQ(f0.name, "hot_engine");
		EXPECT_TRUE(f0.is_noinline);
		EXPECT_FALSE(f0.is_cold);

		const auto& f1 = *loaded->module->declarations[1]->function;
		EXPECT_EQ(f1.name, "cold_handler");
		EXPECT_FALSE(f1.is_noinline);
		EXPECT_TRUE(f1.is_cold);

		const auto& f2 = *loaded->module->declarations[2]->function;
		EXPECT_EQ(f2.name, "cold_noinline_fn");
		EXPECT_TRUE(f2.is_noinline);
		EXPECT_TRUE(f2.is_cold);
	}

	TEST(RheniumModuleInterface, ImportedTypeAliasShadowingTargetHasOrCpuHasRetainsInvariantProof)
	{
		for (const char* alias_name: {"target_has", "cpu_has"})
		{
			SCOPED_TRACE(alias_name);
			const std::string lib_src =
				"module m;\n"
				"pub type " + std::string(alias_name) + " = u8;\n"
				"pub struct S {\n"
				"    u8 x;\n"
				"    invariant " + std::string(alias_name) + "(x) < 5;\n"
				"}\n"
				"pub u8 read(S s, const u8[] a)\n"
				"requires a.len >= 5\n"
				"{\n"
				"    return a[usize(s.x)];\n"
				"}\n";
			ParseResult lib_p = Parser(lib_src).ParseModule();
			ASSERT_FALSE(HasErrors(lib_p.diagnostics));
			SemanticModel lib_s = TypeChecker().Check(*lib_p.module);
			ASSERT_FALSE(HasErrors(lib_s.diagnostics));
			Prover().Prove(*lib_p.module, lib_s);
			ASSERT_TRUE(lib_s.proof_complete);

			const InterfaceEmitResult emitted = SerializeModuleInterface(*lib_p.module);
			ASSERT_TRUE(emitted.error.empty()) << emitted.error;

			auto load_imports = [&]()
			{
				std::string err;
				auto        loaded =
					DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
				EXPECT_TRUE(loaded.has_value()) << err;
				auto imp   = std::make_shared<LoadedModuleInterface>(std::move(*loaded));
				imp->alias = "m";
				return std::vector<std::shared_ptr<LoadedModuleInterface>>{std::move(imp)};
			};

			// Out-of-range x=200 MUST FAIL the imported struct invariant proof!
			const std::string bad_consumer = R"rhn(
import m;
pub u8 f(const u8[] a)
requires a.len >= 5
{
    m.S s = m.S { .x = 200 };
    return m.read(s, a);
}
)rhn";
			{
				ParseResult cp = Parser(bad_consumer).ParseModule();
				ASSERT_FALSE(HasErrors(cp.diagnostics));
				SemanticModel cs = TypeChecker().Check(*cp.module, load_imports());
				ASSERT_FALSE(HasErrors(cs.diagnostics));
				Prover().Prove(*cp.module, cs);
				EXPECT_FALSE(cs.proof_complete) << alias_name;
			}

			// In-range x=3 MUST PROVE cleanly!
			const std::string ok_consumer = R"rhn(
import m;
pub u8 f(const u8[] a)
requires a.len >= 5
{
    m.S s = m.S { .x = 3 };
    return m.read(s, a);
}
)rhn";
			{
				ParseResult cp = Parser(ok_consumer).ParseModule();
				ASSERT_FALSE(HasErrors(cp.diagnostics));
				SemanticModel cs = TypeChecker().Check(*cp.module, load_imports());
				ASSERT_FALSE(HasErrors(cs.diagnostics));
				Prover().Prove(*cp.module, cs);
				EXPECT_TRUE(cs.proof_complete) << alias_name;
			}
		}
	}
}  // namespace
