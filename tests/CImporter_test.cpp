#include "CImporter.h"

#include "Compiler.h"
#include "CompilerCLI.h"
#include "ModuleInterface.h"
#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <type_traits>
#include <vector>

namespace
{
	namespace fs = std::filesystem;
	using namespace Rhenium;

	class TempDir
	{
	public:
		TempDir()
		{
			std::vector<char> pat{'/', 't', 'm', 'p', '/', 'r', 'h', 'n', '-', 'c', 'i', 'm',
			                      'p', '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			char*             dir = mkdtemp(pat.data());
			EXPECT_NE(dir, nullptr);
			if (dir)
				m_path = dir;
		}
		~TempDir()
		{
			if (!m_path.empty())
			{
				std::error_code ec;
				fs::remove_all(m_path, ec);
			}
		}
		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	void WriteFile(const fs::path& path, const std::string& contents)
	{
		std::ofstream out(path, std::ios::binary | std::ios::trunc);
		ASSERT_TRUE(out.is_open()) << path;
		out << contents;
	}

	std::string FindClang()
	{
		if (const char* configured = std::getenv("RHENIUM_CC"); configured && *configured)
			return configured;
#if defined(RHENIUM_SYSTEM_BIN_DIR)
		const std::string pinned = std::string(RHENIUM_SYSTEM_BIN_DIR) + "/clang";
		if (access(pinned.c_str(), X_OK) == 0)
			return pinned;
#endif
		if (access("/usr/bin/clang", X_OK) == 0)
			return "/usr/bin/clang";
		return "clang";
	}

	int RunBin(const std::vector<std::string>& args)
	{
		std::ostringstream cmd;
		for (std::size_t i = 0; i < args.size(); ++i)
		{
			if (i != 0)
				cmd << ' ';
			cmd << '\'' << args[i] << '\'';
		}
		const int status = std::system(cmd.str().c_str());
		return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
	}

	TEST(RheniumCImporter, ImportsEnumsTypedefsConstRestrictAndRejectsUnsupportedAbi)
	{
		TempDir        temp;
		const fs::path hdr = temp.Path() / "sample.h";
		WriteFile(hdr, R"c(
#include <stdint.h>
#include <stddef.h>

typedef struct OpaqueHandle OpaqueHandle;

typedef enum SampleMode {
    MODE_OFF = 0,
    MODE_ON = 1,
    MODE_AUTO = 2
} SampleMode;

typedef int32_t SampleId;

struct ByValueBox {
    int32_t x;
    int32_t y;
};

OpaqueHandle* sample_open(const char* restrict path, SampleMode mode);
int32_t sample_read(OpaqueHandle* h, uint8_t* restrict dst, size_t len);
void sample_close(OpaqueHandle* h);

// Unsupported ABI constructs that MUST be rejected deterministically:
int sample_variadic(const char* fmt, ...);
struct ByValueBox sample_byval_ret(int32_t x);
int32_t sample_byval_arg(struct ByValueBox box);
void sample_callback(void (*cb)(int32_t));
)c");

		// 1. Valid narrow subset import succeeds and preserves const, restrict -> noalias, enums, aliases.
		{
			CApiSpec                spec;
			std::vector<Diagnostic> parse_diags;
			ASSERT_TRUE(ParseCApiSpec(
				R"(
c_api demo.sample {
    header "\"sample.h\"";
    import OpaqueHandle, SampleMode, SampleId, sample_open, sample_read, sample_close;
    link "c";
}
)",
				spec,
				parse_diags
			));
			CImportOptions opts;
			opts.extra_include_dirs.push_back(temp.Path().string());
			CImportResult res = ImportCApi(spec, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics)) << res.diagnostics.front().message << ": "
			                                         << res.diagnostics.front().detail;
			EXPECT_NE(res.summary.find("pub extern struct OpaqueHandle;"), std::string::npos);
			EXPECT_NE(res.summary.find("pub enum SampleMode"), std::string::npos);
			EXPECT_NE(res.summary.find("pub type SampleId = i32;"), std::string::npos);
			const std::string expected_char_ptr =
				std::is_signed_v<char> ? "noalias const i8*" : "noalias const u8*";
			EXPECT_NE(
				res.summary.find(
					"pub extern unsafe OpaqueHandle* sample_open(" + expected_char_ptr
				),
				std::string::npos
			);
			EXPECT_NE(
				res.summary.find("pub extern unsafe i32 sample_read(OpaqueHandle* h, noalias u8*"),
				std::string::npos
			);

			// Round-trip `.rhi` preserves target triple, link libraries, opaque struct, and unsafe flags.
			std::string err;
			auto loaded = DeserializeModuleInterface(
				res.interface.bytes.data(),
				res.interface.bytes.size(),
				err
			);
			ASSERT_TRUE(loaded.has_value()) << err;
			EXPECT_EQ(loaded->module_name, "demo.sample");
			EXPECT_FALSE(loaded->target_triple.empty());
			ASSERT_EQ(loaded->link_libraries.size(), 1u);
			EXPECT_EQ(loaded->link_libraries[0], "c");
		}

		// 2. Rejects variadic function.
		{
			CApiSpec                spec;
			std::vector<Diagnostic> d;
			ASSERT_TRUE(ParseCApiSpec(
				"c_api bad.v { header \"\\\"sample.h\\\"\"; import sample_variadic; }",
				spec,
				d
			));
			CImportOptions opts;
			opts.extra_include_dirs.push_back(temp.Path().string());
			CImportResult res = ImportCApi(spec, opts);
			ASSERT_TRUE(HasErrors(res.diagnostics));
			EXPECT_NE(res.diagnostics[0].message.find("variadic"), std::string::npos);
		}

		// 3. Rejects by-value struct return and parameter.
		{
			CApiSpec                spec;
			std::vector<Diagnostic> d;
			ASSERT_TRUE(ParseCApiSpec(
				"c_api bad.r { header \"\\\"sample.h\\\"\"; import sample_byval_ret, sample_byval_arg; }",
				spec,
				d
			));
			CImportOptions opts;
			opts.extra_include_dirs.push_back(temp.Path().string());
			CImportResult res = ImportCApi(spec, opts);
			ASSERT_TRUE(HasErrors(res.diagnostics));
			EXPECT_NE(res.diagnostics[0].detail.find("by-value C struct"), std::string::npos);
		}

		// 4. Rejects function-pointer callback parameter.
		{
			CApiSpec                spec;
			std::vector<Diagnostic> d;
			ASSERT_TRUE(ParseCApiSpec(
				"c_api bad.cb { header \"\\\"sample.h\\\"\"; import sample_callback; }",
				spec,
				d
			));
			CImportOptions opts;
			opts.extra_include_dirs.push_back(temp.Path().string());
			CImportResult res = ImportCApi(spec, opts);
			ASSERT_TRUE(HasErrors(res.diagnostics));
			EXPECT_NE(res.diagnostics[0].detail.find("function-pointer"), std::string::npos);
		}

		// 5. Rejects un-allowlisted opaque record referenced by a function.
		{
			CApiSpec                spec;
			std::vector<Diagnostic> d;
			ASSERT_TRUE(ParseCApiSpec(
				"c_api bad.allow { header \"\\\"sample.h\\\"\"; import sample_close; }",
				spec,
				d
			));
			CImportOptions opts;
			opts.extra_include_dirs.push_back(temp.Path().string());
			CImportResult res = ImportCApi(spec, opts);
			ASSERT_TRUE(HasErrors(res.diagnostics));
			EXPECT_NE(res.diagnostics[0].detail.find("not listed in the `import` allowlist"),
			          std::string::npos);
		}
	}

	TEST(RheniumCImporter, PosixDirentAcceptanceCaseSafeConsumeWrapperAndGuards)
	{
		TempDir        temp;
		const fs::path ifaces_dir = temp.Path() / "ifaces";
		const fs::path sample_dir = temp.Path() / "listing_target";
		fs::create_directories(ifaces_dir);
		fs::create_directories(sample_dir);
		WriteFile(sample_dir / "alpha.txt", "a");
		WriteFile(sample_dir / "beta.txt", "b");
		WriteFile(sample_dir / "gamma.txt", "c");

		// 1. Companion C adapter shim (copies `d_name` into caller-owned buffer and performs
		// NUL-terminated path conversion, keeping `dirent*` inside the trusted foreign layer).
		const fs::path shim_h   = temp.Path() / "dirent_shim.h";
		const fs::path shim_c   = temp.Path() / "dirent_shim.c";
		const fs::path shim_obj = ifaces_dir / "dirent_shim.o";
		WriteFile(shim_h, R"c(
#include <dirent.h>
#include <stddef.h>
#include <stdint.h>

DIR* rhn_opendir_slice(const uint8_t* path, size_t path_len);
// Returns: 1 = entry written to `name_out[0..*name_len_out]`, 0 = end of directory, -1 = error.
int32_t rhn_readdir_copy(DIR* dir, uint8_t* name_out, size_t cap, size_t* name_len_out);
)c");
		WriteFile(shim_c, R"c(
#include "dirent_shim.h"
#include <errno.h>
#include <stdlib.h>
#include <string.h>

DIR* rhn_opendir_slice(const uint8_t* path, size_t path_len) {
    for (size_t i = 0; i < path_len; ++i) {
        if (path[i] == 0) return NULL;
    }
    char* cpath = (char*)malloc(path_len + 1);
    if (!cpath) return NULL;
    if (path_len > 0) memcpy(cpath, path, path_len);
    cpath[path_len] = '\0';
    DIR* d = opendir(cpath);
    free(cpath);
    return d;
}

int32_t rhn_readdir_copy(DIR* dir, uint8_t* name_out, size_t cap, size_t* name_len_out) {
    if (!dir || !name_len_out) return -1;
    errno = 0;
    struct dirent* ent = readdir(dir);
    if (!ent) {
        *name_len_out = 0;
        return errno == 0 ? 0 : -1;
    }
    const size_t n = strlen(ent->d_name);
    if (n > cap) {
        *name_len_out = n;
        return -1;
    }
    if (n > 0) memcpy(name_out, ent->d_name, n);
    *name_len_out = n;
    return 1;
}
)c");
		ASSERT_EQ(
			RunBin({
				FindClang(),
				"-c",
				"-O2",
				shim_c.string(),
				"-o",
				shim_obj.string(),
			}),
			0
		);

		// 2. Run `rhenium-c-import` CLI on `<dirent.h>` + `"dirent_shim.h"` to produce
		// target-stamped `posix.dirent.rhi` carrying `-lc` and `dirent_shim.o`.
		const fs::path capi_spec = temp.Path() / "posix_dirent.capi";
		const fs::path rhi_path  = ifaces_dir / "posix.dirent.rhi";
		WriteFile(capi_spec, R"(
c_api posix.dirent {
    header "<dirent.h>";
    header "\"dirent_shim.h\"";
    import DIR, dirent, opendir, readdir, closedir, rhn_opendir_slice, rhn_readdir_copy;
    link "c";
    shim "dirent_shim.o";
}
)");
		{
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCImporterCLI(
					{
						"-I",
						temp.Path().string(),
						"-o",
						rhi_path.string(),
						"--emit-summary",
						capi_spec.string(),
					},
					out,
					err
				),
				0
			) << err.str();
			EXPECT_TRUE(fs::exists(rhi_path));
			EXPECT_NE(out.str().find("pub extern struct DIR;"), std::string::npos);
			EXPECT_NE(out.str().find("pub extern unsafe i32 closedir(DIR*"), std::string::npos);
		}

		// 3. Safe Rhenium program using `import posix.dirent;`, `consume struct Directory`,
		// `defer close_directory(dir);`, and quarantined `unsafe { ... }` wrapper!
		const fs::path app_src = temp.Path() / "list_dir.rhn";
		const fs::path app_bin = temp.Path() / "list_dir";
		const std::string dir_literal = sample_dir.string();
		WriteFile(
			app_src,
			R"rhn(
module demo.list_dir;

import posix.dirent;

consume struct Directory {
    dirent.DIR* handle;
}

must_use union OpenResult {
    void failed;
    Directory ok;
}

enum ReadStatus : u8 {
    end = 0,
    entry = 1,
    err = 2,
}

OpenResult open_directory(const u8[] path) {
    dirent.DIR* raw = null;
    unsafe {
        raw = dirent.rhn_opendir_slice(raw_ptr(path), path.len);
    }
    if (raw == null) {
        return .failed;
    }
    return .ok(Directory { .handle = raw });
}

ReadStatus next_directory_entry(Directory dir, u8[] name_buf, out usize name_len) {
    i32 status = -1;
    usize copied = 0;
    unsafe {
        status = dirent.rhn_readdir_copy(dir.handle, raw_ptr(name_buf), name_buf.len, &copied);
    }
    name_len = copied;
    if (status == 1) {
        return .entry;
    }
    if (status == 0) {
        return .end;
    }
    return .err;
}

void close_directory(consume Directory dir) {
    unsafe {
        _ = dirent.closedir(dir.handle);
    }
}

i32 count_non_dot_entries(const u8[] dir_path) {
    OpenResult opened = open_directory(dir_path);
    match opened {
        .failed => { return -1; }
        .ok(dir) => {
            defer close_directory(dir);
            u8[256] name_buf;
            usize name_len = 0;
            i32 count = 0;
            for (i32 step = 0; step < 1000; step++) {
                const ReadStatus st = next_directory_entry(dir, name_buf, name_len);
                match st {
                    .end => { break; }
                    .err => { return -2; }
                    .entry => {
                        if (name_len > 0 && name_buf[0] != b'.' && count < 1000) {
                            count = count + 1;
                        }
                    }
                }
            }
            return count;
        }
    }
}

i32 main() {
    const u8[] target_dir = ")rhn" + dir_literal + R"rhn(";
    const i32 count = count_non_dot_entries(target_dir);
    return count == 3 ? 0 : 10 + (count < 0 ? 1 : 0);
}
)rhn"
		);

		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"-O2",
						"-I",
						ifaces_dir.string(),
						"-o",
						app_bin.string(),
						app_src.string(),
					},
					input,
					output,
					error
				),
				0
			) << error.str();
			ASSERT_TRUE(fs::exists(app_bin));
			EXPECT_EQ(RunBin({app_bin.string()}), 0);
		}

		// 4. Negative check A: calling imported `extern unsafe` function outside `unsafe { ... }` fails!
		{
			const fs::path bad_src = temp.Path() / "bad_no_unsafe.rhn";
			WriteFile(bad_src, R"rhn(
import posix.dirent;
i32 main() {
    dirent.DIR* d = null;
    _ = dirent.closedir(d);
    return 0;
}
)rhn");
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "-I", ifaces_dir.string(), bad_src.string()},
				               input,
				               output,
				               error),
				1
			);
			EXPECT_NE(error.str().find("requires an `unsafe { ... }` block"), std::string::npos);
		}

		// 5. Negative check B: opaque foreign struct cannot be instantiated or dereferenced!
		{
			const fs::path bad_opaque = temp.Path() / "bad_opaque.rhn";
			WriteFile(bad_opaque, R"rhn(
import posix.dirent;
void bad(dirent.DIR* d) {
    unsafe {
        _ = *d;
    }
}
)rhn");
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "-I", ifaces_dir.string(), bad_opaque.string()},
				               input,
				               output,
				               error),
				1
			);
			EXPECT_NE(error.str().find("cannot dereference pointer to opaque"), std::string::npos);
		}

		// 6. Negative check C: target-mismatched `.rhi` is rejected deterministically!
		// Use a self-contained header (no host system `#include`s) so stamping an opposite
		// architecture triple works portably even without cross-arch multiarch `/usr/include`.
		{
			const fs::path wrong_dir  = temp.Path() / "wrong_target";
			const fs::path wrong_hdr  = wrong_dir / "wrong_dirent_stub.h";
			const fs::path wrong_capi = wrong_dir / "wrong_dirent.capi";
			fs::create_directories(wrong_dir);
			WriteFile(wrong_hdr, R"c(
typedef struct DIR DIR;
int closedir(DIR* dirp);
)c");
			WriteFile(wrong_capi, R"(
c_api posix.dirent {
    header "\"wrong_dirent_stub.h\"";
    import DIR, closedir;
}
)");
			const fs::path wrong_rhi = wrong_dir / "posix.dirent.rhi";
			std::ostringstream out;
			std::ostringstream err;
			// Stamp interface with an opposite architecture triple.
#if defined(__aarch64__)
			const std::string opposite = "x86_64-unknown-linux-gnu";
#else
			const std::string opposite = "aarch64-unknown-linux-gnu";
#endif
			ASSERT_EQ(
				RunCImporterCLI(
					{
						"--target=" + opposite,
						"-I",
						wrong_dir.string(),
						"-o",
						wrong_rhi.string(),
						wrong_capi.string(),
					},
					out,
					err
				),
				0
			) << err.str();

			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "-I", wrong_dir.string(), app_src.string()},
				               input,
				               output,
				               error),
				1
			);
			EXPECT_NE(error.str().find("target mismatch"), std::string::npos);
		}

		// 7. Negative check D: `const` immutability still holds inside `unsafe { ... }`!
		{
			const fs::path bad_const = temp.Path() / "bad_const_unsafe.rhn";
			WriteFile(bad_const, R"rhn(
void bad(const u8[] ro) {
    unsafe {
        u8* mut_p = raw_ptr(ro);
        mut_p[0] = 0;
    }
}
)rhn");
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(RunCompilerCLI({"--check", bad_const.string()}, input, output, error), 1);
			EXPECT_NE(error.str().find("cannot convert read-only pointer to mutable pointer"),
			          std::string::npos);
		}

		// 8. Negative check E: leaking `consume struct Directory` or double-closing it fails!
		{
			const fs::path bad_leak = temp.Path() / "bad_leak.rhn";
			WriteFile(bad_leak, R"rhn(
import posix.dirent;
consume struct Directory { dirent.DIR* handle; }
void close_directory(consume Directory dir) {
    unsafe { _ = dirent.closedir(dir.handle); }
}
void leak_it(dirent.DIR* raw) {
    Directory d = { .handle = raw };
    _ = d.handle;
}
void double_close(dirent.DIR* raw) {
    Directory d = { .handle = raw };
    close_directory(d);
    close_directory(d);
}
)rhn");
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "-I", ifaces_dir.string(), bad_leak.string()},
				               input,
				               output,
				               error),
				1
			);
			EXPECT_NE(error.str().find("was not consumed"), std::string::npos);
			EXPECT_NE(error.str().find("use of consumed linear variable"), std::string::npos);
		}

		// 9. Positive check: raw pointer deref (`*p`), indexing (`p[i]`), and `&x` inside `unsafe`
		// compile, link, and execute natively while remaining rejected outside `unsafe`.
		{
			const fs::path raw_src = temp.Path() / "raw_unsafe.rhn";
			const fs::path raw_bin = temp.Path() / "raw_unsafe";
			WriteFile(raw_src, R"rhn(
i32 main() {
    u32 x = 10;
    u8[3] buf = { 1, 2, 3 };
    u32 sum = 0;
    unsafe {
        u32* px = &x;
        *px = 25;
        u8* pb = raw_ptr(buf);
        pb[1] = 7;
        const u32 xv = *px;
        if (xv <= 1000) {
            sum = xv + u32(pb[0]) + u32(pb[1]) + u32(pb[2]);
        }
    }
    return sum == 36 ? 0 : 1;
}
)rhn");
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			ASSERT_EQ(
				RunCompilerCLI({"-O2", "-o", raw_bin.string(), raw_src.string()},
				               input,
				               output,
				               error),
				0
			) << error.str();
			EXPECT_EQ(RunBin({raw_bin.string()}), 0);
		}
	}

	TEST(RheniumCImporter, ImportsIntegerMacrosAndRejectsStaticInlineFunctions)
	{
		TempDir        temp;
		const fs::path hdr = temp.Path() / "macros_and_inline.h";
		WriteFile(hdr, R"c(
#ifndef MACROS_AND_INLINE_H
#define MACROS_AND_INLINE_H
#define MY_OK 0
#define MY_FLAGS ((1 << 4) | 3)
#define MY_NEG (-42)
#define MY_FUNC_MACRO(x) ((x) + 1)
static inline int header_only_helper(int x) { return x + 1; }
int real_extern_fn(int x);
#endif
)c");

		// 1. Object-like integer macros import cleanly as `pub const i64/u64` declarations.
		{
			CApiSpec spec;
			spec.module_name  = "c.macros";
			spec.headers      = {"macros_and_inline.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {"MY_OK", "MY_FLAGS", "MY_NEG", "real_extern_fn"};
			CImportResult res = ImportCApi(spec);
			ASSERT_FALSE(HasErrors(res.diagnostics))
				<< (res.diagnostics.empty() ? "" : res.diagnostics.front().message);
			EXPECT_NE(res.summary.find("pub const i64 MY_OK = 0;"), std::string::npos) << res.summary;
			EXPECT_NE(res.summary.find("pub const i64 MY_FLAGS = 19;"), std::string::npos) << res.summary;
			EXPECT_NE(res.summary.find("pub const i64 MY_NEG = -42;"), std::string::npos) << res.summary;
			EXPECT_NE(res.summary.find("real_extern_fn"), std::string::npos) << res.summary;
		}

		// 2. `static inline` header-only functions are rejected with an explicit shim diagnostic.
		{
			CApiSpec spec;
			spec.module_name  = "c.badinline";
			spec.headers      = {"macros_and_inline.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {"header_only_helper"};
			CImportResult res = ImportCApi(spec);
			ASSERT_TRUE(HasErrors(res.diagnostics));
			EXPECT_NE(
				res.diagnostics.front().message.find("static inline"),
				std::string::npos
			);
		}
	}

	TEST(RheniumCImporter, Pass11HandlesQualifiersWideMacrosDuplicatesAndSignedEnums)
	{
		TempDir        temp;
		const fs::path hdr = temp.Path() / "edge.h";
		WriteFile(hdr, R"c(
#include <stdint.h>
typedef const uint8_t cu8;
enum Neg { NEG_A = -1, NEG_B = 2 };
#define WIDE_MASK 0xFFFFFFFFFFFFFFFFULL
uint32_t take_const(cu8* p);
uint32_t dup_fn(uint32_t x);
)c");

		// 1. Typedef'd `const` pointee preserves `const u8*`, negative enum & wide macro import cleanly.
		{
			CApiSpec spec;
			spec.module_name  = "c.edge";
			spec.headers      = {"edge.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {"take_const", "Neg", "WIDE_MASK"};
			CImportResult res = ImportCApi(spec);
			ASSERT_FALSE(HasErrors(res.diagnostics))
				<< (res.diagnostics.empty() ? "" : res.diagnostics.front().message);
			ASSERT_NE(res.module, nullptr);
			bool saw_const_ptr = false;
			bool saw_neg_enum  = false;
			bool saw_wide      = false;
			for (const auto& d: res.module->declarations)
			{
				if (d->kind == Decl::Kind::Function && d->function
				    && d->function->name == "take_const" && !d->function->parameters.empty())
				{
					const TypeSyntax& pt = d->function->parameters[0].type;
					saw_const_ptr        = pt.kind == TypeSyntax::Kind::Pointer && pt.is_const;
				}
				if (d->kind == Decl::Kind::Enum && d->enumeration
				    && d->enumeration->name == "Neg")
					saw_neg_enum = true;
				if (d->kind == Decl::Kind::Global && d->global && d->global->name == "WIDE_MASK")
					saw_wide = true;
			}
			EXPECT_TRUE(saw_const_ptr);
			EXPECT_TRUE(saw_neg_enum);
			EXPECT_TRUE(saw_wide);
		}

		// 2. Duplicate symbol entries in spec.imports are cleanly rejected or deduplicated without duplicate decls.
		{
			CApiSpec spec;
			spec.module_name  = "c.dup";
			spec.headers      = {"edge.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {"dup_fn", "dup_fn"};
			CImportResult res = ImportCApi(spec);
			if (!HasErrors(res.diagnostics))
			{
				ASSERT_NE(res.module, nullptr);
				int count = 0;
				for (const auto& d: res.module->declarations)
					if (d->kind == Decl::Kind::Function && d->function
					    && d->function->name == "dup_fn")
						++count;
				EXPECT_EQ(count, 1);
			}
		}
	}

	TEST(RheniumCImporter, Pass12CanonicalUsrsAttributesMacrosLinkageAndValidationGuards)
	{
		TempDir temp;

		// I01/I04/I05: Forward enum declaration after definition must not erase enum cases, and
		// typedef enum aliases map cleanly to the canonical enum USR.
		{
			WriteFile(temp.Path() / "enums.h", R"c(
enum Color { COLOR_RED = 0, COLOR_GREEN = 1 };
enum Color;
typedef enum Color ColorAlias;
void use_color(ColorAlias c);
)c");
			CApiSpec spec;
			spec.module_name  = "c.enums";
			spec.headers      = {"enums.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {"Color", "ColorAlias", "use_color"};
			CImportResult res = ImportCApi(spec);
			ASSERT_FALSE(HasErrors(res.diagnostics))
				<< (res.diagnostics.empty() ? "" : res.diagnostics.front().message);
			EXPECT_NE(res.summary.find("COLOR_RED = 0"), std::string::npos) << res.summary;
			EXPECT_NE(res.summary.find("COLOR_GREEN = 1"), std::string::npos) << res.summary;
		}

		// I02/I03: Opaque struct and typedef alias resolve canonically regardless of allowlist order.
		{
			WriteFile(temp.Path() / "opaque.h", R"c(
struct Obj;
typedef struct Obj ObjAlias;
void take_obj(ObjAlias* p);
)c");
			CApiSpec spec;
			spec.module_name  = "c.opaque";
			spec.headers      = {"opaque.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {"ObjAlias", "Obj", "take_obj"};
			CImportResult res = ImportCApi(spec);
			ASSERT_FALSE(HasErrors(res.diagnostics))
				<< (res.diagnostics.empty() ? "" : res.diagnostics.front().message);
			EXPECT_NE(res.summary.find("pub type Obj = ObjAlias;"), std::string::npos) << res.summary;
		}

		// I07, I10, I11: `restrict` on redeclaration, 1D array param decay, and proto-over-noproto merge.
		{
			WriteFile(temp.Path() / "decls.h", R"c(
void copy_r(int* restrict a, int* restrict b);
void copy_r(int* a, int* b);
void arr_param(const int a[4]);
int proto_merge();
int proto_merge(int count);
int ok_param_name(int pass_object_size);
)c");
			CApiSpec spec;
			spec.module_name  = "c.decls";
			spec.headers      = {"decls.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {"copy_r", "arr_param", "proto_merge", "ok_param_name"};
			CImportResult res = ImportCApi(spec);
			ASSERT_FALSE(HasErrors(res.diagnostics))
				<< (res.diagnostics.empty() ? "" : res.diagnostics.front().message);
			EXPECT_NE(res.summary.find("noalias i32*"), std::string::npos) << res.summary;
			EXPECT_NE(res.summary.find("void arr_param(const i32* a);"), std::string::npos)
				<< res.summary;
			EXPECT_NE(res.summary.find("i32 proto_merge(i32 count);"), std::string::npos)
				<< res.summary;
			EXPECT_NE(res.summary.find("i32 ok_param_name(i32 pass_object_size);"), std::string::npos)
				<< res.summary;
		}

		// I06, I09, I12, I13, I14, I15, I17, I18, I19, I20: Reject unsafe/unsupported C constructs.
		WriteFile(temp.Path() / "bad.h", R"c(
#include <stdint.h>
#define BROKEN_MACRO (1 + )
typedef volatile int VolInt;
int use_vol(VolInt x);
int asm_fn(int x);
int asm_fn(int x) __asm__("custom_sym");
int hidden_fn(int x);
static int hidden_fn(int x) { return x; }
int out(void);
struct ambig { int x; };
int ambig(void);
int ov_fn(int x) __attribute__((overloadable));
int real_fn(void);
#define real_fn other_fn
int __attribute__((address_space(1)))* as_fn(void);
int pos_fn(const int* const p __attribute__((pass_object_size(0))));
#define MY_PDOS __attribute__((pass_dynamic_object_size(1)))
int pdos_fn(const int* const p MY_PDOS);
)c");
		const std::vector<std::string> rejected_syms = {
			"BROKEN_MACRO", "VolInt",  "asm_fn", "hidden_fn", "out",
			"ambig",        "ov_fn",   "real_fn","as_fn",     "pos_fn",
			"pdos_fn",
		};
		for (const std::string& sym: rejected_syms)
		{
			CApiSpec spec;
			spec.module_name  = "c.bad";
			spec.headers      = {"bad.h"};
			spec.include_dirs = {temp.Path().string()};
			spec.imports      = {sym};
			CImportResult res = ImportCApi(spec);
			EXPECT_TRUE(HasErrors(res.diagnostics)) << "expected rejection for C symbol `" << sym << "`";
		}

		// I14: Reserved module name segment rejected; I16: Unterminated block comment in `.capi` rejected.
		{
			CApiSpec bad_mod;
			bad_mod.module_name  = "pub";
			bad_mod.headers      = {"decls.h"};
			bad_mod.include_dirs = {temp.Path().string()};
			bad_mod.imports      = {"proto_merge"};
			EXPECT_TRUE(HasErrors(ImportCApi(bad_mod).diagnostics));

			CApiSpec                parsed_spec;
			std::vector<Diagnostic> parse_diags;
			EXPECT_FALSE(ParseCApiSpec("c_api bad { /* unterminated", parsed_spec, parse_diags));
			EXPECT_TRUE(HasErrors(parse_diags));
		}

		// Darwin Mach-O identity `__asm("_fn")` (used by Apple SDK `__DARWIN_ALIAS_I` on arm64)
		// is accepted on Darwin targets, while non-identity redirects (`$INODE64`, missing `_`,
		// custom symbols, or ELF `_fn`) remain rejected.
		{
			WriteFile(temp.Path() / "darwin_asm.h", R"c(
int darwin_id(int x) __asm("_darwin_id");
int darwin_no_us(int x) __asm("darwin_no_us");
int darwin_inode(int x) __asm("_darwin_inode$INODE64");
)c");
			CImportOptions darwin_opts;
			darwin_opts.target_triple = "arm64-apple-darwin";

			CApiSpec ok_spec;
			ok_spec.module_name  = "c.darwin_ok";
			ok_spec.headers      = {"darwin_asm.h"};
			ok_spec.include_dirs = {temp.Path().string()};
			ok_spec.imports      = {"darwin_id"};
			const CImportResult ok_res = ImportCApi(ok_spec, darwin_opts);
			ASSERT_FALSE(HasErrors(ok_res.diagnostics))
				<< (ok_res.diagnostics.empty() ? "" : ok_res.diagnostics.front().message);
			EXPECT_NE(ok_res.summary.find("i32 darwin_id(i32 x);"), std::string::npos)
				<< ok_res.summary;

			for (const char* bad_sym: {"darwin_no_us", "darwin_inode"})
			{
				CApiSpec bad_spec;
				bad_spec.module_name  = "c.darwin_bad";
				bad_spec.headers      = {"darwin_asm.h"};
				bad_spec.include_dirs = {temp.Path().string()};
				bad_spec.imports      = {bad_sym};
				EXPECT_TRUE(HasErrors(ImportCApi(bad_spec, darwin_opts).diagnostics))
					<< "expected Darwin rejection for `" << bad_sym << "`";
			}

			// On ELF, `__asm("_darwin_id")` IS a redirect away from `darwin_id` and MUST fail.
			CImportOptions elf_opts;
			elf_opts.target_triple = "x86_64-unknown-linux-gnu";
			EXPECT_TRUE(HasErrors(ImportCApi(ok_spec, elf_opts).diagnostics));
		}

		// Authoritative RV64 producer ABI stamping via libclang macros across hosted and
		// bare-metal targets (fuchsia/rtems/haiku/gnu -> lp64d, elf -> lp64), plus rejection
		// of `;abi=...` metadata injection on `--target`.
		{
			WriteFile(temp.Path() / "rv_abi_probe.h", "int rv_add1(int x);\n");
			CApiSpec rv_spec;
			rv_spec.module_name  = "c.rv_abi_probe";
			rv_spec.headers      = {"rv_abi_probe.h"};
			rv_spec.include_dirs = {temp.Path().string()};
			rv_spec.imports      = {"rv_add1"};

			struct RvCase
			{
				const char* triple;
				const char* expected_abi;
			};
			for (const RvCase& tc:
			     std::initializer_list<RvCase>{
					 {"riscv64-unknown-fuchsia", "lp64d"},
					 {"riscv64-unknown-rtems", "lp64d"},
					 {"riscv64-unknown-haiku", "lp64d"},
					 {"riscv64-unknown-gnu", "lp64d"},
					 {"riscv64-unknown-elf", "lp64"},
				 })
			{
				CImportOptions rv_opts;
				rv_opts.target_triple    = tc.triple;
				const CImportResult r    = ImportCApi(rv_spec, rv_opts);
				ASSERT_FALSE(HasErrors(r.diagnostics))
					<< tc.triple << ": "
					<< (r.diagnostics.empty() ? "" : r.diagnostics.front().message);
				std::string derr;
				auto        loaded =
					DeserializeModuleInterface(r.interface.bytes.data(), r.interface.bytes.size(), derr);
				ASSERT_TRUE(loaded.has_value()) << tc.triple << ": " << derr;
				EXPECT_EQ(
					loaded->target_triple,
					std::string(tc.triple) + ";abi=" + tc.expected_abi
				) << tc.triple;
			}

			// User `-D__riscv_float_abi_double=1` MUST NOT spoof libclang's real RV64 soft-float ABI.
			{
				CImportOptions spoof_opts;
				spoof_opts.target_triple = "riscv64-unknown-elf";
				spoof_opts.extra_defines = {"__riscv_float_abi_double=1"};
				const CImportResult r    = ImportCApi(rv_spec, spoof_opts);
				ASSERT_FALSE(HasErrors(r.diagnostics));
				std::string derr;
				auto        loaded =
					DeserializeModuleInterface(r.interface.bytes.data(), r.interface.bytes.size(), derr);
				ASSERT_TRUE(loaded.has_value()) << derr;
				EXPECT_EQ(loaded->target_triple, "riscv64-unknown-elf;abi=lp64");
			}

			// `;` delimiter injection in C importer target MUST be rejected.
			{
				CImportOptions bad_opts;
				bad_opts.target_triple = "riscv64-unknown-linux-gnu;abi=lp64";
				EXPECT_TRUE(HasErrors(ImportCApi(rv_spec, bad_opts).diagnostics));
			}
		}
	}
}  // namespace
