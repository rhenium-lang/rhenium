#include "Compiler.h"
#include "std_io_os_test_bridge.h"

#include <gtest/gtest.h>

#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <string>
#include <vector>

#ifndef _WIN32
#include <unistd.h>
#endif

namespace
{
	namespace fs = std::filesystem;
	using namespace Rhenium;

	const uint8_t* AsBytes(const std::string& s)
	{
		return reinterpret_cast<const uint8_t*>(s.data());
	}

	struct ScopedTempDir
	{
		fs::path path;

		ScopedTempDir()
		{
			std::string       tmpl = (fs::temp_directory_path() / "rhenium_std_io_os_XXXXXX").string();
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

	std::string FindStdInterfaceDir()
	{
		if (const char* env_dir = std::getenv("RHENIUM_STD_IFACE_DIR"); env_dir != nullptr && env_dir[0] != '\0') {
			if (fs::exists(fs::path(env_dir) / "std.io.rhi") && fs::exists(fs::path(env_dir) / "std.os.rhi"))
				return env_dir;
		}
		for (const char* dir : {".", "build/std/ifaces"})
		{
			if (fs::exists(fs::path(dir) / "std.io.rhi")
			    && fs::exists(fs::path(dir) / "std.os.rhi"))
				return dir;
		}
		std::error_code ec;
		for (const auto& entry : fs::recursive_directory_iterator(fs::current_path(), ec))
		{
			if (entry.is_regular_file(ec) && entry.path().filename() == "std.io.rhi")
				return entry.path().parent_path().string();
		}
		return ".";
	}

	CompileResult CheckSnippet(const std::string& source, const std::string& iface_dir)
	{
		CompileOptions opts;
		opts.input_name     = "snippet.rhn";
		opts.check_only     = true;
		opts.link           = false;
		opts.forbid_abort_alloc = true;
		opts.module_paths.push_back(iface_dir);
		return Compiler().Compile(source, opts);
	}

	bool HasError(const CompileResult& res)
	{
		for (const auto& d : res.diagnostics)
			if (d.severity == DiagnosticSeverity::Error)
				return true;
		return false;
	}

	bool HasDiagnosticContaining(const CompileResult& res, const std::string& needle)
	{
		for (const auto& d : res.diagnostics)
		{
			if (d.message.find(needle) != std::string::npos
			    || d.detail.find(needle) != std::string::npos)
				return true;
		}
		return false;
	}

	TEST(StdIoRuntime, FileRoundTripErrorsAndMkdirAll)
	{
		ScopedTempDir     tmp;
		const std::string nested_dir = (tmp.path / "a/b/c").string();
		EXPECT_EQ(t_io_mkdir_all(AsBytes(nested_dir), nested_dir.size()), 0);
		// Idempotent on existing directory and trailing slash.
		const std::string nested_slash = nested_dir + "/";
		EXPECT_EQ(t_io_mkdir_all(AsBytes(nested_slash), nested_slash.size()), 0);

		const std::string file_path = nested_dir + "/hello.bin";
		const std::string payload("Rhenium\0std.io\n12345", 20);
		ASSERT_EQ(payload.size(), 20u);
		EXPECT_EQ(
			t_io_write_file(
				AsBytes(file_path), file_path.size(), AsBytes(payload), payload.size()
			),
			0
		);

		// Reading into exact-size buffer succeeds.
		std::vector<uint8_t> exact_buf(payload.size(), 0xCC);
		size_t               got = 999;
		EXPECT_EQ(
			t_io_read_file_into(
				AsBytes(file_path), file_path.size(), exact_buf.data(), exact_buf.size(), &got
			),
			0
		);
		EXPECT_EQ(got, payload.size());
		EXPECT_EQ(std::memcmp(exact_buf.data(), payload.data(), payload.size()), 0);

		// Reading into 1-byte-short buffer returns IoError.buffer_too_small (9) with n == 0.
		std::vector<uint8_t> short_buf(payload.size() - 1, 0xCC);
		got = 999;
		EXPECT_EQ(
			t_io_read_file_into(
				AsBytes(file_path), file_path.size(), short_buf.data(), short_buf.size(), &got
			),
			9
		);
		EXPECT_EQ(got, 0u);

		// Open + file_size + read_all + defer close.
		std::vector<uint8_t> big_buf(64, 0);
		uint64_t             fsz = 0;
		got                      = 0;
		EXPECT_EQ(
			t_io_open_size_read_defer(
				AsBytes(file_path), file_path.size(), big_buf.data(), big_buf.size(), &fsz, &got
			),
			0
		);
		EXPECT_EQ(fsz, payload.size());
		EXPECT_EQ(got, payload.size());
		EXPECT_EQ(std::memcmp(big_buf.data(), payload.data(), payload.size()), 0);

		// Truncating overwrite to empty file succeeds and reads 0 bytes even into 0-byte buffer.
		EXPECT_EQ(t_io_write_file(AsBytes(file_path), file_path.size(), nullptr, 0), 0);
		got = 99;
		EXPECT_EQ(t_io_read_file_into(AsBytes(file_path), file_path.size(), nullptr, 0, &got), 0);
		EXPECT_EQ(got, 0u);

		// mkdir_all through an existing regular file must fail with not_directory (5).
		const std::string bad_subdir = file_path + "/child";
		EXPECT_EQ(t_io_mkdir_all(AsBytes(bad_subdir), bad_subdir.size()), 5);
		EXPECT_EQ(t_io_mkdir_all(AsBytes(file_path), file_path.size()), 5);

		// Missing file -> not_found (2).
		const std::string missing = (tmp.path / "does_not_exist").string();
		EXPECT_EQ(t_io_read_file_into(AsBytes(missing), missing.size(), big_buf.data(), big_buf.size(), &got), 2);

		// Opening a directory -> is_directory (6).
		EXPECT_EQ(t_io_read_file_into(AsBytes(nested_dir), nested_dir.size(), big_buf.data(), big_buf.size(), &got), 6);

		// Empty path and embedded NUL in path -> invalid_arg (1).
		EXPECT_EQ(t_io_read_file_into(nullptr, 0, big_buf.data(), big_buf.size(), &got), 1);
		std::string nul_path = file_path;
		nul_path.push_back('\0');
		nul_path += "tail";
		EXPECT_EQ(t_io_read_file_into(AsBytes(nul_path), nul_path.size(), big_buf.data(), big_buf.size(), &got), 1);
		EXPECT_EQ(t_io_write_file(AsBytes(nul_path), nul_path.size(), AsBytes(payload), 1), 1);
		EXPECT_EQ(t_io_mkdir_all(AsBytes(nul_path), nul_path.size()), 1);

		// Portable standard stream writes (0 bytes).
		EXPECT_EQ(t_io_write_stdout_empty(), 0);
		EXPECT_EQ(t_io_write_stderr_empty(), 0);
	}

	TEST(StdOsRuntime, ArgsEnvAndMonotonicClock)
	{
		// On first invocation before init_args: arg_count is 0, arg_copy returns not_initialized (6).
		static bool initialized_once = false;
		uint8_t     buf[32]          = {};
		size_t      got              = 99;
		if (!initialized_once)
		{
			EXPECT_EQ(t_os_arg_count(), 0u);
			EXPECT_EQ(t_os_arg_copy(0, buf, sizeof(buf), &got), 6);
			EXPECT_EQ(got, 0u);
		}

		// Register process-lifetime argv including an empty argument and spaces.
		static char  a0[]   = "prog";
		static char  a1[]   = "";
		static char  a2[]   = "hello world";
		static char* argv[] = {a0, a1, a2, nullptr};
		t_os_init_args(3, reinterpret_cast<int8_t**>(argv));
		initialized_once = true;

		EXPECT_EQ(t_os_arg_count(), 3u);
		EXPECT_EQ(t_os_arg_copy(0, buf, sizeof(buf), &got), 0);
		EXPECT_EQ(std::string(reinterpret_cast<char*>(buf), got), "prog");

		// Empty argument succeeds with 0 bytes even into 0-length destination.
		got = 99;
		EXPECT_EQ(t_os_arg_copy(1, nullptr, 0, &got), 0);
		EXPECT_EQ(got, 0u);

		// Undersized buffer returns buffer_too_small (4), n == 0, and leaves dst untouched.
		std::memset(buf, 0xA5, sizeof(buf));
		got = 99;
		EXPECT_EQ(t_os_arg_copy(2, buf, 5, &got), 4);
		EXPECT_EQ(got, 0u);
		EXPECT_EQ(buf[0], 0xA5);
		EXPECT_EQ(buf[4], 0xA5);

		// Exact-size buffer succeeds.
		EXPECT_EQ(t_os_arg_copy(2, buf, 11, &got), 0);
		EXPECT_EQ(got, 11u);
		EXPECT_EQ(std::string(reinterpret_cast<char*>(buf), got), "hello world");

		// Out of range -> out_of_range (2).
		EXPECT_EQ(t_os_arg_copy(3, buf, sizeof(buf), &got), 2);

		// Environment tests.
		ASSERT_EQ(setenv("RHN_STD_TEST_VAR", "val123", 1), 0);
		ASSERT_EQ(setenv("RHN_STD_TEST_EMPTY", "", 1), 0);
		unsetenv("RHN_STD_TEST_MISSING");

		const std::string kVar   = "RHN_STD_TEST_VAR";
		const std::string kEmpty = "RHN_STD_TEST_EMPTY";
		const std::string kMiss  = "RHN_STD_TEST_MISSING";

		// Undersized buffer leaves dst untouched and returns buffer_too_small (4).
		std::memset(buf, 0x5C, sizeof(buf));
		EXPECT_EQ(t_os_env_copy(AsBytes(kVar), kVar.size(), buf, 3, &got), 4);
		EXPECT_EQ(got, 0u);
		EXPECT_EQ(buf[0], 0x5C);

		// Exact size succeeds.
		EXPECT_EQ(t_os_env_copy(AsBytes(kVar), kVar.size(), buf, 6, &got), 0);
		EXPECT_EQ(std::string(reinterpret_cast<char*>(buf), got), "val123");

		// Existing empty env var succeeds with n == 0; missing returns not_found (3).
		got = 99;
		EXPECT_EQ(t_os_env_copy(AsBytes(kEmpty), kEmpty.size(), nullptr, 0, &got), 0);
		EXPECT_EQ(got, 0u);
		EXPECT_EQ(t_os_env_copy(AsBytes(kMiss), kMiss.size(), buf, sizeof(buf), &got), 3);

		// Invalid env names (empty, '=', embedded NUL) -> invalid_arg (1).
		EXPECT_EQ(t_os_env_copy(nullptr, 0, buf, sizeof(buf), &got), 1);
		const std::string kEq = "A=B";
		EXPECT_EQ(t_os_env_copy(AsBytes(kEq), kEq.size(), buf, sizeof(buf), &got), 1);
		std::string kNul = "AB";
		kNul.push_back('\0');
		kNul += "C";
		EXPECT_EQ(t_os_env_copy(AsBytes(kNul), kNul.size(), buf, sizeof(buf), &got), 1);

		unsetenv("RHN_STD_TEST_VAR");
		unsetenv("RHN_STD_TEST_EMPTY");

		// Monotonic clock is valid and non-decreasing.
		uint64_t t1 = 0;
		uint64_t t2 = 0;
		EXPECT_EQ(t_os_monotonic_ns(&t1), 0);
		EXPECT_EQ(t_os_monotonic_ns(&t2), 0);
		EXPECT_GT(t1, 0u);
		EXPECT_GE(t2, t1);
	}

	TEST(StdIoCompileFail, LinearFileOwnershipAndSafetyChecks)
	{
		const std::string iface_dir = FindStdInterfaceDir();
		ASSERT_TRUE(fs::exists(fs::path(iface_dir) / "std.io.rhi")) << "iface_dir=" << iface_dir;

		// Positive check: `defer { _ = io.close(f); }` with early returns verifies cleanly.
		{
			const CompileResult res = CheckSnippet(
				R"rhn(
import std.io;

i32 good(const u8[] path, u8[] dst) {
    match io.open_read(path) {
        .err(_) => { return 1; }
        .ok(f) => {
            defer { _ = io.close(f); }
            u64 sz = 0;
            match io.file_size(f, sz) {
                .err(_) => { return 2; }
                .ok => {}
            }
            usize n = 0;
            match io.read(f, dst, n) {
                .err(_) => { return 3; }
                .ok => { return dst[0..n].len > 0 ? 0 : 4; }
            }
        }
    }
}
)rhn",
				iface_dir
			);
			EXPECT_FALSE(HasError(res));
		}

		// Negative 1: leaking `consume struct File` on scope exit must fail!
		{
			const CompileResult res = CheckSnippet(
				R"rhn(
import std.io;

i32 leak_file(const u8[] path) {
    match io.open_read(path) {
        .err(_) => { return 1; }
        .ok(f) => {
            u64 sz = 0;
            _ = io.file_size(f, sz);
            return 0;
        }
    }
}
)rhn",
				iface_dir
			);
			EXPECT_TRUE(HasError(res));
			EXPECT_TRUE(HasDiagnosticContaining(res, "linear") || HasDiagnosticContaining(res, "consume"));
		}

		// Negative 2: leaking `File` on an early-return branch must fail!
		{
			const CompileResult res = CheckSnippet(
				R"rhn(
import std.io;

i32 leak_branch(const u8[] path, bool early) {
    match io.open_read(path) {
        .err(_) => { return 1; }
        .ok(f) => {
            if (early) {
                return 2;
            }
            _ = io.close(f);
            return 0;
        }
    }
}
)rhn",
				iface_dir
			);
			EXPECT_TRUE(HasError(res));
		}

		// Negative 3: double-closing `File` must fail!
		{
			const CompileResult res = CheckSnippet(
				R"rhn(
import std.io;

i32 double_close(const u8[] path) {
    match io.open_read(path) {
        .err(_) => { return 1; }
        .ok(f) => {
            _ = io.close(f);
            _ = io.close(f);
            return 0;
        }
    }
}
)rhn",
				iface_dir
			);
			EXPECT_TRUE(HasError(res));
		}

		// Negative 4: use-after-close (`io.read` after `io.close`) must fail!
		{
			const CompileResult res = CheckSnippet(
				R"rhn(
import std.io;

i32 use_after_close(const u8[] path, u8[] dst) {
    match io.open_read(path) {
        .err(_) => { return 1; }
        .ok(f) => {
            _ = io.close(f);
            usize n = 0;
            _ = io.read(f, dst, n);
            return 0;
        }
    }
}
)rhn",
				iface_dir
			);
			EXPECT_TRUE(HasError(res));
		}

		// Negative 5: silently discarding `must_use` `IoResult` must fail!
		{
			const CompileResult res = CheckSnippet(
				R"rhn(
import std.io;

void ignore_must_use(const u8[] path) {
    io.mkdir_all(path);
}
)rhn",
				iface_dir
			);
			EXPECT_TRUE(HasError(res));
		}

		// Negative 6: calling `os.init_args` outside `unsafe { ... }` must fail!
		{
			const CompileResult res = CheckSnippet(
				R"rhn(
import std.os;

void bad_init(i32 argc, c_char** argv) {
    os.init_args(argc, argv);
}
)rhn",
				iface_dir
			);
			EXPECT_TRUE(HasError(res));
		}
	}
}  // namespace
