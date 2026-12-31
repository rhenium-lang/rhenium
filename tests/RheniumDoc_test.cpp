#include "Json.h"

#include <gtest/gtest.h>

#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace
{
	namespace fs = std::filesystem;
	using json   = Rhenium::JsonValue;

	std::string ReadFile(const fs::path& p)
	{
		std::ifstream in(p, std::ios::binary);
		EXPECT_TRUE(in.good()) << "failed to open " << p;
		std::ostringstream ss;
		ss << in.rdbuf();
		return ss.str();
	}

	void WriteFile(const fs::path& p, const std::string& content)
	{
		fs::create_directories(p.parent_path());
		std::ofstream out(p, std::ios::binary);
		ASSERT_TRUE(out.good()) << "failed to write " << p;
		out << content;
	}

	fs::path FindResource(const std::string& rel)
	{
		if (rel == "rhenium_doc" || rel == "rhenium-doc")
		{
			if (const char* env_bin = std::getenv("RHENIUM_DOC");
			    env_bin != nullptr && env_bin[0] != '\0' && fs::exists(env_bin))
				return fs::absolute(fs::path(env_bin));
		}
		if (rel == "rhenium_doctest" || rel == "rhenium-doctest")
		{
			if (const char* env_bin = std::getenv("RHENIUM_DOCTEST");
			    env_bin != nullptr && env_bin[0] != '\0' && fs::exists(env_bin))
				return fs::absolute(fs::path(env_bin));
		}
		if (rel == "rhenium_lsp" || rel == "rhenium-lsp")
		{
			if (const char* env_bin = std::getenv("RHENIUM_LSP");
			    env_bin != nullptr && env_bin[0] != '\0' && fs::exists(env_bin))
				return fs::absolute(fs::path(env_bin));
		}
		if (rel == "rhenium_lsp_annotate" || rel == "rhenium-lsp-annotate")
		{
			if (const char* env_bin = std::getenv("RHENIUM_LSP_ANNOTATE");
			    env_bin != nullptr && env_bin[0] != '\0' && fs::exists(env_bin))
				return fs::absolute(fs::path(env_bin));
		}
		for (const fs::path& cand :
		     {fs::path(rel), fs::path("build/bin") / rel})
		{
			if (fs::exists(cand))
				return fs::absolute(cand);
		}
		std::error_code   ec;
		const std::string fname = fs::path(rel).filename().string();
		for (const auto& entry : fs::recursive_directory_iterator(fs::current_path(), ec))
		{
			if (entry.is_regular_file(ec) && entry.path().filename() == fname)
				return fs::absolute(entry.path());
		}
		return {};
	}

	int RunProcess(const std::vector<std::string>& args)
	{
		std::vector<char*> argv;
		argv.reserve(args.size() + 1);
		for (const std::string& s : args)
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
			std::string       tmpl = (fs::temp_directory_path() / "rhenium_doc_test_XXXXXX").string();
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

	TEST(RheniumDocPureRhenium, RejectsRemovedEmitBuiltinsIncMode)
	{
		const fs::path bin = FindResource("rhenium-doc");
		const fs::path def = FindResource("spec/builtins.def");
		ASSERT_FALSE(bin.empty());
		ASSERT_FALSE(def.empty());

		ScopedTempDir  tmp;
		const fs::path out_inc = tmp.path / "BuiltinsCatalog.inc";
		EXPECT_EQ(
			RunProcess({bin.string(), "--emit-builtins-inc", def.string(), out_inc.string()}),
			2
		);
		EXPECT_FALSE(fs::exists(out_inc));
	}

	TEST(RheniumDocPureRhenium, DoctestRunnerDistinguishesCheckCompileFailCrashAndTimeout)
	{
		const fs::path runner = FindResource("rhenium-doctest");
		ASSERT_FALSE(runner.empty());

		ScopedTempDir  tmp;
		const fs::path fake_compiler = tmp.path / "fake_rheniumc.sh";
		WriteFile(
			fake_compiler,
			"#!/bin/sh\n"
			"if [ \"$1\" != \"--check\" ] || [ \"$2\" != \"--diagnostics=json\" ]; then\n"
			"  echo 'unexpected flags' >&2\n"
			"  exit 2\n"
			"fi\n"
			"src=\"$3\"\n"
			"content=\"$(cat \"$src\")\"\n"
			"case \"$content\" in\n"
			"  *OK_CASE*) echo '{\"ok\":true,\"diagnostics\":[]}' >&2; exit 0 ;;\n"
			"  *DIAG_FAIL*) echo '{\"ok\":false,\"diagnostics\":[{\"severity\":\"error\",\"message\":\"bad proof\"}]}' >&2; exit 1 ;;\n"
			"  *DRIVER_ERR*) echo 'rheniumc: cannot read input: Permission denied' >&2; exit 1 ;;\n"
			"  *CLI_ERR*) echo 'rheniumc: bad flag' >&2; exit 2 ;;\n"
			"  *SILENT_FAIL*) exit 1 ;;\n"
			"  *CRASH_CASE*) kill -9 $$ ;;\n"
			"  *HANG_CASE*) sleep 30 ;;\n"
			"  *) exit 0 ;;\n"
			"esac\n"
		);
		ASSERT_EQ(chmod(fake_compiler.c_str(), 0755), 0);

		const fs::path non_exec = tmp.path / "not_executable.sh";
		WriteFile(non_exec, "#!/bin/sh\nexit 0\n");
		ASSERT_EQ(chmod(non_exec.c_str(), 0644), 0);

		// 1. Passing manifest with check, compile_fail, and fail modes + parallel 32-entry stress
		const fs::path pass_jsonl = tmp.path / "pass.jsonl";
		{
			std::ostringstream ss;
			ss << "{\"id\":\"t1\",\"mode\":\"check\",\"code\":\"// OK_CASE\"}\n"
			   << "{\"page\":\"p\",\"index\":1,\"mode\":\"compile_fail\",\"code\":\"// DIAG_FAIL\"}\n"
			   << "{\"source\":\"s\",\"index\":2,\"mode\":\"fail\",\"code\":\"// DIAG_FAIL\"}\n";
			for (int i = 0; i < 32; ++i)
			{
				if (i % 2 == 0)
					ss << "{\"id\":\"par_" << i << "\",\"mode\":\"check\",\"code\":\"// OK_CASE\"}\n";
				else
					ss << "{\"id\":\"par_" << i
					   << "\",\"mode\":\"compile_fail\",\"code\":\"// DIAG_FAIL\"}\n";
			}
			WriteFile(pass_jsonl, ss.str());
		}
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 pass_jsonl.string(), "--jobs", "4", "--timeout", "10"}
			),
			0
		);

		// 2. Missing compiler binary MUST fail even on compile_fail/fail-only manifest!
		const fs::path neg_only = tmp.path / "neg_only.jsonl";
		WriteFile(
			neg_only,
			"{\"id\":\"n1\",\"mode\":\"compile_fail\",\"code\":\"// DIAG_FAIL\"}\n"
			"{\"id\":\"n2\",\"mode\":\"fail\",\"code\":\"// DIAG_FAIL\"}\n"
		);
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", (tmp.path / "does_not_exist_rheniumc").string(),
				 "--doctests", neg_only.string(), "--jobs", "1", "--timeout", "5"}
			),
			1
		);

		// 3. Non-executable compiler path MUST fail even on compile_fail!
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", non_exec.string(), "--doctests", neg_only.string(),
				 "--jobs", "1", "--timeout", "5"}
			),
			1
		);

		// 4. Plain-text driver error (exit 1 without JSON diagnostics) MUST fail compile_fail!
		const fs::path driver_err_jsonl = tmp.path / "driver_err.jsonl";
		WriteFile(
			driver_err_jsonl,
			"{\"id\":\"d1\",\"mode\":\"compile_fail\",\"code\":\"// DRIVER_ERR\"}\n"
		);
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 driver_err_jsonl.string(), "--jobs", "1", "--timeout", "5"}
			),
			1
		);

		// 5. CLI error (exit 2) MUST fail compile_fail!
		const fs::path cli_err_jsonl = tmp.path / "cli_err.jsonl";
		WriteFile(
			cli_err_jsonl,
			"{\"id\":\"e1\",\"mode\":\"compile_fail\",\"code\":\"// CLI_ERR\"}\n"
		);
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 cli_err_jsonl.string(), "--jobs", "1", "--timeout", "5"}
			),
			1
		);

		// 6. Crash on compile_fail MUST fail (never treated as valid diagnostic failure!)
		const fs::path crash_jsonl = tmp.path / "crash.jsonl";
		WriteFile(crash_jsonl, "{\"id\":\"c1\",\"mode\":\"compile_fail\",\"code\":\"// CRASH_CASE\"}\n");
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 crash_jsonl.string(), "--jobs", "1", "--timeout", "5"}
			),
			1
		);

		// 7. Silent non-zero exit on compile_fail MUST fail
		const fs::path silent_jsonl = tmp.path / "silent.jsonl";
		WriteFile(
			silent_jsonl,
			"{\"id\":\"s1\",\"mode\":\"compile_fail\",\"code\":\"// SILENT_FAIL\"}\n"
		);
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 silent_jsonl.string(), "--jobs", "1", "--timeout", "5"}
			),
			1
		);

		// 8. Clean exit 0 on compile_fail MUST fail
		const fs::path unexpected_ok = tmp.path / "unexpected_ok.jsonl";
		WriteFile(
			unexpected_ok,
			"{\"id\":\"u1\",\"mode\":\"compile_fail\",\"code\":\"// OK_CASE\"}\n"
		);
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 unexpected_ok.string(), "--jobs", "1", "--timeout", "5"}
			),
			1
		);

		// 9. Timeout MUST kill child and fail
		const fs::path hang_jsonl = tmp.path / "hang.jsonl";
		WriteFile(hang_jsonl, "{\"id\":\"h1\",\"mode\":\"check\",\"code\":\"// HANG_CASE\"}\n");
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 hang_jsonl.string(), "--jobs", "1", "--timeout", "1"}
			),
			1
		);

		// 10. Inherited closed STDERR_FILENO must not lose child stderr diagnostics!
		{
			const pid_t pid = fork();
			ASSERT_GE(pid, 0);
			if (pid == 0)
			{
				close(STDERR_FILENO);
				execl(
					runner.c_str(),
					runner.c_str(),
					"--rheniumc",
					fake_compiler.c_str(),
					"--doctests",
					neg_only.c_str(),
					"--jobs",
					"1",
					"--timeout",
					"5",
					nullptr
				);
				_exit(127);
			}
			int status = 0;
			ASSERT_EQ(waitpid(pid, &status, 0), pid);
			ASSERT_TRUE(WIFEXITED(status));
			EXPECT_EQ(WEXITSTATUS(status), 0);
		}

		// 11. Invalid JSONL MUST exit 2
		const fs::path bad_jsonl = tmp.path / "bad.jsonl";
		WriteFile(bad_jsonl, "{not valid json\n");
		EXPECT_EQ(
			RunProcess(
				{runner.string(), "--rheniumc", fake_compiler.string(), "--doctests",
				 bad_jsonl.string()}
			),
			2
		);
	}

	TEST(RheniumDocPureRhenium, BuildSiteAndValidateOutputsAndRejections)
	{
		const fs::path bin = FindResource("rhenium-doc");
		const fs::path def = FindResource("spec/builtins.def");
		ASSERT_FALSE(bin.empty());
		ASSERT_FALSE(def.empty());

		ScopedTempDir tmp;
		const fs::path docs_dir  = tmp.path / "docs";
		const fs::path theme_dir = tmp.path / "theme";
		const fs::path out_site  = tmp.path / "out_site";
		const fs::path out_agent = tmp.path / "out_agent";
		const fs::path out_dt    = tmp.path / "doctests.jsonl";

		// Minimal theme + all 20 KaTeX font placeholders.
		WriteFile(theme_dir / "rhenium-docs.css", "body{}\n");
		WriteFile(theme_dir / "rhenium-docs.js", "// js\n");
		WriteFile(theme_dir / "katex/katex.min.css", ".katex{}\n");
		WriteFile(theme_dir / "katex/katex.min.js", "// katex\n");
		static const char* kFonts[] = {
			"KaTeX_AMS-Regular.woff2",         "KaTeX_Caligraphic-Bold.woff2",
			"KaTeX_Caligraphic-Regular.woff2", "KaTeX_Fraktur-Bold.woff2",
			"KaTeX_Fraktur-Regular.woff2",     "KaTeX_Main-Bold.woff2",
			"KaTeX_Main-BoldItalic.woff2",     "KaTeX_Main-Italic.woff2",
			"KaTeX_Main-Regular.woff2",        "KaTeX_Math-BoldItalic.woff2",
			"KaTeX_Math-Italic.woff2",         "KaTeX_SansSerif-Bold.woff2",
			"KaTeX_SansSerif-Italic.woff2",    "KaTeX_SansSerif-Regular.woff2",
			"KaTeX_Script-Regular.woff2",      "KaTeX_Size1-Regular.woff2",
			"KaTeX_Size2-Regular.woff2",       "KaTeX_Size3-Regular.woff2",
			"KaTeX_Size4-Regular.woff2",       "KaTeX_Typewriter-Regular.woff2",
		};
		for (const char* font : kFonts)
			WriteFile(theme_dir / "katex/fonts" / font, "WOFF2");

		WriteFile(
			docs_dir / "index.md",
			"# Welcome\n\nMath $x + 1$ and code:\n\n```rhenium\ni32 main() { return 0; }\n```\n"
		);
		WriteFile(
			docs_dir / "site.manifest",
			"# comment\n"
			"Get Started\tindex\tHome\tindex.md\tmd\tHome page excerpt.\n"
			"Builtins Reference\treference/scalar\tScalar Builtins\tscalar_all\tbuiltins\tScalar reference.\n"
		);

		const int rc = RunProcess({
			bin.string(),
			"--build-site",
			"--docs-dir",
			docs_dir.string(),
			"--builtins",
			def.string(),
			"--theme",
			theme_dir.string(),
			"--out-site",
			out_site.string(),
			"--out-agent",
			out_agent.string(),
			"--out-doctests",
			out_dt.string(),
		});
		ASSERT_EQ(rc, 0);

		EXPECT_TRUE(fs::exists(out_site / "index.html"));
		EXPECT_TRUE(fs::exists(out_site / "reference/scalar.html"));
		EXPECT_TRUE(fs::exists(out_site / "assets/rhenium-docs.css"));
		EXPECT_TRUE(fs::exists(out_site / "assets/katex/fonts/KaTeX_Main-Regular.woff2"));
		EXPECT_TRUE(fs::exists(out_agent / "index.md"));
		EXPECT_TRUE(fs::exists(out_agent / "llms.txt"));
		EXPECT_TRUE(fs::exists(out_agent / "llms-full.txt"));

		const std::string sep_llms      = ReadFile(out_site / "llms.txt");
		const std::string sep_llms_full = ReadFile(out_site / "llms-full.txt");
		EXPECT_FALSE(sep_llms.empty());
		EXPECT_FALSE(sep_llms_full.empty());
		EXPECT_EQ(ReadFile(out_agent / "llms.txt"), sep_llms);
		EXPECT_EQ(ReadFile(out_agent / "llms-full.txt"), sep_llms_full);
		EXPECT_EQ(ReadFile(out_agent / "index.md"), ReadFile(out_site / "index.md"));

		const std::string index_html = ReadFile(out_site / "index.html");
		EXPECT_NE(index_html.find("katex.min.js"), std::string::npos);
		EXPECT_NE(index_html.find("Built by <code>rhenium-doc</code> (verified Rhenium)."), std::string::npos);

		// Parse searchindex.json and doctests.jsonl to verify valid JSON output!
		const json search = json::Parse(ReadFile(out_site / "searchindex.json"));
		EXPECT_EQ(search["version"], 1);
		EXPECT_GE(search["entries"].Size(), 2u);

		std::istringstream dt_stream(ReadFile(out_dt));
		std::string        dt_line;
		size_t             dt_count = 0;
		while (std::getline(dt_stream, dt_line))
		{
			if (dt_line.empty())
				continue;
			const json entry = json::Parse(dt_line);
			EXPECT_TRUE(entry.Contains("code"));
			++dt_count;
		}
		EXPECT_GE(dt_count, 1u);

		// Regression test: shared --out-site == --out-agent must preserve non-empty llms.txt & llms-full.txt!
		const fs::path shared_dir = tmp.path / "shared_out";
		const fs::path shared_dt  = tmp.path / "shared_dt.jsonl";
		ASSERT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				shared_dir.string(),
				"--out-agent",
				shared_dir.string(),
				"--out-doctests",
				shared_dt.string(),
			}),
			0
		);
		EXPECT_EQ(ReadFile(shared_dir / "llms.txt"), sep_llms);
		EXPECT_EQ(ReadFile(shared_dir / "llms-full.txt"), sep_llms_full);

		// Regression test: empty builtins filter selects all non-reserved builtins!
		WriteFile(
			docs_dir / "site.manifest",
			"Builtins Reference\treference/all\tAll Builtins\t\tbuiltins\tAll builtins.\n"
		);
		const fs::path all_site = tmp.path / "all_site";
		ASSERT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				all_site.string(),
				"--out-agent",
				all_site.string(),
				"--out-doctests",
				shared_dt.string(),
			}),
			0
		);
		EXPECT_FALSE(ReadFile(all_site / "reference/all.html").empty());

		// Regression test: quote-heavy 48-page manifest streams sidebar without overflowing 64 KiB shell buffer!
		{
			std::ostringstream big_man;
			std::string        quote_title(200, '"');
			for (int i = 0; i < 48; ++i)
			{
				big_man << "Get Started\tpage_" << i << "\t" << quote_title << "\tindex.md\tmd\tEx.\n";
			}
			WriteFile(docs_dir / "site.manifest", big_man.str());
			const fs::path big_site = tmp.path / "big_site";
			ASSERT_EQ(
				RunProcess({
					bin.string(),
					"--build-site",
					"--docs-dir",
					docs_dir.string(),
					"--builtins",
					def.string(),
					"--theme",
					theme_dir.string(),
					"--out-site",
					big_site.string(),
					"--out-agent",
					big_site.string(),
					"--out-doctests",
					shared_dt.string(),
				}),
				0
			);
			EXPECT_FALSE(ReadFile(big_site / "page_0.html").empty());
		}

		// Negative tests: missing args, missing --build-site, empty value -> exit 2.
		EXPECT_EQ(RunProcess({bin.string()}), 2);
		EXPECT_EQ(RunProcess({bin.string(), "--unknown-flag"}), 2);
		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			2
		);

		// Negative test: --out-doctests colliding with an input file (including lexical alias
		// with `./` and `..`) and --out-site overlapping --docs-dir must fail WITHOUT erasing input!
		WriteFile(
			docs_dir / "site.manifest",
			"Get Started\tindex\tHome\tindex.md\tmd\tHome.\n"
		);
		const std::string orig_index = ReadFile(docs_dir / "index.md");
		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				(docs_dir / "./index.md").string(),
			}),
			1
		);
		EXPECT_EQ(ReadFile(docs_dir / "index.md"), orig_index);

		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				(docs_dir / "nested_out").string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			1
		);
		EXPECT_EQ(ReadFile(docs_dir / "index.md"), orig_index);

		// Negative test: path traversal `..` in manifest input_spec must fail even when target file exists.
		WriteFile(tmp.path / "secret.md", "# secret\n");
		WriteFile(
			docs_dir / "site.manifest",
			"Get Started\tindex\tHome\t../secret.md\tmd\tBad path.\n"
		);
		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			1
		);

		// Negative test: invalid UTF-8 in manifest must fail.
		WriteFile(
			docs_dir / "site.manifest",
			std::string("Get Started\tindex\tBad\xFFTitle\tindex.md\tmd\tBad.\n")
		);
		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			1
		);

		// Negative test: Windows reserved device name slug (`CON`) must fail.
		WriteFile(
			docs_dir / "site.manifest",
			"Get Started\tCON\tBad\tindex.md\tmd\tBad.\n"
		);
		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			1
		);

		// Negative test: case-insensitive duplicate slug must fail.
		WriteFile(
			docs_dir / "site.manifest",
			"Get Started\tPageA\tOne\tindex.md\tmd\tOne.\n"
			"Get Started\tpagea\tTwo\tindex.md\tmd\tTwo.\n"
		);
		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			1
		);
	}

	TEST(RheniumDocPureRhenium, BoldLinksHrefAllowlistAndStaticLspHoverAnnotations)
	{
		const fs::path bin     = FindResource("rhenium-doc");
		const fs::path def     = FindResource("spec/builtins.def");
		const fs::path lsp_bin = FindResource("rhenium-lsp");
		const fs::path ann_bin = FindResource("rhenium-lsp-annotate");
		ASSERT_FALSE(bin.empty());
		ASSERT_FALSE(def.empty());
		ASSERT_FALSE(lsp_bin.empty());
		ASSERT_FALSE(ann_bin.empty());

		ScopedTempDir  tmp;
		const fs::path docs_dir  = tmp.path / "docs";
		const fs::path theme_dir = tmp.path / "theme";
		const fs::path out_site  = tmp.path / "out_site";
		const fs::path out_agent = tmp.path / "out_agent";
		const fs::path out_dt    = tmp.path / "doctests.jsonl";
		const fs::path out_ann   = tmp.path / "annotations.jsonl";

		WriteFile(theme_dir / "rhenium-docs.css", "body{}\n");
		WriteFile(theme_dir / "rhenium-docs.js", "// js\n");
		WriteFile(theme_dir / "katex/katex.min.css", ".katex{}\n");
		WriteFile(theme_dir / "katex/katex.min.js", "// katex\n");
		static const char* kFonts[] = {
			"KaTeX_AMS-Regular.woff2",         "KaTeX_Caligraphic-Bold.woff2",
			"KaTeX_Caligraphic-Regular.woff2", "KaTeX_Fraktur-Bold.woff2",
			"KaTeX_Fraktur-Regular.woff2",     "KaTeX_Main-Bold.woff2",
			"KaTeX_Main-BoldItalic.woff2",     "KaTeX_Main-Italic.woff2",
			"KaTeX_Main-Regular.woff2",        "KaTeX_Math-BoldItalic.woff2",
			"KaTeX_Math-Italic.woff2",         "KaTeX_SansSerif-Bold.woff2",
			"KaTeX_SansSerif-Italic.woff2",    "KaTeX_SansSerif-Regular.woff2",
			"KaTeX_Script-Regular.woff2",      "KaTeX_Size1-Regular.woff2",
			"KaTeX_Size2-Regular.woff2",       "KaTeX_Size3-Regular.woff2",
			"KaTeX_Size4-Regular.woff2",       "KaTeX_Typewriter-Regular.woff2",
		};
		for (const char* font : kFonts)
			WriteFile(theme_dir / "katex/fonts" / font, "WOFF2");

		WriteFile(
			docs_dir / "index.md",
			"# Home\n\n"
			"- **[Guide](guide.html)** and *[Ref](https://rhenium-lang.org/)*\n"
			"- [bad1](JavaScript:alert(1)) [bad2](  vbscript:x) [bad3](//evil.test/x)\n\n"
			"```rhenium check\n"
			"module demo.hover;\n\n"
			"/// Add two bounded values.\n"
			"pub u32 add_safe(u32 a, u32 b)\n"
			"requires a <= 100\n"
			"requires b <= 100\n"
			"{\n"
			"    return a + b;\n"
			"}\n"
			"```\n"
		);
		WriteFile(docs_dir / "guide.md", "# Guide\n\nHello.\n");
		WriteFile(
			docs_dir / "site.manifest",
			"Get Started\tindex\tHome\tindex.md\tmd\tHome excerpt.\n"
			"Tutorials\tguide\tGuide\tguide.md\tmd\tGuide excerpt.\n"
		);

		// Pass 1: generate doctests.jsonl
		ASSERT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			0
		);

		// Annotate with live `rhenium-lsp-annotate`
		ASSERT_EQ(
			RunProcess({
				ann_bin.string(),
				"--lsp",
				lsp_bin.string(),
				"--doctests",
				out_dt.string(),
				"--docs-dir",
				docs_dir.string(),
				"--out",
				out_ann.string(),
			}),
			0
		);
		EXPECT_FALSE(ReadFile(out_ann).empty());

		// Pass 2: render with precomputed hover cards
		ASSERT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--annotations",
				out_ann.string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			0
		);

		const std::string html = ReadFile(out_site / "index.html");
		EXPECT_NE(html.find("<strong><a href=\"guide.html\">Guide</a></strong>"), std::string::npos);
		EXPECT_NE(html.find("<em><a href=\"https://rhenium-lang.org/\">Ref</a></em>"), std::string::npos);
		EXPECT_EQ(html.find("<strong>["), std::string::npos);
		EXPECT_EQ(html.find("href=\"JavaScript:"), std::string::npos);
		EXPECT_EQ(html.find("href=\"  vbscript:"), std::string::npos);
		EXPECT_EQ(html.find("href=\"vbscript:"), std::string::npos);
		EXPECT_EQ(html.find("href=\"//evil.test"), std::string::npos);
		EXPECT_NE(html.find("rel=\"canonical\" href=\"https://rhenium-lang.org/\""), std::string::npos);
		EXPECT_NE(html.find("property=\"og:url\" content=\"https://rhenium-lang.org/\""), std::string::npos);
		EXPECT_NE(html.find("class=\"rhn-symbols\""), std::string::npos);
		EXPECT_NE(html.find("rhn-sym\" data-sym=\"s0\""), std::string::npos);
		EXPECT_EQ(html.find("rhn-sym\" data-sym=\"s0\" tabindex=\"0\""), std::string::npos);

		// Verify blank line separates sections in llms.txt
		const std::string llms = ReadFile(out_site / "llms.txt");
		EXPECT_NE(llms.find("\n\n## Tutorials\n\n"), std::string::npos);

		// Negative tests: malformed annotations.jsonl lines MUST be rejected with exit 1
		const std::vector<std::string> bad_payloads = {
			"{\"kind\":\"card\",\"id\":0,\"sig\":\"u32\",\"doc\":\"x\",}\n",
			"{\"kind\":\"card\",\"id\":0,\"sig\":\"u32\",\"doc\":\"x\"} trailing\n",
			"{\"kind\":\"unknown\",\"id\":0}\n",
			"{\"kind\":\"card\",\"id\":0,\"sig\":\"u32\"}\n",
			"{\"kind\":\"card\",\"id\":0,\"sig\":\"u32\",\"doc\":\"\"}\n"
			"{\"kind\":\"snippet\",\"source\":\"index\",\"code\":\"ab\",\"spans\":[[0,5,0]]}\n",
			"{\"kind\":\"card\",\"id\":0,\"sig\":\"u32\",\"doc\":\"\"}\n"
			"{\"kind\":\"snippet\",\"source\":\"index\",\"code\":\"abcd\",\"spans\":[[0,2,99]]}\n",
			"{\"kind\":\"card\",\"id\":0,\"sig\":\"u32\",\"doc\":\"\"}\n"
			"{\"kind\":\"snippet\",\"source\":\"index\",\"code\":\"abcd\",\"spans\":[[0,3,0],[2,4,0]]}\n",
		};
		for (size_t bi = 0; bi < bad_payloads.size(); ++bi)
		{
			const fs::path bad_ann = tmp.path / ("bad_ann_" + std::to_string(bi) + ".jsonl");
			WriteFile(bad_ann, bad_payloads[bi]);
			EXPECT_EQ(
				RunProcess({
					bin.string(),
					"--build-site",
					"--docs-dir",
					docs_dir.string(),
					"--builtins",
					def.string(),
					"--theme",
					theme_dir.string(),
					"--annotations",
					bad_ann.string(),
					"--out-site",
					out_site.string(),
					"--out-agent",
					out_agent.string(),
					"--out-doctests",
					out_dt.string(),
				}),
				1
			) << "failed to reject bad_payloads[" << bi << "]";
		}

		// Negative test: --annotations colliding with --out-site MUST fail cleanly
		EXPECT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--annotations",
				(out_site / "index.html").string(),
				"--out-site",
				out_site.string(),
				"--out-agent",
				out_agent.string(),
				"--out-doctests",
				out_dt.string(),
			}),
			1
		);

		// Subdirectory mount test: --site-base docs/ updates canonical/og:url,
		// brand link (back to landing root), and breadcrumb root label.
		const fs::path out_sub_site  = tmp.path / "out_sub_site";
		const fs::path out_sub_agent = tmp.path / "out_sub_agent";
		const fs::path out_sub_dt    = tmp.path / "sub_doctests.jsonl";
		ASSERT_EQ(
			RunProcess({
				bin.string(),
				"--build-site",
				"--docs-dir",
				docs_dir.string(),
				"--builtins",
				def.string(),
				"--theme",
				theme_dir.string(),
				"--site-base",
				"docs/",
				"--out-site",
				out_sub_site.string(),
				"--out-agent",
				out_sub_agent.string(),
				"--out-doctests",
				out_sub_dt.string(),
			}),
			0
		);
		const std::string sub_index = ReadFile(out_sub_site / "index.html");
		const std::string sub_guide = ReadFile(out_sub_site / "guide.html");
		EXPECT_NE(
			sub_index.find("rel=\"canonical\" href=\"https://rhenium-lang.org/docs/\""),
			std::string::npos
		);
		EXPECT_NE(
			sub_index.find("property=\"og:url\" content=\"https://rhenium-lang.org/docs/\""),
			std::string::npos
		);
		EXPECT_NE(sub_index.find("class=\"rhn-brand\" href=\"../\""), std::string::npos);
		EXPECT_NE(
			sub_guide.find("rel=\"canonical\" href=\"https://rhenium-lang.org/docs/guide.html\""),
			std::string::npos
		);
		EXPECT_NE(sub_guide.find("<a href=\"./index.html\">Docs</a>"), std::string::npos);
		EXPECT_NE(sub_guide.find("class=\"rhn-brand\" href=\"../\""), std::string::npos);
	}
}  // namespace
