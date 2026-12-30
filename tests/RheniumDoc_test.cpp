#include "Json.h"

#include <gtest/gtest.h>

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
		for (const fs::path& cand : {fs::path(rel), fs::path("projects/rhenium") / rel})
		{
			if (fs::exists(cand))
				return cand;
		}
		std::error_code ec;
		const std::string fname = fs::path(rel).filename().string();
		for (const auto& entry : fs::recursive_directory_iterator(fs::current_path(), ec))
		{
			if (entry.is_regular_file(ec) && entry.path().filename() == fname)
				return entry.path();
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

	TEST(RheniumDocPureRhenium, EmitBuiltinsIncByteIdentical)
	{
		const fs::path bin = FindResource("rhenium-doc");
		const fs::path def = FindResource("spec/builtins.def");
		const fs::path inc = FindResource("include/generated/BuiltinsCatalog.inc");
		ASSERT_FALSE(bin.empty());
		ASSERT_FALSE(def.empty());
		ASSERT_FALSE(inc.empty());

		ScopedTempDir tmp;
		const fs::path out_inc = tmp.path / "nested/dir/BuiltinsCatalog.inc";
		const int      rc      = RunProcess(
            {bin.string(), "--emit-builtins-inc", def.string(), out_inc.string()}
        );
		ASSERT_EQ(rc, 0);
		EXPECT_EQ(ReadFile(out_inc), ReadFile(inc));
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

		// Negative test: --out-doctests colliding with an input file must fail WITHOUT erasing input!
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
				(docs_dir / "index.md").string(),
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
}  // namespace
