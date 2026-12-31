// Host build-time generator for BuiltinsCatalog.inc from spec/builtins.def.
// Zero external dependencies (pure C++17 standard library) so it builds cleanly
// for the host platform even during cross-compilation.

#include <cctype>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace
{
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

	bool IsValidIdentifier(std::string_view s)
	{
		if (s.empty())
			return false;
		const unsigned char first = static_cast<unsigned char>(s[0]);
		if (!(std::isalpha(first) || first == '_'))
			return false;
		for (std::size_t i = 1; i < s.size(); ++i)
		{
			const unsigned char c = static_cast<unsigned char>(s[i]);
			if (!(std::isalnum(c) || c == '_'))
				return false;
		}
		return true;
	}

	bool IsCppKeyword(std::string_view s)
	{
		static const std::unordered_set<std::string_view> kKeywords = {
			"alignas",  "alignof",   "and",       "and_eq",   "asm",          "auto",
			"bitand",   "bitor",     "bool",      "break",    "case",         "catch",
			"char",     "char16_t",  "char32_t",  "class",    "compl",        "const",
			"constexpr","const_cast","continue",  "decltype", "default",      "delete",
			"do",       "double",    "dynamic_cast","else",   "enum",         "explicit",
			"export",   "extern",    "false",     "float",    "for",          "friend",
			"goto",     "if",        "inline",    "int",      "long",         "mutable",
			"namespace","new",       "noexcept",  "not",      "not_eq",       "nullptr",
			"operator", "or",        "or_eq",     "private",  "protected",    "public",
			"register", "reinterpret_cast","return","short",  "signed",       "sizeof",
			"static",   "static_assert","static_cast","struct","switch",      "template",
			"this",     "thread_local","throw",   "true",     "try",          "typedef",
			"typeid",   "typename",  "union",     "unsigned", "using",        "virtual",
			"void",     "volatile",  "wchar_t",   "while",    "xor",          "xor_eq",
		};
		return kKeywords.count(s) != 0;
	}

	bool IsValidBoolLiteral(std::string_view s)
	{
		return s == "true" || s == "false";
	}

	std::string EscapeCString(std::string_view s)
	{
		std::string out;
		out.reserve(s.size() + 2);
		out.push_back('"');
		for (char c: s)
		{
			switch (c)
			{
				case '\\':
					out += "\\\\";
					break;
				case '"':
					out += "\\\"";
					break;
				case '\n':
					out += "\\n";
					break;
				case '\r':
					out += "\\r";
					break;
				case '\t':
					out += "\\t";
					break;
				default:
					out.push_back(c);
					break;
			}
		}
		out.push_back('"');
		return out;
	}

	struct FieldValue
	{
		std::string value;
		std::size_t line = 0;
	};

	struct BuiltinRecord
	{
		std::size_t                                 start_line    = 0;
		bool                                        has_example   = false;
		std::size_t                                 example_line  = 0;
		std::unordered_map<std::string, FieldValue> fields;
	};

	bool IsKnownField(std::string_view key)
	{
		static const std::unordered_set<std::string_view> kKnownFields = {
			"id",
			"name",
			"kind",
			"category",
			"signature",
			"pure",
			"unsafe",
			"stderr",
			"newline",
			"obligations",
			"secret",
			"x86_64",
			"aarch64",
			"summary",
		};
		return kKnownFields.count(key) != 0;
	}

	bool IsAllowedExampleMode(std::string_view mode)
	{
		return mode.empty() || mode == "check" || mode == "compile_fail";
	}

	bool ValidateRecord(
		const std::string&                            def_path,
		const BuiltinRecord&                          rec,
		std::unordered_map<std::string, std::size_t>& seen_ids,
		std::unordered_map<std::string, std::size_t>& seen_names
	)
	{
		auto diag = [&](std::size_t line, const std::string& msg) -> bool
		{
			std::cerr << def_path << ":" << line << ": error: " << msg << "\n";
			return false;
		};

		auto require_field = [&](const char* key) -> bool
		{
			if (rec.fields.count(key) == 0)
				return diag(
					rec.start_line,
					std::string("missing required field `") + key + "` in [[builtin]] record"
				);
			return true;
		};

		auto forbid_field = [&](const char* key, const std::string& kind) -> bool
		{
			const auto it = rec.fields.find(key);
			if (it != rec.fields.end())
				return diag(
					it->second.line,
					std::string("field `") + key + "` is not allowed for builtin kind `" + kind
						+ "`"
				);
			return true;
		};

		auto require_bool = [&](const char* key) -> bool
		{
			if (!require_field(key))
				return false;
			const FieldValue& fv = rec.fields.at(key);
			if (!IsValidBoolLiteral(fv.value))
				return diag(
					fv.line,
					std::string("field `") + key + "` must be `true` or `false` (got `" + fv.value
						+ "`)"
				);
			return true;
		};

		if (!require_field("id") || !require_field("name") || !require_field("kind")
		    || !require_field("category") || !require_field("signature")
		    || !require_field("summary"))
			return false;

		const FieldValue& id_f   = rec.fields.at("id");
		const FieldValue& name_f = rec.fields.at("name");
		const FieldValue& kind_f = rec.fields.at("kind");

		if (!IsValidIdentifier(id_f.value) || IsCppKeyword(id_f.value))
			return diag(id_f.line, "invalid builtin `id` C++ identifier `" + id_f.value + "`");

		if (!IsValidIdentifier(name_f.value))
			return diag(
				name_f.line,
				"invalid builtin `name` Rhenium identifier `" + name_f.value + "`"
			);

		if (const auto [it, inserted] = seen_ids.emplace(id_f.value, id_f.line); !inserted)
			return diag(
				id_f.line,
				"duplicate builtin id `" + id_f.value + "` (first defined at line "
					+ std::to_string(it->second) + ")"
			);

		if (const auto [it, inserted] = seen_names.emplace(name_f.value, name_f.line); !inserted)
			return diag(
				name_f.line,
				"duplicate builtin name `" + name_f.value + "` (first defined at line "
					+ std::to_string(it->second) + ")"
			);

		const std::string& kind = kind_f.value;
		if (kind == "intrinsic")
		{
			if (!require_bool("pure") || !require_bool("unsafe") || !require_field("obligations")
			    || !require_field("secret") || !require_field("x86_64")
			    || !require_field("aarch64"))
				return false;
			if (!forbid_field("stderr", kind) || !forbid_field("newline", kind))
				return false;
		}
		else if (kind == "hosted_io")
		{
			if (id_f.value == "None")
				return diag(
					id_f.line,
					"hosted_io builtin `id` must not be `None` (reserved sentinel)"
				);
			if (!require_bool("pure") || !require_bool("unsafe") || !require_bool("stderr")
			    || !require_bool("newline") || !require_field("obligations")
			    || !require_field("secret") || !require_field("x86_64")
			    || !require_field("aarch64"))
				return false;
			if (rec.fields.at("pure").value != "false")
				return diag(
					rec.fields.at("pure").line,
					"hosted_io builtin must declare `pure = false`"
				);
			if (rec.fields.at("unsafe").value != "false")
				return diag(
					rec.fields.at("unsafe").line,
					"hosted_io builtin must declare `unsafe = false`"
				);
		}
		else if (kind == "type" || kind == "reserved")
		{
			if (!forbid_field("pure", kind) || !forbid_field("unsafe", kind)
			    || !forbid_field("stderr", kind) || !forbid_field("newline", kind)
			    || !forbid_field("obligations", kind) || !forbid_field("secret", kind)
			    || !forbid_field("x86_64", kind) || !forbid_field("aarch64", kind))
				return false;
		}
		else
		{
			return diag(
				kind_f.line,
				"unknown builtin kind `" + kind
					+ "` (expected `intrinsic`, `hosted_io`, `type`, or `reserved`)"
			);
		}

		return true;
	}
}  // namespace

int main(int argc, char** argv)
{
	if (argc != 3)
	{
		std::cerr << "Usage: gen_builtins <builtins.def> <out.inc>\n";
		return 2;
	}

	const std::string def_path = argv[1];
	const std::string out_path = argv[2];

	std::ifstream in(def_path, std::ios::binary);
	if (!in)
	{
		std::cerr << "gen_builtins: cannot open input file `" << def_path << "`\n";
		return 1;
	}

	std::vector<BuiltinRecord>                   records;
	std::unordered_map<std::string, std::size_t> seen_ids;
	std::unordered_map<std::string, std::size_t> seen_names;

	BuiltinRecord cur;
	bool          have_cur           = false;
	bool          in_example         = false;
	bool          example_has_text   = false;
	std::size_t   example_start_line = 0;

	std::string raw;
	std::size_t lineno = 0;
	while (std::getline(in, raw))
	{
		++lineno;
		if (raw.find('\0') != std::string::npos)
		{
			std::cerr << def_path << ":" << lineno << ": error: embedded NUL byte is not allowed\n";
			return 1;
		}
		if (!raw.empty() && raw.back() == '\r')
			raw.pop_back();
		const std::string t = Trim(raw);

		if (in_example)
		{
			if (t == "example_end")
			{
				if (!example_has_text)
				{
					std::cerr << def_path << ":" << example_start_line
					          << ": error: empty `example_begin` block\n";
					return 1;
				}
				in_example = false;
			}
			else if (!t.empty())
			{
				example_has_text = true;
			}
			continue;
		}

		if (t.empty() || t[0] == '#')
			continue;

		if (t == "[[builtin]]")
		{
			if (have_cur)
			{
				if (!ValidateRecord(def_path, cur, seen_ids, seen_names))
					return 1;
				records.push_back(std::move(cur));
			}
			cur            = BuiltinRecord{};
			cur.start_line = lineno;
			have_cur       = true;
			continue;
		}

		if (!have_cur)
		{
			std::cerr << def_path << ":" << lineno
			          << ": error: unexpected content before first [[builtin]] record\n";
			return 1;
		}

		if (t == "example_end")
		{
			std::cerr << def_path << ":" << lineno
			          << ": error: unexpected `example_end` without matching `example_begin`\n";
			return 1;
		}

		if (t.rfind("example_begin", 0) == 0
		    && (t.size() == 13 || t[13] == ' ' || t[13] == '\t'))
		{
			if (cur.has_example)
			{
				std::cerr << def_path << ":" << lineno
				          << ": error: duplicate `example_begin` block in [[builtin]] record "
				             "(first at line "
				          << cur.example_line << ")\n";
				return 1;
			}
			const std::string mode = Trim(std::string_view(t).substr(13));
			if (!IsAllowedExampleMode(mode))
			{
				std::cerr << def_path << ":" << lineno << ": error: unknown example mode `" << mode
				          << "` (allowed: check, compile_fail)\n";
				return 1;
			}
			cur.has_example    = true;
			cur.example_line   = lineno;
			in_example         = true;
			example_has_text   = false;
			example_start_line = lineno;
			continue;
		}

		const std::size_t eq = t.find('=');
		if (eq == std::string::npos)
		{
			std::cerr << def_path << ":" << lineno
			          << ": error: malformed line (expected `key = value`)\n";
			return 1;
		}

		const std::string key = Trim(std::string_view(t).substr(0, eq));
		const std::string val = Trim(std::string_view(t).substr(eq + 1));
		if (key.empty() || val.empty())
		{
			std::cerr << def_path << ":" << lineno
			          << ": error: malformed `key = value` line (empty key or value)\n";
			return 1;
		}

		if (!IsKnownField(key))
		{
			std::cerr << def_path << ":" << lineno << ": error: unknown field `" << key << "`\n";
			return 1;
		}

		if (const auto [it, inserted] = cur.fields.emplace(key, FieldValue{val, lineno}); !inserted)
		{
			std::cerr << def_path << ":" << lineno << ": error: duplicate field `" << key
			          << "` in [[builtin]] record (first set at line " << it->second.line << ")\n";
			return 1;
		}
	}

	if (in.bad())
	{
		std::cerr << "gen_builtins: I/O error reading `" << def_path << "`\n";
		return 1;
	}

	if (in_example)
	{
		std::cerr << def_path << ":" << example_start_line
		          << ": error: unterminated `example_begin` block (missing `example_end`)\n";
		return 1;
	}

	if (have_cur)
	{
		if (!ValidateRecord(def_path, cur, seen_ids, seen_names))
			return 1;
		records.push_back(std::move(cur));
	}

	if (records.empty())
	{
		std::cerr << def_path << ": error: catalog contains no [[builtin]] records\n";
		return 1;
	}

	std::ostringstream gen;
	gen << "// AUTO-GENERATED FROM spec/builtins.def by tools/gen_builtins.cpp \xe2\x80\x94 DO NOT EDIT BY HAND.\n\n"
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

	for (const BuiltinRecord& r: records)
	{
		const std::string& id   = r.fields.at("id").value;
		const std::string& name = r.fields.at("name").value;
		const std::string& kind = r.fields.at("kind").value;

		if (kind == "intrinsic")
		{
			gen << "RHN_INTRINSIC(" << id << ", " << EscapeCString(name) << ", "
			    << EscapeCString(r.fields.at("category").value) << ", "
			    << EscapeCString(r.fields.at("signature").value) << ", "
			    << r.fields.at("pure").value << ", " << r.fields.at("unsafe").value << ", "
			    << EscapeCString(r.fields.at("summary").value) << ")\n";
		}
		else if (kind == "hosted_io")
		{
			gen << "RHN_HOSTED_IO(" << id << ", " << EscapeCString(name) << ", "
			    << EscapeCString(r.fields.at("signature").value) << ", "
			    << EscapeCString(r.fields.at("summary").value) << ", "
			    << r.fields.at("stderr").value << ", " << r.fields.at("newline").value << ")\n";
		}
		else if (kind == "type")
		{
			gen << "RHN_TYPE(" << id << ", " << EscapeCString(name) << ", "
			    << EscapeCString(r.fields.at("signature").value) << ", "
			    << EscapeCString(r.fields.at("summary").value) << ")\n";
		}
		else if (kind == "reserved")
		{
			gen << "RHN_RESERVED(" << id << ", " << EscapeCString(name) << ")\n";
		}
	}

	gen << "\n#undef RHN_INTRINSIC\n#undef RHN_HOSTED_IO\n#undef RHN_TYPE\n#undef RHN_RESERVED\n";

	namespace fs = std::filesystem;
	std::error_code ec;
	const fs::path  out_fs(out_path);
	if (out_fs.has_parent_path())
	{
		fs::create_directories(out_fs.parent_path(), ec);
		if (ec)
		{
			std::cerr << "gen_builtins: cannot create parent directory for `" << out_path
			          << "`: " << ec.message() << "\n";
			return 1;
		}
	}

	// Unique sibling temp file so concurrent invocations targeting the same output never collide.
	const auto now_ns =
		std::chrono::steady_clock::now().time_since_epoch().count();
	std::random_device rd;
	const std::string  tmp_name =
		out_path + ".tmp." + std::to_string(now_ns) + "." + std::to_string(rd());
	const fs::path     tmp_fs(tmp_name);

	{
		std::ofstream out(tmp_fs, std::ios::binary | std::ios::trunc);
		if (!out)
		{
			std::cerr << "gen_builtins: cannot open temporary output file `" << tmp_name << "`\n";
			return 1;
		}
		const std::string content = gen.str();
		out.write(content.data(), static_cast<std::streamsize>(content.size()));
		out.flush();
		const bool write_ok = static_cast<bool>(out);
		out.close();
		if (!write_ok || !out)
		{
			std::error_code rm_ec;
			fs::remove(tmp_fs, rm_ec);
			std::cerr << "gen_builtins: failed writing `" << out_path << "`\n";
			return 1;
		}
	}

	fs::rename(tmp_fs, out_fs, ec);
	if (ec)
	{
		std::error_code rm_ec;
		fs::remove(tmp_fs, rm_ec);
		std::cerr << "gen_builtins: failed renaming temporary output to `" << out_path
		          << "`: " << ec.message() << "\n";
		return 1;
	}

	return 0;
}
