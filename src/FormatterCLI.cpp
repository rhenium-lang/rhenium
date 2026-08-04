#include "FormatterCLI.h"

#include "Formatter.h"
#include "Lexer.h"
#include "Parser.h"
#include "Source.h"

#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <cerrno>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace fs = std::filesystem;

namespace Rhenium::Native
{
	namespace
	{
		constexpr int kDefaultLineLength = 120;

		void PrintUsage(std::ostream& output)
		{
			output
				<< "Usage: rhenium-fmt [OPTIONS] FILE\n\n"
				<< "Format Rhenium source from FILE, or from standard input when FILE is `-`.\n\n"
				<< "Options:\n"
				<< "  -h, --help              Show this help\n"
				<< "  -i, --in-place          Replace each input file atomically\n"
				<< "  -n, --check             Report files that are not formatted\n"
				<< "      --dry-run           Alias for --check\n"
				<< "      --files FILE        Read additional paths, one per line\n"
				<< "      --line-length N      Set the preferred line length (default: 120)\n";
		}

		bool ParsePositiveInteger(std::string_view text, int& value)
		{
			if (text.empty())
				return false;
			int parsed = 0;
			const auto [end, error] =
				std::from_chars(text.data(), text.data() + text.size(), parsed);
			if (error != std::errc() || end != text.data() + text.size() || parsed <= 0)
				return false;
			value = parsed;
			return true;
		}

		bool ReadFile(const std::string& path, std::string& result, std::ostream& error)
		{
			std::optional<std::string> source = ReadSourceFile(path);
			if (!source)
			{
				error << "rhenium-fmt: cannot open `" << path << "`: " << std::strerror(errno)
					  << '\n';
				return false;
			}
			result = std::move(*source);
			return true;
		}

		bool ReadFileList(
			const std::string&        path,
			std::vector<std::string>& files,
			std::ostream&             error
		)
		{
			std::ifstream input(path);
			if (!input)
			{
				error << "rhenium-fmt: cannot open file list `" << path
					  << "`: " << std::strerror(errno) << '\n';
				return false;
			}
			std::string line;
			while (std::getline(input, line))
			{
				if (!line.empty() && line.back() == '\r')
					line.pop_back();
				if (!line.empty())
					files.push_back(std::move(line));
			}
			if (!input.eof())
			{
				error << "rhenium-fmt: failed to read file list `" << path << "`\n";
				return false;
			}
			return true;
		}

		std::optional<std::string> FormatSource(
			const std::string& source,
			const std::string& name,
			int                line_length,
			std::ostream&      error
		)
		{
			TokenBuffer tokens = Lexer(source).Lex();
			ParseResult parsed = Parser(tokens).ParseModule();
			if (HasErrors(tokens.diagnostics) || HasErrors(parsed.diagnostics) || !parsed.module)
			{
				for (const Diagnostic& diagnostic: tokens.diagnostics)
					error << FormatDiagnostic(diagnostic, name, source) << '\n';
				for (const Diagnostic& diagnostic: parsed.diagnostics)
					error << FormatDiagnostic(diagnostic, name, source) << '\n';
				return std::nullopt;
			}
			return Formatter().Format(tokens, *parsed.module, line_length);
		}

		bool WriteAll(int descriptor, std::string_view contents)
		{
			std::size_t written = 0;
			while (written < contents.size())
			{
				const ssize_t count =
					write(descriptor, contents.data() + written, contents.size() - written);
				if (count < 0 && errno == EINTR)
					continue;
				if (count <= 0)
					return false;
				written += static_cast<std::size_t>(count);
			}
			return true;
		}

		bool WriteAtomically(
			const std::string& path,
			std::string_view   contents,
			std::ostream&      error
		)
		{
			const fs::path destination(path);
			const fs::path directory =
				destination.has_parent_path() ? destination.parent_path() : fs::path(".");
			std::string pattern =
				(directory / (destination.filename().string() + ".rhenium-fmt.XXXXXX"))
					.string();
			std::vector<char> writable_pattern(pattern.begin(), pattern.end());
			writable_pattern.push_back('\0');
			const int descriptor = mkstemp(writable_pattern.data());
			if (descriptor < 0)
			{
				error << "rhenium-fmt: cannot create a temporary file for `" << path
					  << "`: " << std::strerror(errno) << '\n';
				return false;
			}
			const std::string temporary(writable_pattern.data());
			bool              success = true;
			struct stat       metadata{};
			if (stat(path.c_str(), &metadata) != 0
			    || fchmod(descriptor, metadata.st_mode & 07777) != 0
			    || !WriteAll(descriptor, contents))
			{
				success = false;
				error << "rhenium-fmt: failed to write `" << path
					  << "`: " << std::strerror(errno) << '\n';
			}
			if (close(descriptor) != 0 && success)
			{
				success = false;
				error << "rhenium-fmt: failed to close `" << path
					  << "`: " << std::strerror(errno) << '\n';
			}
			if (success && rename(temporary.c_str(), path.c_str()) != 0)
			{
				success = false;
				error << "rhenium-fmt: cannot replace `" << path
					  << "`: " << std::strerror(errno) << '\n';
			}
			if (!success)
				unlink(temporary.c_str());
			return success;
		}
	}  // namespace

	int RunFormatterCLI(
		const std::vector<std::string>& arguments,
		std::istream&                   standard_input,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error
	)
	{
		bool                     in_place    = false;
		bool                     check_only  = false;
		bool                     options     = true;
		int                      line_length = kDefaultLineLength;
		std::vector<std::string> files;

		for (std::size_t index = 0; index < arguments.size(); ++index)
		{
			const std::string& argument = arguments[index];
			if (options && argument == "--")
			{
				options = false;
				continue;
			}
			if (options && (argument == "--help" || argument == "-h"))
			{
				PrintUsage(standard_output);
				return 0;
			}
			if (options
			    && (argument == "--in-place" || argument == "--inplace" || argument == "-i"))
			{
				in_place = true;
				continue;
			}
			if (options && (argument == "--check" || argument == "--dry-run" || argument == "-n"))
			{
				check_only = true;
				continue;
			}
			if (options && (argument == "--files" || argument.compare(0, 8, "--files=") == 0))
			{
				std::string path;
				if (argument == "--files")
				{
					if (++index == arguments.size())
					{
						standard_error << "rhenium-fmt: --files requires a path\n";
						return 2;
					}
					path = arguments[index];
				}
				else
					path = argument.substr(8);
				if (path.empty())
				{
					standard_error << "rhenium-fmt: --files requires a non-empty path\n";
					return 2;
				}
				if (!ReadFileList(path, files, standard_error))
					return 1;
				continue;
			}
			if (options
			    && (argument == "--line-length" || argument.compare(0, 14, "--line-length=") == 0))
			{
				std::string value;
				if (argument == "--line-length")
				{
					if (++index == arguments.size())
					{
						standard_error << "rhenium-fmt: --line-length requires a value\n";
						return 2;
					}
					value = arguments[index];
				}
				else
					value = argument.substr(14);
				if (!ParsePositiveInteger(value, line_length))
				{
					standard_error << "rhenium-fmt: line length must be a positive integer\n";
					return 2;
				}
				continue;
			}
			if (options && argument.size() > 1 && argument.front() == '-')
			{
				standard_error << "rhenium-fmt: unknown option `" << argument << "`\n";
				return 2;
			}
			files.push_back(argument);
		}

		if (in_place && check_only)
		{
			standard_error << "rhenium-fmt: --in-place and --check are mutually exclusive\n";
			return 2;
		}
		if (files.empty())
		{
			standard_error << "rhenium-fmt: no input files\n";
			return 2;
		}
		if (!in_place && !check_only && files.size() != 1)
		{
			standard_error << "rhenium-fmt: multiple inputs require --in-place or --check\n";
			return 2;
		}
		if (in_place && std::find(files.begin(), files.end(), "-") != files.end())
		{
			standard_error << "rhenium-fmt: standard input cannot be formatted in place\n";
			return 2;
		}

		bool needs_formatting = false;
		bool used_stdin       = false;
		for (const std::string& file: files)
		{
			std::string source;
			if (file == "-")
			{
				if (used_stdin)
				{
					standard_error << "rhenium-fmt: standard input may be used only once\n";
					return 2;
				}
				used_stdin                       = true;
				std::optional<std::string> input = ReadSource(standard_input);
				if (!input)
				{
					standard_error << "rhenium-fmt: failed to read standard input\n";
					return 1;
				}
				source = std::move(*input);
			}
			else if (!ReadFile(file, source, standard_error))
				return 1;

			const std::string display_name = file == "-" ? "<stdin>" : file;
			const auto formatted = FormatSource(source, display_name, line_length, standard_error);
			if (!formatted)
				return 1;
			if (*formatted == source)
			{
				if (!in_place && !check_only)
					standard_output << *formatted;
				continue;
			}
			needs_formatting = true;
			if (in_place)
			{
				if (!WriteAtomically(file, *formatted, standard_error))
					return 1;
			}
			else if (check_only)
				standard_error << display_name << ": needs formatting\n";
			else
				standard_output << *formatted;
		}
		return check_only && needs_formatting ? 1 : 0;
	}
}  // namespace Rhenium::Native
