#include "LSP.h"

#ifdef RHENIUM_ENABLE_BACKWARD
	#include <backward.hpp>
#endif

#include <cstdlib>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <cstdio>
#include <fcntl.h>
#include <io.h>
#include <windows.h>
#endif
#include <iostream>
#include <string>
#include <string_view>

namespace
{
	void ParseCfgEntry(std::string_view spec, Rhenium::LspOptions& options)
	{
		const std::size_t eq = spec.find('=');
		if (eq == std::string_view::npos)
		{
			if (!spec.empty())
				options.cfg_flags[std::string(spec)] = true;
			return;
		}
		const std::string_view key = spec.substr(0, eq);
		const std::string_view val = spec.substr(eq + 1);
		if (!key.empty())
			options.cfg_flags[std::string(key)] = (val != "false" && val != "0");
	}
}  // namespace

int main(int argc, char** argv)
{
#ifdef _WIN32
	(void)SetDllDirectoryA("");
#endif
#ifdef RHENIUM_ENABLE_BACKWARD
	[[maybe_unused]] backward::SignalHandling signal_handler;
#endif
	Rhenium::LspOptions options;
	for (int i = 1; i < argc; ++i)
	{
		const std::string_view arg(argv[i]);
		if (arg == "-I" && i + 1 < argc)
			options.module_paths.emplace_back(argv[++i]);
		else if (arg.size() > 2 && arg.substr(0, 2) == "-I")
			options.module_paths.emplace_back(arg.substr(2));
		else if (arg == "--module-path" && i + 1 < argc)
			options.module_paths.emplace_back(argv[++i]);
		else if (arg.rfind("--module-path=", 0) == 0)
			options.module_paths.emplace_back(arg.substr(14));
		else if ((arg == "--cfg" || arg == "-D") && i + 1 < argc)
			ParseCfgEntry(argv[++i], options);
		else if (arg.rfind("--cfg=", 0) == 0)
			ParseCfgEntry(arg.substr(6), options);
		else if (arg.size() > 2 && arg.substr(0, 2) == "-D")
			ParseCfgEntry(arg.substr(2), options);
		else if (arg.rfind("--threads=", 0) == 0)
			options.max_threads = static_cast<std::size_t>(std::strtoull(
				std::string(arg.substr(10)).c_str(),
				nullptr,
				10
			));
	}
#ifdef _WIN32
	(void)_setmode(_fileno(stdin), _O_BINARY);
	(void)_setmode(_fileno(stdout), _O_BINARY);
#endif
	std::ios::sync_with_stdio(false);
	std::cin.tie(nullptr);
	return Rhenium::RunLspServer(std::move(options));
}
