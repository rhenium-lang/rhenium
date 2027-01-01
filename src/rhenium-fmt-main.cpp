#include "FormatterCLI.h"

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
#include <vector>

int main(int argc, char* argv[])
{
#ifdef _WIN32
	(void)SetDllDirectoryA("");
	(void)_setmode(_fileno(stdin), _O_BINARY);
	(void)_setmode(_fileno(stdout), _O_BINARY);
#endif
	std::vector<std::string> arguments;
	arguments.reserve(argc > 1 ? static_cast<std::size_t>(argc - 1) : 0);
	for (int index = 1; index < argc; ++index)
		arguments.emplace_back(argv[index]);
	return Rhenium::RunFormatterCLI(arguments, std::cin, std::cout, std::cerr);
}
