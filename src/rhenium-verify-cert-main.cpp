#include "ProofKernel.h"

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
#include <windows.h>
#endif
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv)
{
#ifdef _WIN32
	(void)SetDllDirectoryA("");
#endif
	std::vector<std::string> arguments;
	arguments.reserve(argc > 1 ? static_cast<std::size_t>(argc - 1) : 0);
	for (int i = 1; i < argc; ++i)
		arguments.emplace_back(argv[i]);
	return Rhenium::RunVerifyCertCLI(arguments, std::cout, std::cerr);
}
