#include "CompilerCLI.h"

#include <unistd.h>

#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace
{
	bool UseDiagnosticColor()
	{
		if (std::getenv("NO_COLOR") != nullptr)
			return false;
		const char* term = std::getenv("TERM");
		return isatty(STDERR_FILENO) != 0 && (term == nullptr || std::string(term) != "dumb");
	}
}  // namespace

int main(int argc, char* argv[])
{
	std::vector<std::string> arguments;
	arguments.reserve(argc > 1 ? static_cast<std::size_t>(argc - 1) : 0);
	for (int index = 1; index < argc; ++index)
		arguments.emplace_back(argv[index]);
	return Rhenium::Native::RunCompilerCLI(
		arguments,
		std::cin,
		std::cout,
		std::cerr,
		UseDiagnosticColor()
	);
}
