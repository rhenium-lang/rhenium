#include "SmtSolver.h"

#include <cstdlib>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace Rhenium
{
	std::unique_ptr<SmtBackend> CreateBuiltinSmtBackend()
	{
		return CreateRheniumSmtBackend();
	}

	std::unique_ptr<SmtBackend> CreateSmtBackend(const SmtOptions& options)
	{
		std::string spec = options.solver;
		if (spec.empty() || spec == "auto")
		{
			const char* env_solver = std::getenv("RHENIUM_SMT_SOLVER");
			if (env_solver && env_solver[0] != '\0')
				spec = env_solver;
			else
				spec = "builtin";
		}
		if (spec == "none" || spec == "off")
			return nullptr;
		if (spec == "rhenium" || spec == "builtin")
			return CreateRheniumSmtBackend();
#if defined(__EMSCRIPTEN__)
		return nullptr;
#else
		if (spec == "z3")
			return CreateExternalSmtLibBackend("z3", {"-in"});
		if (spec == "cvc5")
			return CreateExternalSmtLibBackend("cvc5", {"--lang", "smt2", "--produce-models"});
		if (spec == "bitwuzla")
			return CreateExternalSmtLibBackend("bitwuzla", {"--produce-models"});
		return CreateExternalSmtLibBackend(std::move(spec), {});
#endif
	}
}  // namespace Rhenium
