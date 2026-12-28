#include "SmtSolver.h"

namespace Rhenium
{
	// Stage-0 bootstrap stub: links zero SMT solver implementations and ignores
	// RHENIUM_SMT_SOLVER so Stage 0 is structurally guaranteed solver-free.
	std::unique_ptr<SmtBackend> CreateSmtBackend(const SmtOptions&) { return nullptr; }
	std::unique_ptr<SmtBackend> CreateBuiltinSmtBackend() { return nullptr; }
	std::unique_ptr<SmtBackend> CreateRheniumSmtBackend() { return nullptr; }
	std::unique_ptr<SmtBackend> CreateExternalSmtLibBackend(
		std::string,
		std::vector<std::string>
	)
	{
		return nullptr;
	}
}  // namespace Rhenium
