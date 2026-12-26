#include "ProofKernel.h"
#include "Source.h"

#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv)
{
	Rhenium::KernelVerifyOptions options;
	bool                          print_summary = true;
	std::string                   cert_path;

	for (int i = 1; i < argc; ++i)
	{
		const std::string arg = argv[i];
		if (arg == "-h" || arg == "--help")
		{
			std::cout << "Usage: rhenium-verify-cert [OPTIONS] CERT.rhcert\n\n"
			          << "Independently verify a Rhenium binary proof certificate using only\n"
			          << "the standalone proof-checking kernel (zero prover/SMT/LLVM deps).\n\n"
			          << "Options:\n"
			          << "  -h, --help     Show this help\n"
			          << "  --strict       Reject non-elementary domain-step witnesses\n"
			          << "  --quiet        Suppress summary output on success\n";
			return 0;
		}
		if (arg == "--strict")
		{
			options.strict_kernel = true;
			continue;
		}
		if (arg == "--quiet")
		{
			print_summary = false;
			continue;
		}
		if (!arg.empty() && arg[0] == '-')
		{
			std::cerr << "rhenium-verify-cert: unknown option `" << arg << "`\n";
			return 2;
		}
		if (!cert_path.empty())
		{
			std::cerr << "rhenium-verify-cert: expected a single certificate path\n";
			return 2;
		}
		cert_path = arg;
	}

	if (cert_path.empty())
	{
		std::cerr << "rhenium-verify-cert: missing `.rhcert` path\n";
		return 2;
	}

	std::string error;
	const auto  cert = Rhenium::ReadProofCertificateFile(cert_path, error);
	if (!cert)
	{
		std::cerr << "rhenium-verify-cert: " << error << "\n";
		return 1;
	}

	const Rhenium::KernelVerifyResult result =
		Rhenium::VerifyStandaloneCertificate(*cert, options);
	if (print_summary || !result.ok)
		std::cout << Rhenium::FormatProofCertificateSummary(*cert, result);
	for (const Rhenium::Diagnostic& d: result.diagnostics)
		std::cerr << Rhenium::FormatDiagnostic(d, cert_path) << "\n";
	return result.ok ? 0 : 1;
}
