// Rhenium WebAssembly Sandbox C ABI (Part 1: Zero-LLVM In-Browser Compiler, Prover, SMT, LSP & Formatter)
// Compiled with Emscripten wasm64 + -sMEMORY64=2 (Binaryen Memory64Lowering -> universal wasm32).
// All pointers at the JS boundary are exposed as 32-bit byte offsets inside linear memory (< 1 GiB cap).

#include "Formatter.h"
#include "LSP.h"
#include "Parser.h"
#include "ProofKernel.h"
#include "Semantics.h"
#include "Source.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <locale>
#include <memory>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#ifdef __EMSCRIPTEN__
#include <emscripten/emscripten.h>
#define RH_WASM_EXPORT extern "C" EMSCRIPTEN_KEEPALIVE
#else
#define RH_WASM_EXPORT extern "C"
#endif

namespace
{
	constexpr std::uint32_t kAbiVersion    = 1u;
	constexpr std::uint32_t kMaxInputBytes = 4u * 1024u * 1024u;  // 4 MiB safety cap

	enum : std::uint32_t
	{
		RH_STRICT  = 1u,
		RH_EXPLAIN = 2u,
		RH_IR      = 4u,
		RH_CERT    = 8u,
	};

	enum : std::uint32_t
	{
		RH_JSON         = 0u,
		RH_TEXT         = 1u,
		RH_BINARY       = 2u,
		RH_EXPLAIN_TEXT = 3u,
		RH_SLOT_COUNT   = 4u,
	};

	struct SandboxState
	{
		std::vector<std::uint8_t>              input;
		std::vector<std::uint8_t>              outputs[RH_SLOT_COUNT];
		std::unique_ptr<Rhenium::LspSession>   lsp;
	};

	SandboxState& State()
	{
		static SandboxState state;
		return state;
	}

	void ClearOutputs()
	{
		auto& s = State();
		for (std::uint32_t i = 0; i < RH_SLOT_COUNT; ++i)
			s.outputs[i].clear();
	}

	void SetOutputText(std::uint32_t slot, std::string_view text)
	{
		if (slot >= RH_SLOT_COUNT)
			return;
		auto& dst = State().outputs[slot];
		dst.resize(text.size());
		if (!text.empty())
			std::memcpy(dst.data(), text.data(), text.size());
	}

	void SetOutputBytes(std::uint32_t slot, const std::vector<std::uint8_t>& bytes)
	{
		if (slot >= RH_SLOT_COUNT)
			return;
		State().outputs[slot] = bytes;
	}

	void AppendKernelResultJson(
		std::ostream&                      out,
		const Rhenium::KernelVerifyResult& kr
	)
	{
		out << "{\"ok\":" << (kr.ok ? "true" : "false")
		    << ",\"total_obligations\":" << kr.total_obligations
		    << ",\"elementary_verified\":" << kr.elementary_verified
		    << ",\"constant_verified\":" << kr.constant_verified
		    << ",\"interval_verified\":" << kr.interval_verified
		    << ",\"farkas_verified\":" << kr.farkas_verified
		    << ",\"rup_verified\":" << kr.rup_verified
		    << ",\"float_verified\":" << kr.float_verified
		    << ",\"enum_verified\":" << kr.enum_verified
		    << ",\"domain_step_accepted\":" << kr.domain_step_accepted
		    << ",\"domain_step_present\":" << kr.domain_step_present
		    << ",\"rejected_obligations\":" << kr.rejected_obligations
		    << ",\"diagnostics\":";
		Rhenium::AppendDiagnosticsJsonArray(out, kr.diagnostics, "playground.rhcert");
		out << '}';
	}

	std::string BytesToHex(const std::uint8_t* data, std::size_t size)
	{
		static constexpr char kHex[] = "0123456789abcdef";
		std::string           out;
		out.reserve(size * 2u);
		for (std::size_t i = 0; i < size; ++i)
		{
			out.push_back(kHex[data[i] >> 4u]);
			out.push_back(kHex[data[i] & 0x0fu]);
		}
		return out;
	}

	void AppendFormattedDiagnosticsArray(
		std::ostream&                             out,
		const std::vector<Rhenium::Diagnostic>&   diagnostics,
		const std::string&                        file_name,
		std::string_view                          source
	)
	{
		out << '[';
		for (std::size_t i = 0; i < diagnostics.size(); ++i)
		{
			if (i != 0)
				out << ',';
			const std::string rendered =
				Rhenium::FormatDiagnostic(diagnostics[i], file_name, source, false);
			Rhenium::AppendJsonString(out, rendered);
		}
		out << ']';
	}

	Rhenium::LspSession& EnsureLsp()
	{
		auto& s = State();
		if (!s.lsp)
		{
			Rhenium::LspOptions opts;
			opts.max_threads = 1u;
			s.lsp            = std::make_unique<Rhenium::LspSession>(false, std::move(opts));
		}
		return *s.lsp;
	}
}  // namespace

RH_WASM_EXPORT std::uint32_t rh1_abi_version(void)
{
	return kAbiVersion;
}

RH_WASM_EXPORT std::uint32_t rh1_input(std::uint32_t bytes)
{
	ClearOutputs();
	if (bytes > kMaxInputBytes)
		return 0u;
	auto& buf = State().input;
	try
	{
		buf.assign(bytes, 0u);
		if (bytes == 0u)
			buf.reserve(1u);
	}
	catch (...)
	{
		buf.clear();
		return 0u;
	}
	const std::uintptr_t addr = reinterpret_cast<std::uintptr_t>(buf.data());
	if (addr == 0u || addr > 0xffffffffu)
		return 0u;
	return static_cast<std::uint32_t>(addr);
}

RH_WASM_EXPORT std::uint32_t rh1_output_offset(std::uint32_t slot)
{
	if (slot >= RH_SLOT_COUNT)
		return 0u;
	const auto& buf = State().outputs[slot];
	if (buf.empty())
		return 0u;
	const std::uintptr_t addr = reinterpret_cast<std::uintptr_t>(buf.data());
	if (addr > 0xffffffffu)
		return 0u;
	return static_cast<std::uint32_t>(addr);
}

RH_WASM_EXPORT std::uint32_t rh1_output_size(std::uint32_t slot)
{
	if (slot >= RH_SLOT_COUNT)
		return 0u;
	const std::size_t sz = State().outputs[slot].size();
	if (sz > 0xffffffffu)
		return 0u;
	return static_cast<std::uint32_t>(sz);
}

RH_WASM_EXPORT void rh1_lsp_reset(void)
{
	State().lsp.reset();
	ClearOutputs();
}

RH_WASM_EXPORT std::int32_t rh1_lsp(void)
{
	ClearOutputs();
	try
	{
		const auto&      in = State().input;
		std::string_view payload(reinterpret_cast<const char*>(in.data()), in.size());
		std::string      response = EnsureLsp().HandleMessage(payload);
		SetOutputText(RH_JSON, response);
		return 0;
	}
	catch (const std::exception& ex)
	{
		std::ostringstream err;
		err.imbue(std::locale::classic());
		err << "{\"ok\":false,\"error\":";
		Rhenium::AppendJsonString(err, ex.what());
		err << '}';
		SetOutputText(RH_JSON, err.str());
		return -2;
	}
	catch (...)
	{
		SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"internal exception in rh1_lsp\"}");
		return -2;
	}
}

RH_WASM_EXPORT std::int32_t rh1_format(std::uint32_t line_width)
{
	ClearOutputs();
	try
	{
		const auto&      in = State().input;
		std::string_view source(reinterpret_cast<const char*>(in.data()), in.size());
		const unsigned   width =
			(line_width >= 40u && line_width <= 240u) ? line_width : 100u;

		Rhenium::Parser      parser(source);
		Rhenium::ParseResult parsed = parser.ParseModule();
		std::ostringstream   out;
		out.imbue(std::locale::classic());
		if (!parsed.module || Rhenium::HasErrors(parsed.diagnostics))
		{
			out << "{\"ok\":false,\"diagnostics\":";
			Rhenium::AppendDiagnosticsJsonArray(out, parsed.diagnostics, "playground.rhn");
			out << ",\"formatted_diagnostics\":";
			AppendFormattedDiagnosticsArray(out, parsed.diagnostics, "playground.rhn", source);
			out << '}';
			SetOutputText(RH_JSON, out.str());
			return 1;
		}
		const std::string formatted = Rhenium::Formatter().Format(source, *parsed.module, width);
		SetOutputText(RH_TEXT, formatted);
		out << "{\"ok\":true,\"changed\":" << (formatted != source ? "true" : "false")
		    << ",\"diagnostics\":[]}";
		SetOutputText(RH_JSON, out.str());
		return 0;
	}
	catch (const std::exception& ex)
	{
		std::ostringstream err;
		err.imbue(std::locale::classic());
		err << "{\"ok\":false,\"error\":";
		Rhenium::AppendJsonString(err, ex.what());
		err << '}';
		SetOutputText(RH_JSON, err.str());
		return -2;
	}
	catch (...)
	{
		SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"internal exception in rh1_format\"}");
		return -2;
	}
}

RH_WASM_EXPORT std::int32_t rh1_check(std::uint32_t flags, std::uint32_t smt_rlimit)
{
	ClearOutputs();
	try
	{
		const auto&        in = State().input;
		std::string_view   source(reinterpret_cast<const char*>(in.data()), in.size());
		const std::string  file_name     = "playground.rhn";
		const bool         strict_kernel = (flags & RH_STRICT) != 0u;
		const bool         want_explain  = (flags & RH_EXPLAIN) != 0u;
		const bool         want_ir       = (flags & RH_IR) != 0u;
		const bool         want_cert     = (flags & RH_CERT) != 0u;

		std::vector<Rhenium::Diagnostic> diagnostics;
		Rhenium::Parser                  parser(source);
		Rhenium::ParseResult             parsed = parser.ParseModule();
		diagnostics.insert(
			diagnostics.end(), parsed.diagnostics.begin(), parsed.diagnostics.end()
		);

		bool                                    type_checked    = false;
		bool                                    proof_checked   = false;
		bool                                    proved          = false;
		bool                                    kernel_verified = false;
		std::string                             module_name     = file_name;
		std::string                             ir_hash_hex;
		std::string                             cert_sha256_hex;
		std::size_t                             cert_size_bytes = 0u;
		std::optional<Rhenium::ProofExplainReport> explain_report;
		Rhenium::KernelVerifyResult                kernel_result;
		Rhenium::VerificationProofResult::Statistics stats;
		std::string                                  cert_summary;

		if (parsed.module && !Rhenium::HasErrors(diagnostics))
		{
			if (!parsed.module->name.empty())
				module_name = parsed.module->name;

			Rhenium::CheckOptions  check_opts;
			Rhenium::SemanticModel semantics =
				Rhenium::TypeChecker().Check(*parsed.module, {}, check_opts);
			type_checked = semantics.type_checked;
			diagnostics.insert(
				diagnostics.end(), semantics.diagnostics.begin(), semantics.diagnostics.end()
			);

			if (!Rhenium::HasErrors(diagnostics))
			{
				Rhenium::VerificationBuildResult built =
					Rhenium::BuildVerificationIR(*parsed.module, semantics);
				diagnostics.insert(
					diagnostics.end(), built.diagnostics.begin(), built.diagnostics.end()
				);

				if (!Rhenium::HasErrors(diagnostics))
				{
					const auto ir_issues = Rhenium::VerifyVerificationIR(built.module);
					for (const auto& issue: ir_issues)
					{
						diagnostics.push_back(Rhenium::Diagnostic{
							Rhenium::DiagnosticSeverity::Error,
							Rhenium::DiagnosticPhase::Prover,
							issue.span,
							"internal VerificationIR error: " + issue.message,
							{},
						});
					}
				}

				if (!Rhenium::HasErrors(diagnostics))
				{
					ir_hash_hex =
						Rhenium::Sha256Hex(Rhenium::ComputeVerificationIRHash(built.module));
					if (want_ir)
						SetOutputText(RH_TEXT, Rhenium::DumpVerificationIR(built.module));

					Rhenium::ProofOptions proof_opts;
					proof_opts.max_threads   = 1u;
					proof_opts.smt.solver    = "rhenium";
					proof_opts.smt.rlimit    = smt_rlimit != 0u ? smt_rlimit : 250000u;
					proof_opts.strict_kernel = strict_kernel;
					proof_opts.collect_explain = want_explain;

					Rhenium::VerificationProofResult proof =
						Rhenium::ProveVerificationIR(built.module, proof_opts);
					proof_checked   = proof.checked;
					proved          = proof.complete && !Rhenium::HasErrors(proof.diagnostics);
					kernel_result   = proof.kernel_result;
					kernel_verified = proved && proof.kernel_result.ok;
					stats           = proof.statistics;
					diagnostics.insert(
						diagnostics.end(), proof.diagnostics.begin(), proof.diagnostics.end()
					);

					if (want_explain && proof.checked)
					{
						Rhenium::ProofExplainReport rep;
						rep.module_name                 = module_name;
						rep.proved                      = proved;
						rep.codegen_eligible            = proved;
						rep.codegen_attempted           = false;
						rep.codegen_succeeded           = false;
						rep.checked_exports             = false;
						rep.minimal_tcb_requested       = strict_kernel;
						rep.kernel_verified             = kernel_verified;
						rep.kernel_total_obligations    = proof.kernel_result.total_obligations;
						rep.kernel_elementary_verified  = proof.kernel_result.elementary_verified;
						rep.kernel_domain_step_accepted = proof.kernel_result.domain_step_accepted;
						rep.prover_trusted_steps        = proof.kernel_result.domain_step_present;
						if (rep.prover_trusted_steps == 0u)
						{
							for (const auto& fn_rep: proof.function_reports)
								rep.prover_trusted_steps += fn_rep.witness_domain_step;
						}
						rep.rejected_obligations = proof.kernel_result.rejected_obligations;
						rep.minimal_tcb_passed   = strict_kernel && rep.kernel_verified
						                        && rep.prover_trusted_steps == 0u;
						rep.functions            = std::move(proof.function_reports);
						SetOutputText(RH_EXPLAIN_TEXT, Rhenium::FormatProofExplainText(rep));
						explain_report = std::move(rep);
					}

					if (want_cert && kernel_verified)
					{
						const std::vector<std::uint8_t> cert_bytes =
							Rhenium::SerializeProofCertificate(proof.certificate);
						cert_size_bytes = cert_bytes.size();
						cert_sha256_hex = Rhenium::Sha256Hex(
							Rhenium::Sha256(cert_bytes.data(), cert_bytes.size())
						);
						cert_summary = Rhenium::FormatProofCertificateSummary(
							proof.certificate, proof.kernel_result
						);
						SetOutputBytes(RH_BINARY, cert_bytes);
					}
				}
			}
		}

		const bool ok = !Rhenium::HasErrors(diagnostics) && proved && kernel_verified;

		std::ostringstream out;
		out.imbue(std::locale::classic());
		out << "{\"ok\":" << (ok ? "true" : "false")
		    << ",\"module\":";
		Rhenium::AppendJsonString(out, module_name);
		out << ",\"type_checked\":" << (type_checked ? "true" : "false")
		    << ",\"proof_checked\":" << (proof_checked ? "true" : "false")
		    << ",\"proved\":" << (proved ? "true" : "false")
		    << ",\"kernel_verified\":" << (kernel_verified ? "true" : "false")
		    << ",\"strict_kernel\":" << (strict_kernel ? "true" : "false")
		    << ",\"cert_format_version\":" << Rhenium::kProofCertificateVersion
		    << ",\"ir_hash\":";
		Rhenium::AppendJsonString(out, ir_hash_hex);
		out << ",\"cert_bytes\":" << cert_size_bytes
		    << ",\"cert_sha256\":";
		Rhenium::AppendJsonString(out, cert_sha256_hex);
		out << ",\"cert_summary\":";
		Rhenium::AppendJsonString(out, cert_summary);
		out << ",\"kernel\":";
		AppendKernelResultJson(out, kernel_result);
		out << ",\"statistics\":{"
		    << "\"functions_analyzed\":" << stats.functions_analyzed
		    << ",\"smt_queries\":" << stats.smt_queries
		    << ",\"smt_proved\":" << stats.smt_proved
		    << ",\"smt_counterexamples\":" << stats.smt_counterexamples
		    << ",\"smt_cache_hits\":" << stats.smt_cache_hits
		    << ",\"smt_unknowns\":" << stats.smt_unknowns
		    << ",\"worker_threads_used\":" << stats.worker_threads_used
		    << "}";
		if (explain_report.has_value())
		{
			out << ",\"explain\":" << Rhenium::FormatProofExplainJson(*explain_report);
		}
		out << ",\"diagnostics\":";
		Rhenium::AppendDiagnosticsJsonArray(out, diagnostics, file_name);
		out << ",\"formatted_diagnostics\":";
		AppendFormattedDiagnosticsArray(out, diagnostics, file_name, source);
		out << '}';

		SetOutputText(RH_JSON, out.str());
		return ok ? 0 : 1;
	}
	catch (const std::exception& ex)
	{
		std::ostringstream err;
		err.imbue(std::locale::classic());
		err << "{\"ok\":false,\"error\":";
		Rhenium::AppendJsonString(err, ex.what());
		err << '}';
		SetOutputText(RH_JSON, err.str());
		return -2;
	}
	catch (...)
	{
		SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"internal exception in rh1_check\"}");
		return -2;
	}
}

RH_WASM_EXPORT std::int32_t rh1_verify(std::uint32_t flags)
{
	ClearOutputs();
	try
	{
		const auto& in            = State().input;
		const bool  strict_kernel = (flags & RH_STRICT) != 0u;
		std::string err;
		auto        cert = Rhenium::DeserializeProofCertificate(in.data(), in.size(), err);

		std::ostringstream out;
		out.imbue(std::locale::classic());
		if (!cert)
		{
			out << "{\"ok\":false,\"integrity_ok\":false,\"standalone_ok\":false,\"error\":";
			Rhenium::AppendJsonString(out, err);
			out << '}';
			SetOutputText(RH_JSON, out.str());
			return 1;
		}
		Rhenium::KernelVerifyOptions kopts;
		kopts.strict_kernel     = strict_kernel;
		kopts.check_ir_coverage = false;
		const Rhenium::KernelVerifyResult kr = Rhenium::VerifyStandaloneCertificate(*cert, kopts);
		const std::string summary = Rhenium::FormatProofCertificateSummary(*cert, kr);

		out << "{\"ok\":" << (kr.ok ? "true" : "false")
		    << ",\"integrity_ok\":true"
		    << ",\"standalone_ok\":" << (kr.ok ? "true" : "false")
		    << ",\"format_version\":" << cert->format_version
		    << ",\"module\":";
		Rhenium::AppendJsonString(out, cert->module_name);
		out << ",\"ir_hash\":";
		Rhenium::AppendJsonString(out, Rhenium::Sha256Hex(cert->ir_hash));
		out << ",\"summary\":";
		Rhenium::AppendJsonString(out, summary);
		out << ",\"kernel\":";
		AppendKernelResultJson(out, kr);
		out << '}';
		SetOutputText(RH_JSON, out.str());
		return kr.ok ? 0 : 1;
	}
	catch (const std::exception& ex)
	{
		std::ostringstream err;
		err.imbue(std::locale::classic());
		err << "{\"ok\":false,\"error\":";
		Rhenium::AppendJsonString(err, ex.what());
		err << '}';
		SetOutputText(RH_JSON, err.str());
		return -2;
	}
	catch (...)
	{
		SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"internal exception in rh1_verify\"}");
		return -2;
	}
}

RH_WASM_EXPORT std::int32_t rh1_replay(std::uint32_t source_bytes, std::uint32_t flags)
{
	ClearOutputs();
	try
	{
		const auto& in = State().input;
		if (source_bytes > in.size())
		{
			SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"source_bytes exceeds input size\"}");
			return -1;
		}
		std::string_view    source(reinterpret_cast<const char*>(in.data()), source_bytes);
		const std::uint8_t* cert_ptr = in.data() + source_bytes;
		const std::size_t   cert_len = in.size() - source_bytes;
		const bool          strict_kernel = (flags & RH_STRICT) != 0u;

		std::string cert_err;
		auto        cert = Rhenium::DeserializeProofCertificate(cert_ptr, cert_len, cert_err);
		std::ostringstream out;
		out.imbue(std::locale::classic());
		if (!cert)
		{
			out << "{\"ok\":false,\"integrity_ok\":false,\"standalone_ok\":false,"
			    << "\"source_bound_ok\":false,\"error\":";
			Rhenium::AppendJsonString(out, cert_err);
			out << '}';
			SetOutputText(RH_JSON, out.str());
			return 1;
		}

		// Gate 2: Standalone witness replay
		Rhenium::KernelVerifyOptions standalone_opts;
		standalone_opts.strict_kernel     = strict_kernel;
		standalone_opts.check_ir_coverage = false;
		const Rhenium::KernelVerifyResult standalone_kr =
			Rhenium::VerifyStandaloneCertificate(*cert, standalone_opts);

		// Gate 3: Source-bound VerificationIR hash + coverage + witness provenance replay
		bool                         source_built = false;
		std::string                  source_ir_hash;
		std::vector<Rhenium::Diagnostic> build_diags;
		Rhenium::KernelVerifyResult  bound_kr;

		Rhenium::Parser      parser(source);
		Rhenium::ParseResult parsed = parser.ParseModule();
		build_diags.insert(
			build_diags.end(), parsed.diagnostics.begin(), parsed.diagnostics.end()
		);
		if (parsed.module && !Rhenium::HasErrors(build_diags))
		{
			Rhenium::SemanticModel semantics = Rhenium::TypeChecker().Check(*parsed.module);
			build_diags.insert(
				build_diags.end(), semantics.diagnostics.begin(), semantics.diagnostics.end()
			);
			if (!Rhenium::HasErrors(build_diags))
			{
				Rhenium::VerificationBuildResult built =
					Rhenium::BuildVerificationIR(*parsed.module, semantics);
				build_diags.insert(
					build_diags.end(), built.diagnostics.begin(), built.diagnostics.end()
				);
				if (!Rhenium::HasErrors(build_diags))
				{
					source_built   = true;
					source_ir_hash = Rhenium::Sha256Hex(
						Rhenium::ComputeVerificationIRHash(built.module)
					);
					Rhenium::KernelVerifyOptions bound_opts;
					bound_opts.strict_kernel     = strict_kernel;
					bound_opts.check_ir_coverage = true;
					bound_kr = Rhenium::VerifyProofCertificate(built.module, *cert, bound_opts);
				}
			}
		}

		const std::string cert_ir_hash = Rhenium::Sha256Hex(cert->ir_hash);
		const bool        ok           = source_built && bound_kr.ok;
		out << "{\"ok\":" << (ok ? "true" : "false")
		    << ",\"integrity_ok\":true"
		    << ",\"standalone_ok\":" << (standalone_kr.ok ? "true" : "false")
		    << ",\"source_bound_ok\":" << (ok ? "true" : "false")
		    << ",\"format_version\":" << cert->format_version
		    << ",\"module\":";
		Rhenium::AppendJsonString(out, cert->module_name);
		out << ",\"cert_ir_hash\":";
		Rhenium::AppendJsonString(out, cert_ir_hash);
		out << ",\"source_ir_hash\":";
		Rhenium::AppendJsonString(out, source_ir_hash);
		out << ",\"ir_hash_matches\":"
		    << ((source_built && source_ir_hash == cert_ir_hash) ? "true" : "false")
		    << ",\"standalone_kernel\":";
		AppendKernelResultJson(out, standalone_kr);
		out << ",\"bound_kernel\":";
		AppendKernelResultJson(out, bound_kr);
		out << ",\"build_diagnostics\":";
		Rhenium::AppendDiagnosticsJsonArray(out, build_diags, "playground.rhn");
		out << ",\"summary\":";
		Rhenium::AppendJsonString(
			out, Rhenium::FormatProofCertificateSummary(*cert, source_built ? bound_kr : standalone_kr)
		);
		out << '}';
		SetOutputText(RH_JSON, out.str());
		return ok ? 0 : 1;
	}
	catch (const std::exception& ex)
	{
		std::ostringstream err;
		err.imbue(std::locale::classic());
		err << "{\"ok\":false,\"error\":";
		Rhenium::AppendJsonString(err, ex.what());
		err << '}';
		SetOutputText(RH_JSON, err.str());
		return -2;
	}
	catch (...)
	{
		SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"internal exception in rh1_replay\"}");
		return -2;
	}
}

// Re-signs a `.rhcert` v5 certificate with a mutated mathematical witness (valid SHA-256
// integrity footer, invalid mathematical proof!) so playground users can verify that
// ProofKernel checks the math itself rather than only trusting a file checksum.
RH_WASM_EXPORT std::int32_t rh1_tamper_witness_resign(void)
{
	ClearOutputs();
	try
	{
		const auto& in = State().input;
		std::string err;
		auto        cert = Rhenium::DeserializeProofCertificate(in.data(), in.size(), err);
		if (!cert || cert->obligations.empty())
		{
			SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"certificate has no obligations to tamper\"}");
			return 1;
		}
		// Mutate the first obligation witness mathematically while keeping a valid `.rhcert` v5 format + SHA-256!
		Rhenium::ObligationCertificate& ob = cert->obligations[0];
		std::string                     desc;
		switch (ob.witness.kind)
		{
			case Rhenium::ProofWitnessKind::IntervalArithmetic:
				ob.witness.lhs.lo = 1;
				ob.witness.lhs.hi = 0;
				desc = "inverted IntervalArithmetic witness [1, 0] and re-signed SHA-256";
				break;
			case Rhenium::ProofWitnessKind::FarkasTree:
				if (!ob.witness.farkas.nodes.empty()
				    && !ob.witness.farkas.nodes[0].farkas.multipliers.empty())
				{
					ob.witness.farkas.nodes[0].farkas.multipliers[0].second = 0;
					desc = "zeroed Farkas multiplier lambda_0 and re-signed SHA-256";
				}
				else
				{
					ob.witness.farkas.base_constraints.clear();
					desc = "cleared Farkas constraints and re-signed SHA-256";
				}
				break;
			case Rhenium::ProofWitnessKind::RupProof:
				ob.witness.rup.steps.clear();
				desc = "cleared RUP derivation steps and re-signed SHA-256";
				break;
			case Rhenium::ProofWitnessKind::ConstantEval:
				ob.witness.constant_holds = false;
				desc = "flipped ConstantEval witness to false and re-signed SHA-256";
				break;
			default:
				ob.witness.kind      = Rhenium::ProofWitnessKind::ConstantEval;
				ob.witness.constant_holds = false;
				desc = "replaced witness with false ConstantEval and re-signed SHA-256";
				break;
		}
		const std::vector<std::uint8_t> tampered = Rhenium::SerializeProofCertificate(*cert);
		const std::string               sha_hex =
			Rhenium::Sha256Hex(Rhenium::Sha256(tampered.data(), tampered.size()));
		SetOutputBytes(RH_BINARY, tampered);

		std::ostringstream out;
		out.imbue(std::locale::classic());
		out << "{\"ok\":true,\"description\":";
		Rhenium::AppendJsonString(out, desc);
		out << ",\"cert_bytes\":" << tampered.size()
		    << ",\"cert_sha256\":";
		Rhenium::AppendJsonString(out, sha_hex);
		out << ",\"cert_hex_preview\":";
		Rhenium::AppendJsonString(
			out, BytesToHex(tampered.data(), std::min<std::size_t>(tampered.size(), 64u))
		);
		out << '}';
		SetOutputText(RH_JSON, out.str());
		return 0;
	}
	catch (...)
	{
		SetOutputText(RH_JSON, "{\"ok\":false,\"error\":\"internal exception in rh1_tamper_witness_resign\"}");
		return -2;
	}
}
