// Isolated TCB Standalone ProofKernel WebAssembly Module (`rhenium_kernel.wasm`)
// Links ONLY `src/ProofKernel.cpp` + `src/Source.cpp` — ZERO compiler frontend,
// ZERO prover, ZERO SMT solver, ZERO JSON library, ZERO LLVM, ZERO C++ exceptions.

#include "ProofKernel.h"
#include "Source.h"

#include <cstdint>
#include <cstring>
#include <locale>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#ifdef __EMSCRIPTEN__
#include <emscripten/emscripten.h>
#define RHK_WASM_EXPORT extern "C" EMSCRIPTEN_KEEPALIVE
#else
#define RHK_WASM_EXPORT extern "C"
#endif

namespace
{
	constexpr std::uint32_t kAbiVersion    = 1u;
	constexpr std::uint32_t kMaxInputBytes = 4u * 1024u * 1024u;

	enum : std::uint32_t
	{
		RHK_STRICT = 1u,
	};

	struct KernelState
	{
		std::vector<std::uint8_t> input;
		std::vector<std::uint8_t> output_json;
	};

	KernelState& State()
	{
		static KernelState state;
		return state;
	}

	void SetJson(std::string_view text)
	{
		auto& dst = State().output_json;
		dst.resize(text.size());
		if (!text.empty())
			std::memcpy(dst.data(), text.data(), text.size());
	}
}  // namespace

RHK_WASM_EXPORT std::uint32_t rhk_abi_version(void)
{
	return kAbiVersion;
}

RHK_WASM_EXPORT std::uint32_t rhk_input(std::uint32_t bytes)
{
	State().output_json.clear();
	if (bytes > kMaxInputBytes)
		return 0u;
	auto& buf = State().input;
	buf.assign(bytes, 0u);
	if (bytes == 0u)
		buf.reserve(1u);
	const std::uintptr_t addr = reinterpret_cast<std::uintptr_t>(buf.data());
	if (addr == 0u || addr > 0xffffffffu)
		return 0u;
	return static_cast<std::uint32_t>(addr);
}

RHK_WASM_EXPORT std::uint32_t rhk_output_offset(void)
{
	const auto& buf = State().output_json;
	if (buf.empty())
		return 0u;
	const std::uintptr_t addr = reinterpret_cast<std::uintptr_t>(buf.data());
	if (addr > 0xffffffffu)
		return 0u;
	return static_cast<std::uint32_t>(addr);
}

RHK_WASM_EXPORT std::uint32_t rhk_output_size(void)
{
	const std::size_t sz = State().output_json.size();
	if (sz > 0xffffffffu)
		return 0u;
	return static_cast<std::uint32_t>(sz);
}

RHK_WASM_EXPORT std::int32_t rhk_verify(std::uint32_t flags)
{
	State().output_json.clear();
	const auto& in            = State().input;
	const bool  strict_kernel = (flags & RHK_STRICT) != 0u;

	std::string err;
	auto        cert = Rhenium::DeserializeProofCertificate(in.data(), in.size(), err);

	std::ostringstream out;
	out.imbue(std::locale::classic());
	if (!cert)
	{
		out << "{\"ok\":false,\"integrity_ok\":false,\"standalone_ok\":false,\"error\":";
		Rhenium::AppendJsonString(out, err);
		out << '}';
		SetJson(out.str());
		return 1;
	}

	Rhenium::KernelVerifyOptions opts;
	opts.strict_kernel     = strict_kernel;
	opts.check_ir_coverage = false;
	const Rhenium::KernelVerifyResult kr      = Rhenium::VerifyStandaloneCertificate(*cert, opts);
	const std::string                 summary = Rhenium::FormatProofCertificateSummary(*cert, kr);

	out << "{\"ok\":" << (kr.ok ? "true" : "false")
	    << ",\"integrity_ok\":true"
	    << ",\"standalone_ok\":" << (kr.ok ? "true" : "false")
	    << ",\"strict_kernel\":" << (strict_kernel ? "true" : "false")
	    << ",\"format_version\":" << cert->format_version
	    << ",\"module\":";
	Rhenium::AppendJsonString(out, cert->module_name);
	out << ",\"ir_hash\":";
	Rhenium::AppendJsonString(out, Rhenium::Sha256Hex(cert->ir_hash));
	out << ",\"total_obligations\":" << kr.total_obligations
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
	    << ",\"summary\":";
	Rhenium::AppendJsonString(out, summary);
	out << ",\"diagnostics\":";
	Rhenium::AppendDiagnosticsJsonArray(out, kr.diagnostics, "standalone.rhcert");
	out << '}';

	SetJson(out.str());
	return kr.ok ? 0 : 1;
}
