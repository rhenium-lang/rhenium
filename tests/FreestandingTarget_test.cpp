#include "Compiler.h"
#include "CompilerCLI.h"
#include "ModuleInterface.h"
#include "Parser.h"
#include "ProofKernel.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace fs = std::filesystem;

namespace
{
	using namespace Rhenium;

	class TempDirectory
	{
	public:
		TempDirectory()
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm',
			                          '-', 'f', 's', '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			char*             created = mkdtemp(pattern.data());
			if (created == nullptr)
				throw std::runtime_error("mkdtemp failed");
			m_path = created;
		}

		~TempDirectory()
		{
			std::error_code ec;
			fs::remove_all(m_path, ec);
		}

		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	std::vector<std::uint8_t> ReadBinaryFile(const fs::path& path)
	{
		std::ifstream in(path, std::ios::binary);
		if (!in)
			return {};
		return std::vector<std::uint8_t>(
			(std::istreambuf_iterator<char>(in)),
			std::istreambuf_iterator<char>()
		);
	}

	std::string ReadTextFile(const fs::path& path)
	{
		std::ifstream in(path, std::ios::binary);
		if (!in)
			return {};
		return std::string((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
	}

	std::uint16_t ReadLE16(const std::vector<std::uint8_t>& buf, std::size_t off)
	{
		return static_cast<std::uint16_t>(buf[off])
		     | static_cast<std::uint16_t>(static_cast<std::uint16_t>(buf[off + 1]) << 8u);
	}

	std::uint32_t ReadLE32(const std::vector<std::uint8_t>& buf, std::size_t off)
	{
		return static_cast<std::uint32_t>(buf[off])
		     | (static_cast<std::uint32_t>(buf[off + 1]) << 8u)
		     | (static_cast<std::uint32_t>(buf[off + 2]) << 16u)
		     | (static_cast<std::uint32_t>(buf[off + 3]) << 24u);
	}

	std::uint64_t ReadLE64(const std::vector<std::uint8_t>& buf, std::size_t off)
	{
		std::uint64_t v = 0;
		for (unsigned i = 0; i < 8u; ++i)
			v |= static_cast<std::uint64_t>(buf[off + i]) << (i * 8u);
		return v;
	}

	// Strict portable ELF64 relocatable object inspector (zero external `readelf`/`nm` deps;
	// runs identically on Linux x86-64/AArch64 and macOS arm64).
	struct ParsedElf64Object
	{
		bool                            valid     = false;
		std::uint16_t                   e_type    = 0;
		std::uint16_t                   e_machine = 0;
		std::vector<std::string>        undefined_symbols;
		std::unordered_set<std::string> defined_global_functions;
	};

	ParsedElf64Object ParseElf64Object(const std::vector<std::uint8_t>& bytes)
	{
		ParsedElf64Object out;
		if (bytes.size() < 64u)
			return out;
		if (bytes[0] != 0x7fu || bytes[1] != 'E' || bytes[2] != 'L' || bytes[3] != 'F')
			return out;
		if (bytes[4] != 2u || bytes[5] != 1u)  // ELFCLASS64, ELFDATA2LSB
			return out;

		out.e_type                  = ReadLE16(bytes, 16u);
		out.e_machine               = ReadLE16(bytes, 18u);
		const std::uint64_t shoff   = ReadLE64(bytes, 40u);
		const std::uint16_t shentsz = ReadLE16(bytes, 58u);
		const std::uint16_t shnum   = ReadLE16(bytes, 60u);
		if (shentsz < 64u || shnum == 0u)
			return out;
		if (shoff > bytes.size()
		    || static_cast<std::uint64_t>(shnum) * shentsz > bytes.size() - shoff)
			return out;

		constexpr std::uint32_t kShtSymtab = 2u;
		constexpr std::uint32_t kShtStrtab = 3u;
		constexpr std::uint16_t kShnUndef  = 0u;
		constexpr std::uint16_t kShnLoRes  = 0xff00u;
		constexpr std::uint8_t  kStbGlobal = 1u;
		constexpr std::uint8_t  kSttFunc   = 2u;
		constexpr std::uint8_t  kSttSect   = 3u;
		constexpr std::uint8_t  kSttFile   = 4u;

		bool found_symtab = false;
		for (std::uint16_t si = 0; si < shnum; ++si)
		{
			const std::size_t sh_off =
				static_cast<std::size_t>(shoff + static_cast<std::uint64_t>(si) * shentsz);
			const std::uint32_t sh_type = ReadLE32(bytes, sh_off + 4u);
			if (sh_type != kShtSymtab)
				continue;
			found_symtab                  = true;
			const std::uint64_t sym_off   = ReadLE64(bytes, sh_off + 24u);
			const std::uint64_t sym_size  = ReadLE64(bytes, sh_off + 32u);
			const std::uint32_t str_idx   = ReadLE32(bytes, sh_off + 40u);
			const std::uint64_t sym_entsz = ReadLE64(bytes, sh_off + 56u);
			if (sym_entsz < 24u || (sym_size % sym_entsz) != 0u || str_idx >= shnum)
				return out;
			if (sym_off > bytes.size() || sym_size > bytes.size() - sym_off)
				return out;

			const std::size_t str_sh_off =
				static_cast<std::size_t>(shoff + static_cast<std::uint64_t>(str_idx) * shentsz);
			if (ReadLE32(bytes, str_sh_off + 4u) != kShtStrtab)
				return out;
			const std::uint64_t str_off  = ReadLE64(bytes, str_sh_off + 24u);
			const std::uint64_t str_size = ReadLE64(bytes, str_sh_off + 32u);
			if (str_off > bytes.size() || str_size > bytes.size() - str_off)
				return out;

			const std::size_t count = static_cast<std::size_t>(sym_size / sym_entsz);
			for (std::size_t i = 1; i < count; ++i)
			{
				const std::size_t ent_off = static_cast<std::size_t>(
					sym_off + static_cast<std::uint64_t>(i) * sym_entsz
				);
				const std::uint32_t st_name  = ReadLE32(bytes, ent_off + 0u);
				const std::uint8_t  st_info  = bytes[ent_off + 4u];
				const std::uint16_t st_shndx = ReadLE16(bytes, ent_off + 6u);
				const std::uint8_t  st_bind  = static_cast<std::uint8_t>(st_info >> 4u);
				const std::uint8_t  st_type  = static_cast<std::uint8_t>(st_info & 0x0fu);
				if (st_name >= str_size)
					return out;
				if (st_name == 0u)
					continue;
				const char* start =
					reinterpret_cast<const char*>(bytes.data() + str_off + st_name);
				const std::size_t avail = static_cast<std::size_t>(str_size - st_name);
				std::size_t       len   = 0;
				while (len < avail && start[len] != '\0')
					++len;
				if (len == avail)
					return out;
				std::string sym_name(start, len);
				if (sym_name.empty())
					continue;
				if (st_shndx == kShnUndef)
				{
					if (st_type != kSttSect && st_type != kSttFile)
						out.undefined_symbols.push_back(std::move(sym_name));
				}
				else
				{
					if (st_shndx < kShnLoRes && st_shndx >= shnum)
						return out;
					if (st_bind == kStbGlobal && st_type == kSttFunc)
						out.defined_global_functions.insert(std::move(sym_name));
				}
			}
		}
		if (!found_symtab)
			return out;
		out.valid = true;
		return out;
	}

	constexpr const char* kFreestandingKernelsSource = R"rhn(
module freestanding.kernels;

export c u32 read_be32(const u8[] buf, usize off)
requires off <= buf.len && 4 <= buf.len - off
{
    return load_be32(buf, off);
}

export c u32 adler32(const u8[] data)
requires data.len <= 1_048_576
{
    u32 a = 1;
    u32 b = 0;
    for (usize i = 0; i < data.len; i += 1)
    invariant i <= data.len
    invariant a < 65521
    invariant b < 65521
    {
        a = (a + u32(data[i])) % 65521;
        b = (b + a) % 65521;
    }
    return (b << 16) | a;
}

export c u64 div_u64(u64 a, u64 b)
requires b > 0
{
    return a / b;
}

export c isize binary_search(const u8[] values, u8 needle)
requires values.len <= usize(isize.max)
ensures result >= -1
ensures result < isize(values.len)
ensures result < 0 || values[usize(result)] == needle
reads values
{
    usize first = 0;
    usize last = values.len;
    while (first < last)
    invariant first <= last && last <= values.len
    decreases last - first {
        const usize middle = first + (last - first) / 2;
        const u8 candidate = values[middle];
        if (candidate == needle) {
            return isize(middle);
        }
        if (candidate < needle) {
            first = middle + 1;
        } else {
            last = middle;
        }
    }
    return -1;
}

export c u64 ct_select_u64(secret bool cond, secret u64 a, secret u64 b) {
    return declassify(ct_select(cond, a, b));
}
)rhn";

	void VerifyFreestandingTarget(
		const std::string& target_triple,
		std::uint16_t      expected_machine,
		bool               allow_missing_llvm_target
	)
	{
		TempDirectory  temp;
		const fs::path obj_path    = temp.Path() / "kernels.o";
		const fs::path header_path = temp.Path() / "kernels.h";
		const fs::path cert_path   = temp.Path() / "kernels.rhcert";

		CompileOptions options;
		options.input_name                  = "kernels.rhn";
		options.target_triple               = target_triple;
		options.opt_level                   = OptLevel::O2;
		options.forbid_abort_alloc          = true;
		options.max_stack_bytes             = 256;
		options.proof_options.strict_kernel = true;
		options.explain_proof               = true;
		options.explain_codegen             = true;
		options.object_path                 = obj_path.string();
		options.header_path                 = header_path.string();
		options.certificate_path            = cert_path.string();
		options.link                        = false;

		CompileResult result = Compiler().Compile(kFreestandingKernelsSource, options);
		if (allow_missing_llvm_target && HasErrors(result.diagnostics))
		{
			const char* req = std::getenv("RHENIUM_REQUIRE_RISCV_TEST");
			const bool  must_not_skip = req != nullptr && std::strcmp(req, "1") == 0;
			if (!must_not_skip)
			{
				for (const Diagnostic& d: result.diagnostics)
				{
					if (d.message.find("LLVM does not support target triple") != std::string::npos)
						GTEST_SKIP() << "LLVM backend not built with target " << target_triple;
				}
			}
		}
		for (const Diagnostic& d: result.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< target_triple << ": " << d.message << " (" << d.detail << ")";
		ASSERT_TRUE(result.object_emitted) << target_triple;
		ASSERT_TRUE(result.header_emitted) << target_triple;
		ASSERT_TRUE(result.certificate_emitted) << target_triple;

		// 1. Strict ELF64 relocatable object validation & 0 undefined symbols.
		const std::vector<std::uint8_t> obj_bytes = ReadBinaryFile(obj_path);
		const ParsedElf64Object         elf       = ParseElf64Object(obj_bytes);
		ASSERT_TRUE(elf.valid) << target_triple << " emitted invalid ELF64 object";
		EXPECT_EQ(elf.e_type, 1u) << target_triple << " expected ET_REL (1)";
		EXPECT_EQ(elf.e_machine, expected_machine) << target_triple;
		EXPECT_TRUE(elf.undefined_symbols.empty())
			<< target_triple << " unexpected undefined symbol: "
			<< (elf.undefined_symbols.empty() ? std::string{} : elf.undefined_symbols.front());
		for (const char* sym: {"read_be32", "adler32", "div_u64", "binary_search", "ct_select_u64"})
			EXPECT_NE(elf.defined_global_functions.count(sym), 0u)
				<< target_triple << " missing exported STT_FUNC symbol " << sym;

		// 2. Generated C header exposes all 5 verified kernels.
		const std::string header = ReadTextFile(header_path);
		for (const char* sym: {"read_be32", "adler32", "div_u64", "binary_search", "ct_select_u64"})
			EXPECT_NE(header.find(sym), std::string::npos) << sym;

		// 3. Offline standalone `.rhcert` verification passes kernel-only (0 domain_step).
		std::string                     read_err;
		std::optional<ProofCertificate> cert = ReadProofCertificateFile(cert_path.string(), read_err);
		ASSERT_TRUE(cert.has_value()) << read_err;
		KernelVerifyOptions kopts;
		kopts.strict_kernel     = true;
		kopts.check_ir_coverage = false;
		const KernelVerifyResult kv = VerifyStandaloneCertificate(*cert, kopts);
		EXPECT_TRUE(kv.ok);
		EXPECT_GT(kv.total_obligations, 0u);
		EXPECT_EQ(kv.domain_step_present, 0u);
		EXPECT_EQ(kv.elementary_verified, kv.total_obligations);

		// 4. Explain reports confirm minimal-TCB, secret types, 0 traps, 0 object undefined symbols.
		ASSERT_TRUE(result.proof_report.has_value());
		EXPECT_TRUE(result.proof_report->proved);
		EXPECT_TRUE(result.proof_report->codegen_eligible);
		EXPECT_TRUE(result.proof_report->codegen_attempted);
		EXPECT_TRUE(result.proof_report->codegen_succeeded);
		EXPECT_TRUE(result.proof_report->kernel_verified);
		EXPECT_TRUE(result.proof_report->minimal_tcb_passed);
		EXPECT_EQ(result.proof_report->prover_trusted_steps, 0u);
		bool saw_ct_fn = false;
		for (const FunctionProofExplain& fn: result.proof_report->functions)
			if (fn.name == "ct_select_u64")
				saw_ct_fn = fn.uses_secret_types;
		EXPECT_TRUE(saw_ct_fn);

		ASSERT_TRUE(result.codegen_report.has_value());
		EXPECT_EQ(
			result.codegen_report->target_triple,
			ProbeTargetConfig(target_triple).normalized_triple
		);
		EXPECT_EQ(result.codegen_report->total_trap_calls, 0u);
		EXPECT_TRUE(result.codegen_report->ir_external_declarations.empty());
		ASSERT_TRUE(result.codegen_report->object_undefined_symbols.has_value());
		EXPECT_TRUE(result.codegen_report->object_undefined_symbols->empty());
		EXPECT_GE(result.codegen_report->total_ct_select_barriers, 1u);

		// 5. Target-specific ABI/bare-metal guarantees.
		auto find_define_line = [&](const char* sym) -> std::string
		{
			std::istringstream ss(result.llvm_ir);
			std::string        ln;
			const std::string  needle = std::string("@") + sym + "(";
			while (std::getline(ss, ln))
				if (ln.rfind("define ", 0) == 0 && ln.find(needle) != std::string::npos)
					return ln;
			return {};
		};
		if (target_triple.rfind("riscv64", 0) == 0)
		{
			const std::string read_be_def = find_define_line("read_be32");
			const std::string adler_def   = find_define_line("adler32");
			const std::string ct_def      = find_define_line("ct_select_u64");
			EXPECT_NE(read_be_def.find("signext "), std::string::npos) << read_be_def;
			EXPECT_NE(adler_def.find("signext "), std::string::npos) << adler_def;
			EXPECT_NE(ct_def.find("i1 noundef zeroext %cond"), std::string::npos) << ct_def;
		}
		if (target_triple == "x86_64-unknown-none-elf")
		{
			// Every defined function in the module must carry `noredzone`.
			std::unordered_map<std::string, bool> group_has_noredzone;
			std::istringstream                    ss(result.llvm_ir);
			std::string                           ln;
			while (std::getline(ss, ln))
			{
				if (ln.rfind("attributes #", 0) == 0)
				{
					const std::size_t eq = ln.find(" = ");
					if (eq != std::string::npos)
					{
						const std::string grp = ln.substr(11, eq - 11);
						group_has_noredzone[grp] = ln.find("noredzone") != std::string::npos;
					}
				}
			}
			std::istringstream ss2(result.llvm_ir);
			std::size_t        defined_count = 0;
			while (std::getline(ss2, ln))
			{
				if (ln.rfind("define ", 0) != 0)
					continue;
				++defined_count;
				bool has_nr = ln.find("noredzone") != std::string::npos;
				for (const auto& [grp, flag]: group_has_noredzone)
					if (flag && ln.find(grp) != std::string::npos)
						has_nr = true;
				EXPECT_TRUE(has_nr) << "missing noredzone on: " << ln;
			}
			EXPECT_GT(defined_count, 0u);
		}
	}

	TEST(FreestandingTarget, X8664BareMetalHelpersCarryNoRedZoneEvenAtO0)
	{
		for (const char* triple:
		     {"x86_64-unknown-none-elf",
		      "amd64-unknown-none-elf",
		      "x86_64h-unknown-none-elf",
		      "x86_64h-apple-none-elf",
		      "x86_64-bios-none-elf",
		      "x86_64h-bios-none-elf",
		      "x86_64-unknown-none-gnu-elf",
		      "x86_64h-unknown-none-gnu-elf"})
		{
			TempDirectory  temp;
			const fs::path obj = temp.Path() / "helpers_o0.o";

			CompileOptions options;
			options.input_name                  = "helpers_bare.rhn";
			options.target_triple               = triple;
			options.opt_level                   = OptLevel::O0;
			options.forbid_abort_alloc          = true;
			options.max_stack_bytes             = 256;
			options.proof_options.strict_kernel = true;
			options.checked_exports             = true;
			options.object_path                 = obj.string();
			options.link                        = false;

			const CompileResult result = Compiler().Compile(
				R"rhn(
export c u64 use_pext(u64 x, u64 y) {
    return pext64(x, y);
}

export c u64 use_clmul(u64 x, u64 y) {
    u64 hi = 0;
    u64 lo = clmul_u64(x, y, hi);
    return lo ^ hi;
}

export c u32 use_cpu_has() {
    if (cpu_has("avx2")) {
        return 1;
    }
    return 0;
}
)rhn",
				options
			);
			ASSERT_FALSE(HasErrors(result.diagnostics)) << triple;
			ASSERT_TRUE(result.object_emitted) << triple;

			std::unordered_map<std::string, bool> group_has_noredzone;
			{
				std::istringstream ss(result.llvm_ir);
				std::string        ln;
				while (std::getline(ss, ln))
				{
					if (ln.rfind("attributes #", 0) == 0)
					{
						const std::size_t eq = ln.find(" = ");
						if (eq != std::string::npos)
							group_has_noredzone[ln.substr(11, eq - 11)] =
								ln.find("noredzone") != std::string::npos;
					}
				}
			}
			bool saw_pext_helper  = false;
			bool saw_clmul_helper = false;
			bool saw_cpu_helper   = false;
			bool saw_checked_wrap = false;
			{
				std::istringstream ss(result.llvm_ir);
				std::string        ln;
				while (std::getline(ss, ln))
				{
					if (ln.rfind("define ", 0) != 0)
						continue;
					if (ln.find("@__rhenium_pext64(") != std::string::npos)
						saw_pext_helper = true;
					if (ln.find("@__rhenium_clmul64(") != std::string::npos)
						saw_clmul_helper = true;
					if (ln.find("@__rhenium_cpu_features(") != std::string::npos)
						saw_cpu_helper = true;
					if (ln.find("@use_pext_checked(") != std::string::npos)
						saw_checked_wrap = true;
					bool has_nr = ln.find("noredzone") != std::string::npos;
					for (const auto& [grp, flag]: group_has_noredzone)
						if (flag && ln.find(grp) != std::string::npos)
							has_nr = true;
					EXPECT_TRUE(has_nr) << triple << " missing noredzone on: " << ln;
				}
			}
			EXPECT_TRUE(saw_pext_helper) << triple;
			EXPECT_TRUE(saw_clmul_helper) << triple;
			EXPECT_TRUE(saw_cpu_helper) << triple;
			EXPECT_TRUE(saw_checked_wrap) << triple;

			if (std::system("command -v llvm-objdump >/dev/null 2>&1") == 0)
			{
				const std::string cmd = "llvm-objdump -d '" + obj.string() + "'";
				FILE*             p   = popen(cmd.c_str(), "r");
				ASSERT_NE(p, nullptr);
				std::string disasm;
				char        buf[1024];
				while (const std::size_t n = std::fread(buf, 1, sizeof(buf), p))
					disasm.append(buf, n);
				ASSERT_EQ(pclose(p), 0);
				std::istringstream ds(disasm);
				std::string        dl;
				while (std::getline(ds, dl))
				{
					const std::size_t rsp_pos = dl.find("(%rsp)");
					if (rsp_pos != std::string::npos && rsp_pos > 0)
					{
						std::size_t k = rsp_pos;
						while (k > 0
						       && (std::isxdigit(static_cast<unsigned char>(dl[k - 1]))
						           || dl[k - 1] == 'x' || dl[k - 1] == 'X'))
							--k;
						EXPECT_FALSE(k > 0 && dl[k - 1] == '-')
							<< triple << " red-zone stack access: " << dl;
					}
				}
			}
		}
	}

	TEST(FreestandingTarget, MinGWAndWindowsTriplesNormalizeToCoffAndWin64Abi)
	{
		TempDirectory temp;
		for (const char* triple:
		     {"x86_64-w64-mingw32", "x86_64-windows-msvc", "x86_64-w64-windows-gnu"})
		{
			const fs::path obj = temp.Path() / (std::string(triple) + ".o");
			CompileOptions opts;
			opts.input_name      = "win_abi.rhn";
			opts.target_triple   = triple;
			opts.opt_level       = OptLevel::O2;
			opts.object_path     = obj.string();
			opts.explain_codegen = true;
			opts.link            = false;
			const CompileResult res =
				Compiler().Compile("export c u64 id64(u64 x) { return x; }\n", opts);
			ASSERT_FALSE(HasErrors(res.diagnostics)) << triple;
			ASSERT_TRUE(res.object_emitted) << triple;
			ASSERT_TRUE(res.codegen_report.has_value()) << triple;
			EXPECT_EQ(res.codegen_report->target_abi, "win64") << triple;
			const std::vector<std::uint8_t> bytes = ReadBinaryFile(obj);
			ASSERT_GE(bytes.size(), 4u) << triple;
			// PE/COFF AMD64 machine magic (little-endian 0x8664), NOT ELF (`\x7fELF`).
			EXPECT_EQ(bytes[0], 0x64u) << triple;
			EXPECT_EQ(bytes[1], 0x86u) << triple;
		}

		// Explicit Windows ELF and Mach-O targets use the Win64 calling convention, and
		// their `.rhi` interfaces MUST NOT be accepted by COFF Windows consumers (including
		// combined `-msvcelf` suffix spelling).
		for (const char* triple:
		     {"x86_64-pc-windows-msvc-elf",
		      "x86_64-pc-windows-msvcelf",
		      "x86_64-w64-windows-gnu-elf",
		      "x86_64-unknown-windows-elf"})
		{
			const fs::path obj = temp.Path() / (std::string(triple) + ".o");
			CompileOptions opts;
			opts.input_name      = "win_elf_abi.rhn";
			opts.target_triple   = triple;
			opts.opt_level       = OptLevel::O2;
			opts.object_path     = obj.string();
			opts.explain_codegen = true;
			opts.link            = false;
			const CompileResult res =
				Compiler().Compile("export c u64 id64(u64 x) { return x; }\n", opts);
			ASSERT_FALSE(HasErrors(res.diagnostics)) << triple;
			ASSERT_TRUE(res.object_emitted) << triple;
			ASSERT_TRUE(res.codegen_report.has_value()) << triple;
			EXPECT_EQ(res.codegen_report->target_abi, "win64") << triple;
			const std::vector<std::uint8_t> bytes = ReadBinaryFile(obj);
			ASSERT_GE(bytes.size(), 4u) << triple;
			EXPECT_EQ(bytes[0], 0x7fu) << triple;
			EXPECT_EQ(bytes[1], 'E') << triple;
			EXPECT_EQ(bytes[2], 'L') << triple;
			EXPECT_EQ(bytes[3], 'F') << triple;
		}
		{
			const fs::path obj = temp.Path() / "win_macho.o";
			CompileOptions opts;
			opts.input_name      = "win_macho.rhn";
			opts.target_triple   = "x86_64-pc-windows-msvc-macho";
			opts.opt_level       = OptLevel::O2;
			opts.object_path     = obj.string();
			opts.explain_codegen = true;
			opts.link            = false;
			const CompileResult res =
				Compiler().Compile("export c u64 id64(u64 x) { return x; }\n", opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			ASSERT_TRUE(res.object_emitted);
			ASSERT_TRUE(res.codegen_report.has_value());
			EXPECT_EQ(res.codegen_report->target_abi, "win64");
		}
		for (const char* elf_prod:
		     {"x86_64-pc-windows-msvc-elf",
		      "x86_64-pc-windows-msvcelf",
		      "x86_64-pc-windows-elf-msvc"})
		{
			const fs::path win_elf_src = temp.Path() / "winelflib.rhn";
			const fs::path win_elf_rhi = temp.Path() / "winelflib.rhi";
			const fs::path win_use_src = temp.Path() / "winuse.rhn";
			{
				std::ofstream f(win_elf_src, std::ios::binary);
				f << "module winelflib;\npub u32 f(u32 x) requires x < 10 { return x + 1; }\n";
			}
			{
				std::ofstream f(win_use_src, std::ios::binary);
				f << "module winuse;\nimport winelflib;\npub u32 g() { return winelflib.f(1); }\n";
			}
			{
				std::istringstream in;
				std::ostringstream out, err;
				ASSERT_EQ(
					RunCompilerCLI(
						{std::string("--target=") + elf_prod,
						 "--emit-interface=" + win_elf_rhi.string(),
						 "--emit-obj=" + (temp.Path() / "winelflib.o").string(),
						 win_elf_src.string()},
						in, out, err
					),
					0
				) << elf_prod << ": " << err.str();
			}
			// Matching ELF consumer succeeds; COFF Windows consumer MUST reject.
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", std::string("--target=") + elf_prod,
						 "-I", temp.Path().string(), win_use_src.string()},
						in, out, err
					),
					0
				) << elf_prod << ": " << err.str();
			}
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--target=x86_64-pc-windows-msvc",
						 "-I", temp.Path().string(), win_use_src.string()},
						in, out, err
					),
					1
				) << elf_prod;
				EXPECT_NE(err.str().find("target mismatch"), std::string::npos) << err.str();
			}
		}

		// Calling-convention & OS separation: `x86_64-pc-unknown-cygnus-elf` (sysv64) MUST NOT
		// mix with `x86_64-pc-windows-cygnus-elf` (win64), and `arm64-apple-xros1.0` (Mach-O)
		// MUST NOT mix with `aarch64-unknown-unknown` (ELF).
		{
			const fs::path cyg_src = temp.Path() / "cyglib.rhn";
			const fs::path cyg_rhi = temp.Path() / "cyglib.rhi";
			const fs::path cyg_use = temp.Path() / "cyguse.rhn";
			{
				std::ofstream f(cyg_src, std::ios::binary);
				f << "module cyglib;\npub u64 f(u64 x) { return x; }\n";
			}
			{
				std::ofstream f(cyg_use, std::ios::binary);
				f << "module cyguse;\nimport cyglib;\npub u64 g() { return cyglib.f(42); }\n";
			}
			// Non-Windows `unknown-cygnus-elf` reports `sysv64` (NOT `win64`).
			CompileOptions cyg_opts;
			cyg_opts.input_name      = "cyglib.rhn";
			cyg_opts.target_triple   = "x86_64-pc-unknown-cygnus-elf";
			cyg_opts.interface_path  = cyg_rhi.string();
			cyg_opts.object_path     = (temp.Path() / "cyglib.o").string();
			cyg_opts.explain_codegen = true;
			cyg_opts.link            = false;
			const CompileResult cyg_res = Compiler().Compile(
				"module cyglib;\npub u64 f(u64 x) { return x; }\n", cyg_opts
			);
			ASSERT_FALSE(HasErrors(cyg_res.diagnostics));
			ASSERT_TRUE(cyg_res.codegen_report.has_value());
			EXPECT_EQ(cyg_res.codegen_report->target_abi, "sysv64");
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--target=x86_64-pc-windows-cygnus-elf",
						 "-I", temp.Path().string(), cyg_use.string()},
						in, out, err
					),
					1
				);
				EXPECT_NE(err.str().find("target mismatch"), std::string::npos) << err.str();
			}
			// `unknown-cygwin-elf` normalizes to `windows-cygnus-elf` (win64) -> MUST reject `unknown-cygnus-elf` (sysv64).
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--target=x86_64-pc-unknown-cygwin-elf",
						 "-I", temp.Path().string(), cyg_use.string()},
						in, out, err
					),
					1
				);
				EXPECT_NE(err.str().find("target mismatch"), std::string::npos) << err.str();
			}
			// Default-host `.rhi` (when `--target` is omitted) MUST record host target and
			// reject cross-ABI import by `x86_64-pc-windows-elf`.
			{
				const fs::path host_rhi = temp.Path() / "hostlib.rhi";
				const fs::path host_use = temp.Path() / "hostuse.rhn";
				{
					std::ofstream f(host_use, std::ios::binary);
					f << "module hostuse;\nimport hostlib;\npub u64 g() { return hostlib.f(42); }\n";
				}
				CompileOptions ho;
				ho.input_name     = "hostlib.rhn";
				ho.check_only     = true;
				ho.interface_path = host_rhi.string();
				ho.link           = false;
				const CompileResult hr =
					Compiler().Compile("module hostlib;\npub u64 f(u64 x) { return x; }\n", ho);
				ASSERT_FALSE(HasErrors(hr.diagnostics));
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--target=x86_64-pc-windows-elf",
						 "-I", temp.Path().string(), host_use.string()},
						in, out, err
					),
					1
				);
				EXPECT_NE(err.str().find("target mismatch"), std::string::npos) << err.str();
			}

			// `arm64-apple-xros1.0` (Mach-O) vs `aarch64-unknown-unknown` (ELF) MUST reject.
			const fs::path xr_rhi = temp.Path() / "xrlib.rhi";
			const fs::path xr_use = temp.Path() / "xruse.rhn";
			{
				std::ofstream f(xr_use, std::ios::binary);
				f << "module xruse;\nimport xrlib;\npub u64 g() { return xrlib.f(1); }\n";
			}
			CompileOptions xr_opts;
			xr_opts.input_name     = "xrlib.rhn";
			xr_opts.target_triple  = "arm64-apple-xros1.0";
			xr_opts.interface_path = xr_rhi.string();
			xr_opts.object_path    = (temp.Path() / "xrlib.o").string();
			xr_opts.link           = false;
			const CompileResult xr_res = Compiler().Compile(
				"module xrlib;\npub u64 f(u64 x) { return x; }\n", xr_opts
			);
			ASSERT_FALSE(HasErrors(xr_res.diagnostics));
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--target=aarch64-unknown-unknown",
						 "-I", temp.Path().string(), xr_use.string()},
						in, out, err
					),
					1
				);
				EXPECT_NE(err.str().find("target mismatch"), std::string::npos) << err.str();
			}
		}
	}

	TEST(FreestandingTarget, RiscV64AbiSelectionMatchesClangAndLinksCleanly)
	{
		const char* req           = std::getenv("RHENIUM_REQUIRE_RISCV_TEST");
		const bool  must_not_skip = req != nullptr && std::strcmp(req, "1") == 0;

		TempDirectory     temp;
		const std::string src = "export c u64 add64(u64 a, u64 b) { wrapping { return a + b; } }\n";

		struct Case
		{
			const char*   triple;
			const char*   cpu;
			const char*   features;
			std::uint32_t expected_eflags;
			const char*   expected_abi;
		};
		const Case cases[] = {
			{"riscv64-unknown-elf", "generic", "", 0x1u, "lp64"},
			{"riscv64-unknown-elf", "generic-rv64", "", 0x0u, "lp64"},
			{"riscv64-unknown-elf", "sifive-u74", "", 0x5u, "lp64d"},
			{"riscv64-unknown-elf", "sifive-s54", "", 0x5u, "lp64d"},
			{"riscv64-unknown-elf", "sifive-s76", "", 0x5u, "lp64d"},
			{"riscv64-unknown-elf", "generic-rv64", "+v", 0x4u, "lp64d"},
			{"riscv64-unknown-elf", "generic-rv64", "+zfh", 0x2u, "lp64f"},
			{"riscv64-unknown-linux-gnu", "generic", "", 0x5u, "lp64d"},
			{"riscv64-unknown-linux-gnu", "generic-rv64", "", 0x0u, "lp64"},
			{"riscv64-unknown-linux-gnu", "sifive-u74", "-d", 0x3u, "lp64f"},
			{"riscv64-unknown-linux-gnu", "rocket-rv64", "", 0x0u, "lp64"},
			{"riscv64-unknown-unknown", "generic", "", 0x1u, "lp64"},
			{"riscv64-unknown-fuchsia", "generic", "", 0x5u, "lp64d"},
			{"riscv64-unknown-rtems", "generic", "", 0x5u, "lp64d"},
			{"riscv64-unknown-haiku", "generic", "", 0x5u, "lp64d"},
			{"riscv64-unknown-gnu", "generic", "", 0x5u, "lp64d"},
			{"riscv64", "generic", "", 0x1u, "lp64"},
			{"riscv64-unknown", "generic", "", 0x1u, "lp64"},
			{"riscv64-wrs-vxworks", "generic", "", 0x1u, "lp64"},
			{"riscv64-bios-none-elf", "generic", "", 0x1u, "lp64"},
			{"riscv64-unknown-none-gnu-elf", "generic", "", 0x1u, "lp64"},
			{"riscv64-unknown-solaris", "generic", "", 0x5u, "lp64d"},
			{"riscv64-unknown-windows", "generic", "", 0x5u, "lp64d"},
			{"riscv64-unknown-darwin", "generic", "", 0x5u, "lp64d"},
			{"riscv64-unknown-linux-gnu", "generic", "+bogus_ignored_feat", 0x5u, "lp64d"},
		};

		for (std::size_t ci = 0; ci < sizeof(cases) / sizeof(cases[0]); ++ci)
		{
			const Case&    c   = cases[ci];
			const fs::path obj = temp.Path() / ("rv_case_" + std::to_string(ci) + ".o");
			CompileOptions opts;
			opts.input_name      = "rv_abi.rhn";
			opts.target_triple   = c.triple;
			opts.cpu             = c.cpu;
			opts.features        = c.features;
			opts.opt_level       = OptLevel::O2;
			opts.object_path     = obj.string();
			opts.explain_codegen = true;
			opts.link            = false;
			const CompileResult res = Compiler().Compile(src, opts);
			if (!must_not_skip && HasErrors(res.diagnostics))
			{
				for (const Diagnostic& d: res.diagnostics)
					if (d.message.find("LLVM does not support target triple") != std::string::npos)
						GTEST_SKIP() << "LLVM backend not built with RISC-V target";
			}
			ASSERT_FALSE(HasErrors(res.diagnostics)) << c.triple << " cpu=" << c.cpu;
			ASSERT_TRUE(res.object_emitted);
			ASSERT_TRUE(res.codegen_report.has_value());
			EXPECT_EQ(res.codegen_report->target_abi, c.expected_abi)
				<< c.triple << " cpu=" << c.cpu << " mattr=" << c.features;
			const std::vector<std::uint8_t> bytes = ReadBinaryFile(obj);
			ASSERT_GE(bytes.size(), 64u);
			const std::uint32_t eflags = ReadLE32(bytes, 48u);
			EXPECT_EQ(eflags, c.expected_eflags)
				<< c.triple << " cpu=" << c.cpu << " mattr=" << c.features;
		}

		// Verify `.rhi` interface compatibility catches ALL RV64 FP ABI mismatches
		// (both bare-triple `rhenium-c-import` interfaces and Rhenium-emitted `.rhi` files).
		{
			const fs::path bare_rhi = temp.Path() / "rvbare.rhi";
			const fs::path use_bare = temp.Path() / "use_rvbare.rhn";
			{
				const std::string lib_code =
					"module rvbare;\npub u32 f(u32 x) requires x < 10 { return x + 1; }\n";
				ParseResult parsed = Parser(lib_code).ParseModule();
				ASSERT_TRUE(parsed.module != nullptr);
				InterfaceMetadata meta;
				meta.target_triple = "riscv64-unknown-elf";
				const InterfaceEmitResult emitted =
					SerializeModuleInterface(*parsed.module, {}, meta);
				ASSERT_TRUE(emitted.error.empty());
				std::string werr;
				ASSERT_TRUE(WriteModuleInterfaceFile(bare_rhi.string(), emitted.bytes, werr));
			}
			{
				std::ofstream f(use_bare, std::ios::binary);
				f << "module use_rvbare;\nimport rvbare;\npub u32 g() { return rvbare.f(1); }\n";
			}
			for (const std::pair<const char*, const char*>& bad:
			     {std::pair{"generic-rv64", "+v"},
			      std::pair{"generic-rv64", "+zfh"},
			      std::pair{"sifive-s54", ""},
			      std::pair{"sifive-s76", ""}})
			{
				std::istringstream       in;
				std::ostringstream       out, err;
				std::vector<std::string> args = {
					"--check",
					"--target=riscv64-unknown-elf",
					std::string("--mcpu=") + bad.first,
					"-I",
					temp.Path().string(),
					use_bare.string(),
				};
				if (bad.second[0] != '\0')
					args.insert(args.begin() + 3, std::string("--mattr=") + bad.second);
				EXPECT_EQ(RunCompilerCLI(args, in, out, err), 1)
					<< bad.first << " " << bad.second;
				EXPECT_NE(err.str().find("target ABI"), std::string::npos)
					<< err.str();
			}

			// Ordinary Rhenium-emitted `.rhi` (`lp64` producer vs `lp64d` consumer) MUST fail.
			const fs::path rhn_prod = temp.Path() / "rvprod.rhn";
			const fs::path rhn_rhi  = temp.Path() / "rvprod.rhi";
			const fs::path rhn_cons = temp.Path() / "rvcons.rhn";
			{
				std::ofstream f(rhn_prod, std::ios::binary);
				f << "module rvprod;\npub u32 f(u32 x) requires x < 10 { return x + 1; }\n";
			}
			{
				std::ofstream f(rhn_cons, std::ios::binary);
				f << "module rvcons;\nimport rvprod;\npub u32 g() { return rvprod.f(2); }\n";
			}
			{
				std::istringstream in;
				std::ostringstream out, err;
				ASSERT_EQ(
					RunCompilerCLI(
						{"--target=riscv64-unknown-linux-gnu", "--mcpu=generic-rv64",
						 "--emit-interface=" + rhn_rhi.string(),
						 "--emit-obj=" + (temp.Path() / "rvprod.o").string(), rhn_prod.string()},
						in, out, err
					),
					0
				) << err.str();
			}
			// Consumer with matching `lp64` succeeds; consumer with default `lp64d` or `sifive-u74 -d` fails.
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--target=riscv64-unknown-linux-gnu", "--mcpu=generic-rv64",
						 "-I", temp.Path().string(), rhn_cons.string()},
						in, out, err
					),
					0
				) << err.str();
			}
			for (const std::vector<std::string>& bad_args:
			     {std::vector<std::string>{
					  "--check", "--target=riscv64-unknown-linux-gnu",
					  "-I", temp.Path().string(), rhn_cons.string()},
			      std::vector<std::string>{
					  "--check", "--target=riscv64-unknown-linux-gnu",
					  "--mcpu=sifive-u74", "--mattr=-d",
					  "-I", temp.Path().string(), rhn_cons.string()}})
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(RunCompilerCLI(bad_args, in, out, err), 1);
				EXPECT_NE(err.str().find("target ABI"), std::string::npos)
					<< err.str();
			}

			// Active `--target` MUST reject `;abi=...` metadata injection (cannot bypass ABI check).
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--target=riscv64-unknown-linux-gnu;abi=lp64",
						 "-I", temp.Path().string(), rhn_cons.string()},
						in, out, err
					),
					1
				);
				EXPECT_NE(err.str().find("invalid metadata delimiter"), std::string::npos)
					<< err.str();
			}
		}

		// Invalid/32-bit CPUs and fatal subtarget flags MUST return structured errors in BOTH
		// check-only and codegen modes without ever terminating an embedding process.
		{
			struct BadCpuFeat
			{
				const char* triple;
				const char* cpu;
				const char* features;
			};
			for (const BadCpuFeat& c:
			     std::initializer_list<BadCpuFeat>{
					 {"riscv64-unknown-elf", "generic-rv32", ""},
					 {"riscv64-unknown-elf", "sifive-e31", ""},
					 {"riscv64-unknown-elf", "rocket", ""},
					 {"riscv64-unknown-elf", "bogus_rv_cpu", ""},
					 {"riscv64-unknown-elf", "generic", "-64bit"},
					 {"riscv64-unknown-elf", "generic", "+32bit"},
					 {"riscv64-unknown-elf", "generic", "+zcf"},
					 {"riscv64-unknown-elf", "generic", "+zvl128b"},
					 {"riscv64-unknown-elf", "sifive-u74", "+zvl128b"},
					 {"riscv64-unknown-elf", "generic", "+v,-zve32x,+zvl128b"},
					 {"riscv64-unknown-elf", "generic", "+zvebogus,+zvl128b"},
					 {"riscv64-unknown-elf", "generic", "+f,+zfinx"},
					 {"riscv64-unknown-elf", "generic", "+zfinx,+zvfh"},
					 {"riscv64-unknown-elf", "generic", "+zfinx,+xtheadvdot"},
					 {"riscv64-unknown-elf", "generic", "+v,-zve32x"},
					 {"riscv64-unknown-elf", "generic", "+v,-zicsr"},
					 {"riscv64-unknown-elf", "generic", "+zvl32b,+zvkt"},
					 {"riscv64-unknown-elf", "generic", "+zcd,+zcmp,-c"},
					 {"riscv64-unknown-elf", "generic", "+zce,-zce,+zcd"},
					 {"riscv64-unknown-elf", "generic", "v,+zvl128b"},
					 {"riscv64-unknown-elf", "sifive-x280", "-zve32x"},
					 {"riscv64-unknown-elf", "sifive-x280", "-zicsr"},
					 {"riscv64-unknown-elf", "sifive-s51", "+d,+zcmp"},
					 {"riscv64-unknown-elf", "sifive-u74", "+zfinx"},
					 {"riscv64-unknown-elf", "generic", "+zcmp,+d,+c"},
					 {"riscv64-unknown-elf", "generic", "+zcmp,+experimental-xqccmp"},
					 {"riscv64-unknown-elf", "generic", "+zce,+experimental-xqccmp"},
					 {"riscv64-unknown-elf", "sifive-u74", "-zca,+zcmp"},
					 {"riscv64-unknown-elf", "generic", "+c,+d,-zca,+zcmp"},
					 {"riscv64-unknown-elf", "sifive-u74", "+zcmp"},
					 {"x86_64-unknown-none-elf", "i686", ""},
					 {"x86_64-unknown-none-elf", "pentium4", ""},
					 {"x86_64-unknown-none-elf", "bogus_x86_cpu", ""},
					 {"x86_64-unknown-none-elf", "generic", "-64bit"},
					 {"x86_64-unknown-none-elf", "generic", "64bit"},
					 {"x86_64-unknown-none-elf", "generic", "-64bit-mode"},
					 {"x86_64-unknown-none-elf", "generic", "64bit-mode"},
					 {"x86_64-unknown-none-elf", "generic", "+32bit-mode"},
					 {"x86_64-unknown-none-elf", "generic", "+16bit-mode"},
					 {"x86_64-unknown-linux-gnu", "generic", "-sse"},
					 {"x86_64-unknown-linux-gnu", "generic", "-sse2"},
					 {"x86_64-unknown-linux-gnu", "generic", "-sse,+sse"},
					 {"x86_64-unknown-linux-gnu", "generic", "-sse2,-x87"},
					 {"aarch64-unknown-linux-gnu", "generic", "+call-saved-x8"},
					 {"aarch64-unknown-linux-gnu", "generic", "+reserve-x18"},
					 {"aarch64-unknown-linux-gnu", "generic", "+reserve-lr-for-ra"},
					 {"riscv64-unknown-elf", "generic", "+reserve-x10"},
					 {"riscv64-unknown-elf", "generic", "+reserve-x11"},
				 })
			{
				for (bool check_only: {true, false})
				{
					CompileOptions bad_opts;
					bad_opts.input_name    = "bad_cpu.rhn";
					bad_opts.target_triple = c.triple;
					bad_opts.cpu           = c.cpu;
					bad_opts.features      = c.features;
					bad_opts.check_only    = check_only;
					bad_opts.link          = false;
					const CompileResult res = Compiler().Compile(src, bad_opts);
					EXPECT_TRUE(HasErrors(res.diagnostics))
						<< c.triple << " cpu=" << c.cpu << " feat=" << c.features
						<< " check=" << check_only;
					EXPECT_FALSE(res.object_emitted);
				}
			}
		}

		// Cross-language relocatable link regression with Clang + ld.lld across bare-metal,
		// explicit `generic-rv64`, and hosted RV64 OS targets when host clang supports RV64.
		if (std::system("command -v clang >/dev/null 2>&1 && command -v ld.lld >/dev/null 2>&1")
		    == 0)
		{
			const fs::path c_src = temp.Path() / "c_stub.c";
			{
				std::ofstream f(c_src, std::ios::binary);
				f << "unsigned long c_helper(unsigned long x) { return x + 1; }\n";
			}
			struct RvLinkCheck
			{
				const char* triple;
				const char* mcpu;
			};
			for (const RvLinkCheck& lc:
			     std::initializer_list<RvLinkCheck>{
					 {"riscv64-unknown-elf", ""},
					 {"riscv64-none-gnu-elf", ""},
					 {"riscv64-unknown-none-gnu-elf", ""},
					 {"riscv64-unknown-linux-gnu", "generic-rv64"},
					 {"riscv64-unknown-linux-gnu", ""},
					 {"riscv64-unknown-solaris", ""},
					 {"riscv64-unknown-darwin", ""},
					 {"riscv64-wrs-vxworks", ""},
				 })
			{
				const std::string tag      = std::string(lc.triple) + "_" + lc.mcpu;
				const fs::path    c_obj    = temp.Path() / ("c_" + tag + ".o");
				const fs::path    rhn_obj  = temp.Path() / ("r_" + tag + ".o");
				const fs::path    linked_o = temp.Path() / ("l_" + tag + ".o");
				const std::string cc_cmd =
					"clang --target=" + std::string(lc.triple)
					+ (lc.mcpu[0] != '\0' ? (std::string(" -mcpu=") + lc.mcpu) : std::string())
					+ " -O2 -c '" + c_src.string() + "' -o '" + c_obj.string() + "' 2>/dev/null";
				if (std::system(cc_cmd.c_str()) != 0)
					continue;
				CompileOptions rhn_opts;
				rhn_opts.input_name    = "rv_link.rhn";
				rhn_opts.target_triple = lc.triple;
				if (lc.mcpu[0] != '\0')
					rhn_opts.cpu = lc.mcpu;
				rhn_opts.opt_level   = OptLevel::O2;
				rhn_opts.object_path = rhn_obj.string();
				rhn_opts.link        = false;
				const CompileResult rhn_res = Compiler().Compile(src, rhn_opts);
				ASSERT_FALSE(HasErrors(rhn_res.diagnostics)) << tag;
				ASSERT_TRUE(rhn_res.object_emitted) << tag;
				const std::string ld_cmd =
					"ld.lld -r '" + rhn_obj.string() + "' '" + c_obj.string() + "' -o '"
					+ linked_o.string() + "' 2>/dev/null";
				EXPECT_EQ(std::system(ld_cmd.c_str()), 0)
					<< "ld.lld rejected RV64 ABI match for " << tag;
			}
		}
	}

	TEST(FreestandingTarget, AArch64NoneElfEmitsZeroRuntimeObjectAndMinimalTcbCert)
	{
		constexpr std::uint16_t kEmAArch64 = 183u;
		VerifyFreestandingTarget("aarch64-none-elf", kEmAArch64, false);
	}

	TEST(FreestandingTarget, RiscV64UnknownElfEmitsZeroRuntimeObjectAndMinimalTcbCert)
	{
		constexpr std::uint16_t kEmRiscV = 243u;
		VerifyFreestandingTarget("riscv64-unknown-elf", kEmRiscV, true);
	}

	TEST(FreestandingTarget, RiscV64CheckedExportWrapperEmitsSignextI32Return)
	{
		CompileOptions options;
		options.input_name      = "rv64_checked.rhn";
		options.target_triple   = "riscv64-unknown-elf";
		options.checked_exports = true;
		options.link            = false;
		const CompileResult result = Compiler().Compile(
			"export c u32 inc(u32 x) requires x < 100 { return x + 1; }\n",
			options
		);
		const char* req = std::getenv("RHENIUM_REQUIRE_RISCV_TEST");
		const bool  must_not_skip = req != nullptr && std::strcmp(req, "1") == 0;
		if (!must_not_skip && HasErrors(result.diagnostics))
		{
			for (const Diagnostic& d: result.diagnostics)
				if (d.message.find("LLVM does not support target triple") != std::string::npos)
					GTEST_SKIP() << "LLVM backend not built with target riscv64-unknown-elf";
		}
		ASSERT_FALSE(HasErrors(result.diagnostics));
		std::istringstream ss(result.llvm_ir);
		std::string        ln;
		std::string        wrapper_def;
		while (std::getline(ss, ln))
			if (ln.rfind("define ", 0) == 0 && ln.find("@inc_checked(") != std::string::npos)
				wrapper_def = ln;
		EXPECT_NE(wrapper_def.find("signext "), std::string::npos) << wrapper_def;
	}

	TEST(FreestandingTarget, X8664UnknownNoneElfEmitsZeroRuntimeObjectAndNoRedZone)
	{
		constexpr std::uint16_t kEmX8664 = 62u;
		VerifyFreestandingTarget("x86_64-unknown-none-elf", kEmX8664, false);
	}

	TEST(FreestandingTarget, Rejects32BitTargetsFailClosedInCheckAndEmitObj)
	{
		TempDirectory temp;
		for (const char* triple:
		     {"thumbv7em-none-eabi",
		      "i686-unknown-none-elf",
		      "i786-unknown-none-elf",
		      "riscv32-unknown-elf",
		      "arm64_32-apple-watchos",
		      "aarch64-unknown-linux-gnu_ilp32",
		      "x86_64-unknown-nacl",
		      "x86_64-unknown-linux-gnux32-gnu",
		      "armebv7a-none-eabi",
		      "mipsr6-unknown-linux-gnu",
		      "mipsr6el-unknown-linux-gnu",
		      "mipsallegrex-unknown-elf",
		      "ppcle-unknown-linux-gnu",
		      "powerpcspe-unknown-linux-gnu",
		      "X86_64-i386-linux-gnu",
		      "RISCV64-riscv32-unknown-elf",
		      "Arm64-thumbv7em-none-eabi",
		      "x86_64-pc-windows-msvc-ELF",
		      "riscv64be-unknown-elf",
		      "x86_64-unknown-linux-gnu-wasm",
		      "x86_64-pc-windows-msvc-xcoff",
		      "riscv64-unknown-linux-gnu-macho",
		      "x86_64-unknown-linux-coff",
		      "x86_64-linux-windows-gnu-elf",
		      "x86_64-elf-windows-msvc"})
		{
			// Public `ProbeTargetConfig` MUST reject unsupported targets cleanly without crashing.
			const TargetProbeResult direct_probe = ProbeTargetConfig(triple);
			EXPECT_FALSE(direct_probe.error.empty()) << triple;
			EXPECT_TRUE(direct_probe.target_abi.empty()) << triple;

			for (bool check_only: {true, false})
			{
				const fs::path rhi  = temp.Path() / "rejected.rhi";
				const fs::path cert = temp.Path() / "rejected.rhcert";
				std::error_code ec;
				fs::remove(rhi, ec);
				fs::remove(cert, ec);

				CompileOptions options;
				options.input_name       = "narrow.rhn";
				options.target_triple    = triple;
				options.check_only       = check_only;
				options.interface_path   = check_only ? std::nullopt : std::optional<std::string>(rhi.string());
				options.certificate_path = check_only ? std::nullopt : std::optional<std::string>(cert.string());
				options.link             = false;

				const CompileResult result = Compiler().Compile(
					"export c u32 add1(u32 x) requires x < 100 { return x + 1; }\n",
					options
				);
				EXPECT_TRUE(HasErrors(result.diagnostics)) << triple << " check=" << check_only;
				EXPECT_FALSE(result.object_emitted);
				EXPECT_FALSE(fs::exists(rhi)) << triple;
				EXPECT_FALSE(fs::exists(cert)) << triple;
				bool has_target_diag = false;
				for (const Diagnostic& d: result.diagnostics)
					if (d.message.find("64-bit") != std::string::npos
					    || d.message.find("unsupported object format") != std::string::npos)
						has_target_diag = true;
				EXPECT_TRUE(has_target_diag) << triple << " check=" << check_only;
			}
		}
	}

	TEST(FreestandingTarget, TripleNormalizationDistinguishesBareMetalAndNoneVendorLinux)
	{
		TempDirectory  temp;
		const fs::path lib_src = temp.Path() / "libmod.rhn";
		const fs::path lib_rhi = temp.Path() / "libmod.rhi";
		const fs::path use_src = temp.Path() / "usemod.rhn";
		{
			std::ofstream f(lib_src, std::ios::binary);
			f << "module libmod;\npub u32 f(u32 x) requires x < 10 { return x + 1; }\n";
		}
		{
			std::ofstream f(use_src, std::ios::binary);
			f << "module usemod;\nimport libmod;\npub u32 g() { return libmod.f(3); }\n";
		}

		// Emit `.rhi` stamped for `aarch64-none-linux-gnu` (vendor=`none`, OS=`linux`),
		// matching how `rhenium-c-import` stamps target-specific interfaces.
		{
			const std::string lib_code =
				"module libmod;\npub u32 f(u32 x) requires x < 10 { return x + 1; }\n";
			ParseResult parsed = Parser(lib_code).ParseModule();
			ASSERT_TRUE(parsed.module != nullptr);
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			InterfaceMetadata meta;
			meta.target_triple = "aarch64-none-linux-gnu";
			const InterfaceEmitResult emitted = SerializeModuleInterface(*parsed.module, {}, meta);
			ASSERT_TRUE(emitted.error.empty()) << emitted.error;
			std::string write_err;
			ASSERT_TRUE(WriteModuleInterfaceFile(lib_rhi.string(), emitted.bytes, write_err))
				<< write_err;
		}

		// Importing under `aarch64-unknown-linux-gnu` MUST succeed (same arch/os/abi).
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--check", "--target=aarch64-unknown-linux-gnu",
					 "-I", temp.Path().string(), use_src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
		}

		// Importing under freestanding `aarch64-none-elf` MUST fail (linux != bare-metal none).
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--check", "--target=aarch64-none-elf",
					 "-I", temp.Path().string(), use_src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_NE(err.str().find("target mismatch"), std::string::npos) << err.str();
		}
	}

	TEST(FreestandingTarget, EnforcesMaxStackBytesAndNoAbortAllocNegatively)
	{
		TempDirectory  temp;
		const fs::path big_stack_src = temp.Path() / "big_stack.rhn";
		const fs::path abort_src     = temp.Path() / "abort_alloc.rhn";
		const fs::path out_obj       = temp.Path() / "out.o";
		{
			std::ofstream f(big_stack_src, std::ios::binary);
			f << R"rhn(
export c u8 heavy_frame(u8 seed) {
    u8[512] scratch;
    scratch[0] = seed;
    return scratch[0];
}
)rhn";
		}
		{
			std::ofstream f(abort_src, std::ios::binary);
			f << R"rhn(
export c u8 heap_abort(usize n)
requires n > 0 && n <= 128
{
    u8[n] buf;
    buf[0] = 7;
    return buf[0];
}
)rhn";
		}

		// Negative 1: local 512-byte stack array exceeds `--max-stack-bytes=256`.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"-O2", "--target=aarch64-none-elf", "--no-abort-alloc",
					 "--max-stack-bytes=256", "--minimal-tcb", "--emit-obj=" + out_obj.string(),
					 big_stack_src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_NE(err.str().find("--max-stack-bytes=256"), std::string::npos) << err.str();
			EXPECT_FALSE(fs::exists(out_obj));
		}

		// Negative 2: bare infallible runtime array rejected under `--no-abort-alloc`.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"-O2", "--target=aarch64-none-elf", "--no-abort-alloc",
					 "--max-stack-bytes=256", "--minimal-tcb", "--emit-obj=" + out_obj.string(),
					 abort_src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_NE(err.str().find("--no-abort-alloc"), std::string::npos) << err.str();
			EXPECT_FALSE(fs::exists(out_obj));
		}
	}

	TEST(FreestandingTarget, RejectsFeatureDependentFpAbiMismatchesAndAmbiguousTriples)
	{
		TempDirectory temp;

		// 1. x86-64 and AArch64 feature-dependent FP calling-convention mismatches MUST be
		//    rejected across `.rhi` boundaries (`+soft-float`, `-sse,-x87`, `-sse2,-x87`,
		//    `-fp-armv8`), while matching pairs succeed.
		struct FpAbiCase
		{
			const char* triple;
			const char* prod_attr;
			const char* cons_attr;
			bool        expect_ok;
		};
		for (const FpAbiCase& tc:
		     std::initializer_list<FpAbiCase>{
				 {"x86_64-unknown-linux-gnu", "+soft-float", "", false},
				 {"x86_64-unknown-linux-gnu", "-sse,-x87", "", false},
				 {"x86_64-unknown-linux-gnu", "", "+soft-float", false},
				 {"x86_64-unknown-linux-gnu", "+soft-float", "+soft-float", true},
				 {"x86_64-unknown-linux-gnu", "-sse,-x87", "-sse,-x87", true},
				 {"x86_64-unknown-linux-gnu", "-sse,-x87,+avx", "", true},
				 {"aarch64-unknown-linux-gnu", "-fp-armv8", "", false},
				 {"aarch64-unknown-linux-gnu", "", "-fp-armv8", false},
				 {"aarch64-unknown-linux-gnu", "-fp-armv8", "-fp-armv8", true},
				 {"aarch64-unknown-linux-gnu", "-fp-armv8,+neon", "", true},
			 })
		{
			const fs::path sub = temp.Path()
			                   / (std::string("fp_") + tc.triple + "_" + tc.prod_attr + "_"
			                      + tc.cons_attr);
			fs::create_directories(sub);
			const fs::path prod_src = sub / "demo.rhn";
			const fs::path prod_rhi = sub / "demo.rhi";
			const fs::path prod_obj = sub / "demo.o";
			const fs::path cons_src = sub / "use_demo.rhn";
			const fs::path cons_obj = sub / "use_demo.o";
			{
				std::ofstream f(prod_src, std::ios::binary);
				f << "module demo;\npub float64 f(float64 x, float64 y) { return y; }\n";
			}
			{
				std::ofstream f(cons_src, std::ios::binary);
				f << "module use_demo;\nimport demo;\n"
				     "export c float64 fwd() { return demo.f(3.0, 42.0); }\n";
			}
			{
				std::vector<std::string> args = {
					std::string("--target=") + tc.triple,
					"--emit-interface=" + prod_rhi.string(),
					"--emit-obj=" + prod_obj.string(),
					prod_src.string(),
				};
				if (tc.prod_attr[0] != '\0')
					args.insert(args.begin() + 1, std::string("--mattr=") + tc.prod_attr);
				std::istringstream in;
				std::ostringstream out, err;
				ASSERT_EQ(RunCompilerCLI(args, in, out, err), 0)
					<< tc.triple << " prod=" << tc.prod_attr << ": " << err.str();
			}
			{
				std::vector<std::string> args = {
					std::string("--target=") + tc.triple,
					"-I",
					sub.string(),
					"--emit-obj=" + cons_obj.string(),
					cons_src.string(),
				};
				if (tc.cons_attr[0] != '\0')
					args.insert(args.begin() + 1, std::string("--mattr=") + tc.cons_attr);
				std::istringstream in;
				std::ostringstream out, err;
				const int rc = RunCompilerCLI(args, in, out, err);
				EXPECT_EQ(rc == 0, tc.expect_ok)
					<< tc.triple << " prod=" << tc.prod_attr << " cons=" << tc.cons_attr
					<< " err=" << err.str();
				if (!tc.expect_ok)
				{
					EXPECT_NE(err.str().find("target ABI"), std::string::npos) << err.str();
				}
			}
		}

		// 2. Relocated vendor/env spellings, unsupported OSes, and contradictory
		//    cygwin/mingw spellings MUST fail closed before proof/cert emission and
		//    inside direct `ProbeTargetConfig` calls.
		for (const char* bad_triple:
		     {"x86_64-pc-none-cygwin-elf",
		      "x86_64-pc-none-mingw32-elf",
		      "x86_64-pc-linux-cygwin-elf",
		      "x86_64-gnuwasm-linux",
		      "riscv64-gnumacho-linux",
		      "x86_64-gnux32-linux",
		      "aarch64-gnu_ilp32-linux",
		      "x86_64-pc-linux-mingw32coff",
		      "x86_64-gnu-none-elf",
		      "x86_64h-gnu-none-elf",
		      "riscv64-unknown-illumos",
		      "riscv64-unknown-unknown-gnueabi",
		      "riscv64-unknown-unknown-gnuabi64",
		      "x86_64-unknown-uefi-elf",
		      "x86_64-uefi-elf",
		      "aarch64-unknown-uefi-elf",
		      "x86_64-linux-gnu-musl",
		      "x86_64-unknown-windows-gnu-msvc",
		      "x86_64-unknown-cygwin-gnu"})
		{
			const TargetProbeResult probe = ProbeTargetConfig(bad_triple, "generic", "");
			EXPECT_FALSE(probe.error.empty()) << bad_triple;

			const fs::path cert = temp.Path() / (std::string("no_") + bad_triple + ".rhcert");
			CompileOptions opts;
			opts.input_name       = "bad_triple.rhn";
			opts.target_triple    = bad_triple;
			opts.check_only       = true;
			opts.certificate_path = cert.string();
			opts.link             = false;
			const CompileResult res =
				Compiler().Compile("export c u64 id(u64 x) { return x; }\n", opts);
			EXPECT_TRUE(HasErrors(res.diagnostics)) << bad_triple;
			EXPECT_FALSE(fs::exists(cert)) << bad_triple;
		}

		// 3. Same-target 4-part `ARCH-none-gnu-elf` producer/consumer `.rhi` import MUST
		//    succeed consistently with normalized `ARCH-unknown-none-gnu-elf`, and x86-64
		//    `-O0` codegen MUST carry `noredzone`.
		{
			const char* req           = std::getenv("RHENIUM_REQUIRE_RISCV_TEST");
			const bool  must_not_skip = req != nullptr && std::strcmp(req, "1") == 0;
			for (const char* t:
			     {"x86_64-none-gnu-elf", "aarch64-none-gnu-elf", "riscv64-none-gnu-elf"})
			{
				if (!must_not_skip && std::string_view(t).rfind("riscv64", 0) == 0)
				{
					const TargetProbeResult rv_probe = ProbeTargetConfig(t, "", "");
					if (rv_probe.llvm_available && !rv_probe.target_supported)
						continue;
				}
				const fs::path sub = temp.Path() / (std::string("same_") + t);
				fs::create_directories(sub);
				const fs::path prod_src = sub / "demo.rhn";
				const fs::path prod_rhi = sub / "demo.rhi";
				const fs::path prod_obj = sub / "demo.o";
				const fs::path cons_src = sub / "use_demo.rhn";
				const fs::path cons_ir  = sub / "use_demo.ll";
				const fs::path cons_obj = sub / "use_demo.o";
				{
					std::ofstream f(prod_src, std::ios::binary);
					f << "module demo;\npub u64 f(u64 x) { return x; }\n";
				}
				{
					std::ofstream f(cons_src, std::ios::binary);
					f << "module use_demo;\nimport demo;\n"
					     "export c u64 g(u64 x) { return demo.f(x); }\n";
				}
				{
					std::istringstream in;
					std::ostringstream out, err;
					ASSERT_EQ(
						RunCompilerCLI(
							{std::string("--target=") + t, "-O0",
							 "--emit-interface=" + prod_rhi.string(),
							 "--emit-obj=" + prod_obj.string(), prod_src.string()},
							in, out, err
						),
						0
					) << t << ": " << err.str();
				}
				{
					std::istringstream in;
					std::ostringstream out, err;
					ASSERT_EQ(
						RunCompilerCLI(
							{std::string("--target=") + t, "-O0", "-I", sub.string(),
							 "--emit-ir=" + cons_ir.string(),
							 "--emit-obj=" + cons_obj.string(), cons_src.string()},
							in, out, err
						),
						0
					) << t << ": " << err.str();
				}
				if (std::string_view(t).rfind("x86_64", 0) == 0)
				{
					std::ifstream ir_in(cons_ir);
					std::string   ir(
						(std::istreambuf_iterator<char>(ir_in)),
						std::istreambuf_iterator<char>()
					);
					EXPECT_NE(ir.find("noredzone"), std::string::npos) << t;
				}
			}
		}

		// 4. Apple M1 (`--mcpu=apple-m1`) lowers 32-bit float moves to `fmov d0, d1` on
		//    LLVM 21 and MUST still report exact `aapcs64-darwin` (never `-partialfp`).
		{
			const TargetProbeResult m1_probe =
				ProbeTargetConfig("arm64-apple-macosx15.0", "apple-m1", "");
			ASSERT_TRUE(m1_probe.error.empty()) << m1_probe.error;
			EXPECT_EQ(m1_probe.target_abi, "aapcs64-darwin");
		}

		// 5. A `target_feature(...)` function MUST be rejected when the baseline disables
		//    hardware FP (`-sse,-x87`, `-fp-armv8`) and EITHER its own signature touches
		//    float/vector types OR its body calls baseline/FP helpers or uses floats.
		for (const std::pair<const char*, std::pair<const char*, const char*>>& tf_bad:
		     {std::pair{"x86_64-unknown-linux-gnu", std::pair{"-sse,-x87", "avx2"}},
		      std::pair{"aarch64-unknown-linux-gnu", std::pair{"-fp-armv8", "neon"}}})
		{
			const std::string tf_sig_src =
				std::string("module tf_fp_bad;\ntarget_feature(\"") + tf_bad.second.second
				+ "\") pub float64 fp_leaf(float64 x, float64 y) { return y; }\n"
				  "export c float64 call_fp() {\n"
				  "    if (cpu_has(\""
				+ tf_bad.second.second
				+ "\")) { return fp_leaf(3.0, 42.0); }\n"
				  "    return 0.0;\n"
				  "}\n";
			const std::string tf_body_src =
				std::string("module tf_fp_rev;\npub float64 f(float64 x, float64 y) { return y; }\n"
				            "target_feature(\"")
				+ tf_bad.second.second
				+ "\") pub u64 fast() { return f(3.0, 42.0) == 42.0 ? 42 : 1; }\n"
				  "export c u64 forward() {\n"
				  "    if (cpu_has(\""
				+ tf_bad.second.second
				+ "\")) { return fast(); }\n"
				  "    return 0;\n"
				  "}\n";
			for (const std::string& src_case: {tf_sig_src, tf_body_src})
			{
				for (OptLevel opt: {OptLevel::O0, OptLevel::O2})
				{
					CompileOptions opts;
					opts.input_name    = "tf_fp_bad.rhn";
					opts.target_triple = tf_bad.first;
					opts.features      = tf_bad.second.first;
					opts.opt_level     = opt;
					opts.object_path   = (temp.Path() / "tf_fp_bad.o").string();
					opts.link          = false;
					const CompileResult res = Compiler().Compile(src_case, opts);
					EXPECT_TRUE(HasErrors(res.diagnostics))
						<< tf_bad.first << " " << tf_bad.second.first << " "
						<< tf_bad.second.second;
					EXPECT_FALSE(res.object_emitted);
				}
			}
		}

		// 6. Darwin ABI (`signext`/`zeroext`, `aapcs64-darwin`, Darwin LP64 `u64` mangling `y`)
		//    MUST key on Darwin OS (`darwin`/`macosx`/`ios`/...), NEVER on vendor `apple`.
		{
			struct DarwinAbiCase
			{
				const char* triple;
				const char* expected_abi;
				bool        expect_signext;
			};
			const std::string widen_src =
				"module widen_abi;\nexport c i32 widen(i8 x) { return i32(x); }\n";
			for (const DarwinAbiCase& tc: std::initializer_list<DarwinAbiCase>{
					 {"aarch64-none-elf", "aapcs64", false},
					 {"aarch64-apple-none-elf", "aapcs64", false},
					 {"aarch64-apple-linux-gnu", "aapcs64", false},
					 {"aarch64-apple-none-macho", "aapcs64", false},
					 {"aarch64-unknown-none-macho", "aapcs64", false},
					 {"arm64-apple-macosx15.0", "aapcs64-darwin", true},
					 {"aarch64-unknown-macosx15.0", "aapcs64-darwin", true},
					 {"aarch64-unknown-darwin-elf", "aapcs64-darwin", true},
					 {"arm64-apple-ios16.0", "aapcs64-darwin", true},
					 {"arm64-unknown-ios16.0", "aapcs64-darwin", true},
				 })
			{
				const fs::path obj_path = temp.Path() / (std::string("widen_") + tc.triple + ".o");
				CompileOptions opts;
				opts.input_name      = "widen_abi.rhn";
				opts.target_triple   = tc.triple;
				opts.opt_level       = OptLevel::O2;
				opts.object_path     = obj_path.string();
				opts.explain_codegen = true;
				opts.link            = false;
				const CompileResult res = Compiler().Compile(widen_src, opts);
				ASSERT_FALSE(HasErrors(res.diagnostics)) << tc.triple;
				ASSERT_TRUE(res.object_emitted) << tc.triple;
				ASSERT_TRUE(res.codegen_report.has_value());
				EXPECT_EQ(res.codegen_report->target_abi, tc.expected_abi) << tc.triple;
				const bool has_signext = res.llvm_ir.find("i8 signext") != std::string::npos
				                      || res.llvm_ir.find("i8 noundef signext") != std::string::npos
				                      || res.llvm_ir.find("signext i8") != std::string::npos;
				EXPECT_EQ(has_signext, tc.expect_signext) << tc.triple << "\n" << res.llvm_ir;
			}

			// Verify C++ export mangling & target gating agree with Darwin OS vs Apple vendor.
			const std::string cxx_src =
				"module demo;\nexport c++ u64 add_u64(u64 x) { return x; }\n";
			{
				CompileOptions opts;
				opts.input_name    = "demo.rhn";
				opts.target_triple = "aarch64-apple-linux-gnu";
				opts.object_path   = (temp.Path() / "cxx_apple_linux.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(cxx_src, opts);
				ASSERT_FALSE(HasErrors(res.diagnostics));
				EXPECT_NE(res.llvm_ir.find("_ZN4demo7add_u64Em"), std::string::npos) << res.llvm_ir;
			}
			{
				CompileOptions opts;
				opts.input_name    = "demo.rhn";
				opts.target_triple = "aarch64-unknown-macosx15.0";
				opts.object_path   = (temp.Path() / "cxx_unknown_macos.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(cxx_src, opts);
				ASSERT_FALSE(HasErrors(res.diagnostics));
				EXPECT_NE(res.llvm_ir.find("_ZN4demo7add_u64Ey"), std::string::npos) << res.llvm_ir;
			}
			{
				CompileOptions opts;
				opts.input_name    = "demo.rhn";
				opts.target_triple = "aarch64-apple-none-elf";
				opts.object_path   = (temp.Path() / "cxx_apple_none.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(cxx_src, opts);
				EXPECT_TRUE(HasErrors(res.diagnostics));
				EXPECT_FALSE(res.object_emitted);
			}
		}

		// 7. RV64E (`+e`) combined with RVV (`+v`, `+zve*`, vector CPUs) MUST be rejected
		//    fail-closed (LLVM's RISCVFrameLowering emits a stack-corrupting `mv sp, s0`
		//    epilogue when 16-byte vector alignment meets 8-byte `lp64e` stack alignment),
		//    while safe scalar RV64E combinations succeed.
		{
			const char*       req           = std::getenv("RHENIUM_REQUIRE_RISCV_TEST");
			const bool        must_not_skip = req != nullptr && std::strcmp(req, "1") == 0;
			const std::string id_src        = "export c u64 id(u64 a) { return a; }\n";
			for (const std::pair<const char*, const char*>& bad_rv_e: {
					 std::pair{"generic-rv64", "+e,+v"},
					 std::pair{"generic-rv64", "+v,+e"},
					 std::pair{"generic-rv64", "+e,+zve32x"},
					 std::pair{"generic-rv64", "+e,+zve64d"},
					 std::pair{"generic-rv64", "+e,+xsfvcp"},
					 std::pair{"generic-rv64", "+e,+zvbb"},
					 std::pair{"generic-rv64", "+e,+rva23u64"},
					 std::pair{"sifive-p670", "+e"},
					 std::pair{"sifive-p670", "+e,-v"},
					 std::pair{"sifive-p670", "+e,-zve64d"},
				 })
			{
				CompileOptions opts;
				opts.input_name    = "rve_bad.rhn";
				opts.target_triple = "riscv64-unknown-elf";
				opts.cpu           = bad_rv_e.first;
				opts.features      = bad_rv_e.second;
				opts.object_path   = (temp.Path() / "rve_bad.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(id_src, opts);
				EXPECT_TRUE(HasErrors(res.diagnostics))
					<< bad_rv_e.first << " " << bad_rv_e.second;
				EXPECT_FALSE(res.object_emitted);
			}
			for (const std::pair<const char*, const char*>& ok_rv_e: {
					 std::pair{"generic-rv64", "+e"},
					 std::pair{"generic-rv64", "+e,+d"},
					 std::pair{"sifive-p670", "+e,-zvl32b"},
				 })
			{
				CompileOptions opts;
				opts.input_name      = "rve_ok.rhn";
				opts.target_triple   = "riscv64-unknown-elf";
				opts.cpu             = ok_rv_e.first;
				opts.features        = ok_rv_e.second;
				opts.object_path     = (temp.Path() / "rve_ok.o").string();
				opts.explain_codegen = true;
				opts.link            = false;
				const CompileResult res = Compiler().Compile(id_src, opts);
				if (!must_not_skip && HasErrors(res.diagnostics))
				{
					bool skipped = false;
					for (const Diagnostic& d: res.diagnostics)
						if (d.message.find("LLVM does not support target triple")
						    != std::string::npos)
							skipped = true;
					if (skipped)
						break;
				}
				ASSERT_FALSE(HasErrors(res.diagnostics))
					<< ok_rv_e.first << " " << ok_rv_e.second;
				ASSERT_TRUE(res.object_emitted);
				ASSERT_TRUE(res.codegen_report.has_value());
				EXPECT_EQ(res.codegen_report->target_abi, "lp64e");
			}
		}

		// 8. SIMD builtins (`vsad`, `vpshufb`, `vdot_i16`, `vdot_u8_i8`, `vdot_u8_u8`,
		//    `vhsum_wide`, `clmul_u64`, `clmul_u64x2`) MUST compile cleanly via portable
		//    fallbacks when SSE2 (`-sse,-x87`, `+soft-float`, `--mcpu=skylake +soft-float`)
		//    or NEON (`-fp-armv8`, `-neon`) is disabled, while `+soft-float,+avx2` and
		//    SSE/AVX `target_feature(...)` under `+soft-float` fail closed cleanly.
		{
			const std::string simd_bundle =
				"module simd_nosimd;\n"
				"pub u64 f_vsad(u8x16 a, u8x16 b) { return vsad(a, b); }\n"
				"pub u8x16 f_pshuf(u8x16 a, u8x16 b) { return vpshufb(a, b); }\n"
				"pub i32x4 f_dot16(i16x8 a, i16x8 b) { return vdot_i16(a, b); }\n"
				"pub i16x8 f_dot8s(u8x16 a, i8x16 b) { return vdot_u8_i8(a, b); }\n"
				"pub u32x4 f_dot8u(u8x16 a, u8x16 b) { return vdot_u8_u8(a, b); }\n"
				"pub u64 f_hsum(u8x16 a) { return vhsum_wide(a); }\n"
				"pub u64 f_clmul(u64 a, u64 b) { u64 hi = 0; u64 lo = clmul_u64(a, b, hi); "
				"wrapping { return lo ^ hi; } }\n"
				"pub u64x2 f_clmul2(u64x2 a, u64x2 b) { return clmul_u64x2(a, b, 0); }\n";
			struct NoSimdCase
			{
				const char* triple;
				const char* cpu;
				const char* features;
			};
			for (const NoSimdCase& tc: std::initializer_list<NoSimdCase>{
					 {"x86_64-unknown-none-elf", "generic", "-sse,-x87"},
					 {"x86_64-unknown-none-elf", "generic", "+soft-float"},
					 {"x86_64-unknown-none-elf", "skylake", "+soft-float"},
					 {"aarch64-none-elf", "generic", "-fp-armv8"},
					 {"aarch64-none-elf", "generic", "-neon"},
				 })
			{
				CompileOptions opts;
				opts.input_name    = "simd_nosimd.rhn";
				opts.target_triple = tc.triple;
				opts.cpu           = tc.cpu;
				opts.features      = tc.features;
				opts.opt_level     = OptLevel::O2;
				opts.object_path   = (temp.Path() / "simd_nosimd.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(simd_bundle, opts);
				ASSERT_FALSE(HasErrors(res.diagnostics))
					<< tc.triple << " cpu=" << tc.cpu << " mattr=" << tc.features;
				EXPECT_TRUE(res.object_emitted);
			}
			// Negative: `+soft-float,+avx2` and XMM `target_feature` under `+soft-float` reject cleanly.
			{
				CompileOptions opts;
				opts.input_name    = "sf_avx2.rhn";
				opts.target_triple = "x86_64-unknown-none-elf";
				opts.features      = "+soft-float,+avx2";
				opts.object_path   = (temp.Path() / "sf_avx2.o").string();
				opts.link          = false;
				const CompileResult res =
					Compiler().Compile("export c u64 f(u64 x) { return x; }\n", opts);
				EXPECT_TRUE(HasErrors(res.diagnostics));
				EXPECT_FALSE(res.object_emitted);
			}
			{
				CompileOptions opts;
				opts.input_name    = "sf_tf_pclmul.rhn";
				opts.target_triple = "x86_64-unknown-none-elf";
				opts.features      = "+soft-float";
				opts.object_path   = (temp.Path() / "sf_tf_pclmul.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(
					"target_feature(\"pclmul\") pub u64 f(u64 a, u64 b) { u64 hi = 0; "
					"u64 lo = clmul_u64(a, b, hi); wrapping { return lo ^ hi; } }\n",
					opts
				);
				EXPECT_TRUE(HasErrors(res.diagnostics));
				EXPECT_FALSE(res.object_emitted);
			}
			// Positive: scalar GPR `target_feature("bmi2")` still works cleanly under `+soft-float`.
			{
				CompileOptions opts;
				opts.input_name    = "sf_tf_bmi2.rhn";
				opts.target_triple = "x86_64-unknown-none-elf";
				opts.features      = "+soft-float";
				opts.object_path   = (temp.Path() / "sf_tf_bmi2.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(
					"target_feature(\"bmi2\") pub u64 f(u64 a, u64 b) { return pext64(a, b); }\n",
					opts
				);
				ASSERT_FALSE(HasErrors(res.diagnostics));
				EXPECT_TRUE(res.object_emitted);
			}
		}

		// 9. Freestanding AArch64 runtime CPU detection (`cpu_has("neon")`) MUST NOT
		//    falsely advertise NEON when `-neon` or `-fp-armv8` disables SIMD in the
		//    target baseline, and Linux AArch64 MUST probe `HWCAP_ASIMD` (bit 1) via
		//    `getauxval(AT_HWCAP)` rather than hardcoding NEON bit 17.
		{
			const std::string popcnt_probe =
				"module arm_neon_probe;\n"
				"target_feature(\"neon\") u32 fast(u64 x) { return popcnt64(x); }\n"
				"export c u32 count(u64 x) {\n"
				"    if (cpu_has(\"neon\")) { return fast(x); }\n"
				"    return popcnt64(x);\n"
				"}\n";
			const std::string scalar_probe =
				"module arm_neon_sum;\n"
				"target_feature(\"neon\") u8 fast(const u8[] d)\n"
				"requires d.len >= 8\n"
				"{ wrapping { return d[0] + d[1] + d[2] + d[3] + d[4] + d[5] + d[6] + d[7]; } }\n"
				"export c u8 sum(const u8[] d)\n"
				"requires d.len >= 8\n"
				"{\n"
				"    if (cpu_has(\"neon\")) { return fast(d); }\n"
				"    wrapping { return d[0] + d[1] + d[2] + d[3] + d[4] + d[5] + d[6] + d[7]; }\n"
				"}\n";
			// Bare-metal `aarch64-none-elf`: `-neon` with popcnt, and both `-neon` / `-fp-armv8`
			// with scalar reduction (which has no calls/floats, so allowed under `-fp-armv8`).
			for (const std::pair<const char*, const std::string*>& tc: {
					 std::pair{"-neon", &popcnt_probe},
					 std::pair{"-neon", &scalar_probe},
					 std::pair{"-fp-armv8", &scalar_probe},
				 })
			{
				CompileOptions opts;
				opts.input_name    = "arm_neon_probe.rhn";
				opts.target_triple = "aarch64-none-elf";
				opts.features      = tc.first;
				opts.opt_level     = OptLevel::O2;
				opts.object_path   = (temp.Path() / "arm_neon_probe.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(*tc.second, opts);
				ASSERT_FALSE(HasErrors(res.diagnostics)) << tc.first;
				ASSERT_TRUE(res.object_emitted) << tc.first;
				// Must NOT advertise bit 17 (0x8000000000020000 == -9223372036854644736)
				// and must fold out the `fast` NEON dispatch call completely at -O2.
				EXPECT_EQ(res.llvm_ir.find("-9223372036854644736"), std::string::npos)
					<< tc.first << "\n" << res.llvm_ir;
				EXPECT_EQ(res.llvm_ir.find("@fast("), std::string::npos)
					<< tc.first << "\n" << res.llvm_ir;
			}
			// Linux AArch64 `-neon` probes `HWCAP_ASIMD` (bit 1 -> mask 2) dynamically
			// rather than hardcoding NEON bit 17 (`-9223372036854644736`).
			{
				CompileOptions opts;
				opts.input_name    = "arm_neon_linux.rhn";
				opts.target_triple = "aarch64-unknown-linux-gnu";
				opts.features      = "-neon";
				opts.opt_level     = OptLevel::O0;
				opts.object_path   = (temp.Path() / "arm_neon_linux.o").string();
				opts.link          = false;
				const CompileResult res = Compiler().Compile(popcnt_probe, opts);
				ASSERT_FALSE(HasErrors(res.diagnostics));
				ASSERT_TRUE(res.object_emitted);
				EXPECT_EQ(res.llvm_ir.find("-9223372036854644736"), std::string::npos)
					<< res.llvm_ir;
				EXPECT_NE(res.llvm_ir.find("getauxval"), std::string::npos) << res.llvm_ir;
				EXPECT_NE(res.llvm_ir.find("and i64 %hwcap, 2"), std::string::npos) << res.llvm_ir;
			}
		}
	}

	TEST(FreestandingTargetTest, Wasm64TargetAndFloat128Gate)
	{
		TempDirectory     temp;
		const std::string ok_src =
			"module wasm_ok;\n"
			"export c u32 add_checked(u32 a, u32 b) requires a <= 1000 && b <= 1000 { return a + b; }\n";

		// 1. Positive: wasm64-unknown-emscripten and wasm64-unknown-unknown emit valid Wasm
		//    relocatable objects (`\0asm`), `wasm64-lp64` ABI metadata, and `.rhi` interfaces
		//    whenever the loaded LLVM runtime has the WebAssembly target built in.
		const TargetProbeResult wasm_probe = ProbeTargetConfig("wasm64-unknown-emscripten");
		if (wasm_probe.llvm_available && wasm_probe.target_supported)
		{
			EXPECT_EQ(wasm_probe.pointer_size_bytes, 8u);
			EXPECT_EQ(wasm_probe.object_format, "wasm");
			EXPECT_EQ(wasm_probe.target_abi, "wasm64-lp64");

			for (const char* triple: {"wasm64-unknown-emscripten", "wasm64-unknown-unknown"})
			{
				const fs::path obj_path   = temp.Path() / (std::string(triple) + ".o");
				const fs::path iface_path = temp.Path() / (std::string(triple) + ".rhi");
				CompileOptions opts;
				opts.input_name      = "wasm_ok.rhn";
				opts.target_triple   = triple;
				opts.opt_level       = OptLevel::O2;
				opts.object_path     = obj_path.string();
				opts.interface_path  = iface_path.string();
				opts.explain_codegen = true;
				opts.link            = false;
				const CompileResult res = Compiler().Compile(ok_src, opts);
				ASSERT_FALSE(HasErrors(res.diagnostics)) << triple;
				ASSERT_TRUE(res.object_emitted) << triple;
				ASSERT_TRUE(res.interface_emitted) << triple;
				ASSERT_TRUE(res.codegen_report.has_value());
				EXPECT_EQ(res.codegen_report->target_abi, "wasm64-lp64") << triple;
				const auto obj_bytes = ReadBinaryFile(obj_path);
				ASSERT_GE(obj_bytes.size(), 8u);
				EXPECT_EQ(obj_bytes[0], 0x00u);
				EXPECT_EQ(obj_bytes[1], static_cast<std::uint8_t>('a'));
				EXPECT_EQ(obj_bytes[2], static_cast<std::uint8_t>('s'));
				EXPECT_EQ(obj_bytes[3], static_cast<std::uint8_t>('m'));
			}
		}

		// 2. Negative: wasm32 and invalid wasm64 OS/format combinations fail closed.
		for (const char* bad_triple: {
				 "wasm32-unknown-emscripten",
				 "wasm32-unknown-unknown",
				 "wasm64-unknown-linux-gnu",
				 "wasm64-unknown-emscripten-elf",
			 })
		{
			CompileOptions opts;
			opts.input_name    = "wasm_bad.rhn";
			opts.target_triple = bad_triple;
			opts.check_only    = true;
			const CompileResult res = Compiler().Compile(ok_src, opts);
			EXPECT_TRUE(HasErrors(res.diagnostics)) << bad_triple;
		}

		// 3. Negative: `float128` MUST fail closed on `wasm64-unknown-emscripten` across locals
		//    (including local arrays), structs, unions, type aliases, globals, and parameters,
		//    BEFORE emitting `.rhi` interfaces, `.rhcert` certificates, or LLVM IR.
		for (const char* f128_src: {
				 "module f1; pub u64 f() { float128[2] x; return 1; }\n",
				 "module f2; struct S { float128 a; } pub u64 f() { return 1; }\n",
				 "module f3; union U { float128 a; u64 b; } pub u64 f() { return 1; }\n",
				 "module f4; type Q = float128; pub u64 f() { return 1; }\n",
				 "module f5; pub float128 id(float128 x) { return x; }\n",
			 })
		{
			const fs::path obj_path   = temp.Path() / "f128_bad.o";
			const fs::path iface_path = temp.Path() / "f128_bad.rhi";
			const fs::path cert_path  = temp.Path() / "f128_bad.rhcert";
			fs::remove(obj_path);
			fs::remove(iface_path);
			fs::remove(cert_path);
			CompileOptions opts;
			opts.input_name       = "f128_bad.rhn";
			opts.target_triple    = "wasm64-unknown-emscripten";
			opts.opt_level        = OptLevel::O0;
			opts.object_path      = obj_path.string();
			opts.interface_path   = iface_path.string();
			opts.certificate_path = cert_path.string();
			opts.link             = false;
			const CompileResult res = Compiler().Compile(f128_src, opts);
			EXPECT_TRUE(HasErrors(res.diagnostics)) << f128_src;
			EXPECT_FALSE(res.object_emitted) << f128_src;
			EXPECT_FALSE(res.interface_emitted) << f128_src;
			EXPECT_FALSE(res.certificate_emitted) << f128_src;
		}
	}
}  // namespace
