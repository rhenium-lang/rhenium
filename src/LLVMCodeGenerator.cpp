#include "LLVMCodeGenerator.h"

#include "ForeignABI.h"
#include "LLVMDynamic.h"
#include "Literals.h"
#include "StandardLibrary.h"

#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/DebugInfo.h>
#include <llvm-c/Error.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>
#if defined(__has_include)
#if __has_include(<llvm/Config/llvm-config.h>)
#include <llvm/Config/llvm-config.h>
#endif
#endif

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <limits>
#include <locale>
#include <memory>
#include <mutex>
#include <queue>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#if !defined(_WIN32)
#include <sys/stat.h>
#include <unistd.h>
#else
#include <filesystem>
#include <io.h>
#endif

namespace Rhenium
{
	namespace
	{
		struct ContextDisposer
		{
			void operator()(LLVMOpaqueContext* context) const
			{
				LLVM().LLVMContextDispose(context);
			}
		};

		struct ModuleDisposer
		{
			void operator()(LLVMOpaqueModule* module) const { LLVM().LLVMDisposeModule(module); }
		};

		struct BuilderDisposer
		{
			void operator()(LLVMOpaqueBuilder* builder) const
			{
				LLVM().LLVMDisposeBuilder(builder);
			}
		};

		struct TargetMachineDisposer
		{
			void operator()(LLVMOpaqueTargetMachine* machine) const
			{
				LLVM().LLVMDisposeTargetMachine(machine);
			}
		};

		struct TargetDataDisposer
		{
			void operator()(LLVMOpaqueTargetData* data) const
			{
				LLVM().LLVMDisposeTargetData(data);
			}
		};

		struct PassBuilderOptionsDisposer
		{
			void operator()(LLVMOpaquePassBuilderOptions* options) const
			{
				LLVM().LLVMDisposePassBuilderOptions(options);
			}
		};

		struct DIBuilderDisposer
		{
			void operator()(LLVMOpaqueDIBuilder* builder) const
			{
				LLVM().LLVMDisposeDIBuilder(builder);
			}
		};

		std::string LowerAscii(std::string_view text)
		{
			std::string out;
			out.reserve(text.size());
			for (char ch: text)
				out.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(ch))));
			return out;
		}

		std::string TripleArchLower(std::string_view triple)
		{
			const std::size_t dash = triple.find('-');
			return LowerAscii(dash == std::string_view::npos ? triple : triple.substr(0, dash));
		}

		bool MatchesPrefixWithOptionalVersion(std::string_view seg, std::string_view prefix)
		{
			if (seg == prefix)
				return true;
			if (seg.size() <= prefix.size() || seg.rfind(prefix, 0) != 0)
				return false;
			const char next = seg[prefix.size()];
			return next >= '0' && next <= '9';
		}

		bool EndsWith(std::string_view s, std::string_view suf)
		{
			return s.size() >= suf.size() && s.compare(s.size() - suf.size(), suf.size(), suf) == 0;
		}

		bool IsX86Triple(std::string_view triple)
		{
			const std::string arch = TripleArchLower(triple);
			return arch == "x86_64" || arch == "amd64" || arch == "x86_64h" || arch == "i386"
			    || arch == "i686";
		}

		bool IsAArch64Triple(std::string_view triple)
		{
			const std::string arch = TripleArchLower(triple);
			return arch == "aarch64" || arch == "aarch64_be" || arch == "arm64"
			    || arch == "arm64e";
		}

		bool IsRISCV64Triple(std::string_view triple)
		{
			const std::string arch = TripleArchLower(triple);
			return arch == "riscv64";
		}

		bool IsWasm64Triple(std::string_view triple)
		{
			const std::string arch = TripleArchLower(triple);
			return arch == "wasm64";
		}

		bool IsWindowsTriple(std::string_view triple)
		{
			const CanonicalTargetTriple parsed = ParseCanonicalTargetTriple(triple);
			return parsed.os == "windows" || parsed.os == "uefi";
		}

		bool IsBareMetalTriple(std::string_view triple)
		{
			const CanonicalTargetTriple parsed = ParseCanonicalTargetTriple(triple);
			return parsed.valid && parsed.os == "none";
		}

		bool IsRiscV64HostedDoubleFloatTarget(std::string_view triple)
		{
			const CanonicalTargetTriple parsed = ParseCanonicalTargetTriple(triple);
			return parsed.valid && parsed.os != "none" && parsed.os != "vxworks";
		}

		bool NormalizedTripleMatchesCanonical(
			const CanonicalTargetTriple& raw,
			const CanonicalTargetTriple& norm
		)
		{
			if (!raw.valid || !norm.valid)
				return false;
			if (raw.arch != norm.arch || raw.os != norm.os || raw.format != norm.format)
				return false;
			if (!raw.abi.empty() && !norm.abi.empty() && raw.abi != norm.abi)
				return false;
			return true;
		}

		// Sorted CPU and subtarget feature tables for supported 64-bit LLVM backends.
		// Used to validate user-supplied `--mcpu` / `--mattr` BEFORE `LLVMCreateTargetMachine`
		// so invalid/32-bit CPUs and incompatible subtarget combinations become structured
		// diagnostics and unrecognized user features emit structured `Warning`s without raw
		// stderr writes.
		constexpr std::string_view kX8664ValidCpus[] = {
			"alderlake", "amdfam10", "arrowlake", "arrowlake-s", "arrowlake_s", "athlon-fx",
			"athlon64", "athlon64-sse3", "atom", "atom_sse4_2", "atom_sse4_2_movbe", "barcelona",
			"bdver1", "bdver2", "bdver3", "bdver4", "bonnell", "broadwell", "btver1", "btver2",
			"cannonlake", "cascadelake", "clearwaterforest", "cooperlake", "core-avx-i",
			"core-avx2", "core2", "core_2_duo_sse4_1", "core_2_duo_ssse3", "core_2nd_gen_avx",
			"core_3rd_gen_avx", "core_4th_gen_avx", "core_4th_gen_avx_tsx", "core_5th_gen_avx",
			"core_5th_gen_avx_tsx", "core_aes_pclmulqdq", "core_i7_sse4_2", "corei7",
			"corei7-avx", "diamondrapids", "emeraldrapids", "generic", "goldmont", "goldmont-plus",
			"goldmont_plus", "gracemont", "grandridge", "graniterapids", "graniterapids-d",
			"graniterapids_d", "haswell", "icelake-client", "icelake-server", "icelake_client",
			"icelake_server", "ivybridge", "k8", "k8-sse3", "knl", "knm", "lunarlake",
			"meteorlake", "mic_avx512", "nehalem", "nocona", "opteron", "opteron-sse3",
			"pantherlake", "penryn", "raptorlake", "rocketlake", "sandybridge", "sapphirerapids",
			"sierraforest", "silvermont", "skx", "skylake", "skylake-avx512", "skylake_avx512",
			"slm", "tigerlake", "tremont", "westmere", "x86-64", "x86-64-v2", "x86-64-v3",
			"x86-64-v4", "znver1", "znver2", "znver3", "znver4", "znver5",
		};

		constexpr std::string_view kX8632OnlyCpus[] = {
			"athlon", "athlon-4", "athlon-mp", "athlon-tbird", "athlon-xp", "c3", "c3-2", "geode",
			"i386", "i486", "i586", "i686", "k6", "k6-2", "k6-3", "lakemont", "pentium",
			"pentium-m", "pentium-mmx", "pentium2", "pentium3", "pentium3m", "pentium4",
			"pentium4m", "pentium_4", "pentium_4_sse3", "pentium_ii", "pentium_iii",
			"pentium_iii_no_xmm_regs", "pentium_m", "pentium_mmx", "pentium_pro", "pentiumpro",
			"prescott", "winchip-c6", "winchip2", "yonah",
		};

		constexpr std::string_view kAArch64ValidCpus[] = {
			"a64fx", "ampere1", "ampere1a", "ampere1b", "apple-a10", "apple-a11", "apple-a12",
			"apple-a13", "apple-a14", "apple-a15", "apple-a16", "apple-a17", "apple-a18",
			"apple-a7", "apple-a8", "apple-a9", "apple-m1", "apple-m2", "apple-m3", "apple-m4",
			"apple-s10", "apple-s4", "apple-s5", "apple-s6", "apple-s7", "apple-s8", "apple-s9",
			"carmel", "cobalt-100", "cortex-a320", "cortex-a34", "cortex-a35", "cortex-a510",
			"cortex-a520", "cortex-a520ae", "cortex-a53", "cortex-a55", "cortex-a57", "cortex-a65",
			"cortex-a65ae", "cortex-a710", "cortex-a715", "cortex-a72", "cortex-a720",
			"cortex-a720ae", "cortex-a725", "cortex-a73", "cortex-a75", "cortex-a76",
			"cortex-a76ae", "cortex-a77", "cortex-a78", "cortex-a78ae", "cortex-a78c",
			"cortex-r82", "cortex-r82ae", "cortex-x1", "cortex-x1c", "cortex-x2", "cortex-x3",
			"cortex-x4", "cortex-x925", "cyclone", "exynos-m3", "exynos-m4", "exynos-m5",
			"falkor", "fujitsu-monaka", "gb10", "generic", "grace", "kryo", "neoverse-512tvb",
			"neoverse-e1", "neoverse-n1", "neoverse-n2", "neoverse-n3", "neoverse-v1",
			"neoverse-v2", "neoverse-v3", "neoverse-v3ae", "olympus", "oryon-1", "saphira",
			"thunderx", "thunderx2t99", "thunderx3t110", "thunderxt81", "thunderxt83",
			"thunderxt88", "tsv110",
		};

		constexpr std::string_view kRiscV64ValidCpus[] = {
			"andes-ax25", "andes-ax45", "andes-ax45mpv", "andes-nx45", "generic", "generic-rv64",
			"mips-p8700", "rocket-rv64", "sifive-p450", "sifive-p470", "sifive-p550",
			"sifive-p670", "sifive-p870", "sifive-s21", "sifive-s51", "sifive-s54", "sifive-s76",
			"sifive-u54", "sifive-u74", "sifive-x280", "sifive-x390", "spacemit-x60",
			"syntacore-scr3-rv64", "syntacore-scr4-rv64", "syntacore-scr5-rv64", "syntacore-scr7",
			"tt-ascalon-d8", "veyron-v1", "xiangshan-kunminghu", "xiangshan-nanhu",
		};

		constexpr std::string_view kRiscV32OnlyCpus[] = {
			"andes-45-series", "andes-a25", "andes-a45", "andes-n45", "generic-ooo",
			"generic-rv32", "rocket", "rocket-rv32", "rp2350-hazard3", "sifive-7-series",
			"sifive-e20", "sifive-e21", "sifive-e24", "sifive-e31", "sifive-e34", "sifive-e76",
			"syntacore-scr1-base", "syntacore-scr1-max", "syntacore-scr3-rv32",
			"syntacore-scr4-rv32", "syntacore-scr5-rv32",
		};

		constexpr std::string_view kX86KnownFeatures[] = {
			"16bit-mode", "32bit-mode", "64bit", "64bit-mode", "adx", "aes",
			"allow-light-256-bit", "amx-avx512", "amx-bf16", "amx-complex", "amx-fp16", "amx-fp8",
			"amx-int8", "amx-movrs", "amx-tf32", "amx-tile", "amx-transpose", "avx", "avx10.1-256",
			"avx10.1-512", "avx10.2-256", "avx10.2-512", "avx2", "avx512bf16", "avx512bitalg",
			"avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512fp16", "avx512ifma",
			"avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vp2intersect",
			"avx512vpopcntdq", "avxifma", "avxneconvert", "avxvnni", "avxvnniint16", "avxvnniint8",
			"bmi", "bmi2", "branch-hint", "branchfusion", "ccmp", "cf", "cldemote", "clflushopt",
			"clwb", "clzero", "cmov", "cmpccxadd", "crc32", "cx16", "cx8", "egpr", "enqcmd",
			"ermsb", "evex512", "f16c", "false-deps-getmant", "false-deps-lzcnt-tzcnt",
			"false-deps-mulc", "false-deps-mullq", "false-deps-perm", "false-deps-popcnt",
			"false-deps-range", "fast-11bytenop", "fast-15bytenop", "fast-7bytenop", "fast-bextr",
			"fast-dpwssd", "fast-gather", "fast-hops", "fast-imm16", "fast-lzcnt", "fast-movbe",
			"fast-scalar-fsqrt", "fast-scalar-shift-masks", "fast-shld-rotate",
			"fast-variable-crosslane-shuffle", "fast-variable-perlane-shuffle",
			"fast-vector-fsqrt", "fast-vector-shift-masks", "faster-shift-than-shuffle", "fma",
			"fma4", "fsgsbase", "fsrm", "fxsr", "gfni", "harden-sls-ijmp", "harden-sls-ret",
			"hreset", "idivl-to-divb", "idivq-to-divl", "inline-asm-use-gpr32", "invpcid", "kl",
			"lea-sp", "lea-uses-ag", "lvi-cfi", "lvi-load-hardening", "lwp", "lzcnt",
			"macrofusion", "mmx", "movbe", "movdir64b", "movdiri", "movrs", "mwaitx", "ndd", "nf",
			"no-bypass-delay", "no-bypass-delay-blend", "no-bypass-delay-mov",
			"no-bypass-delay-shuffle", "nopl", "pad-short-functions", "pclmul", "pconfig", "pku",
			"popcnt", "ppx", "prefer-128-bit", "prefer-256-bit", "prefer-mask-registers",
			"prefer-movmsk-over-vtest", "prefer-no-gather", "prefer-no-scatter", "prefetchi",
			"prfchw", "ptwrite", "push2pop2", "raoint", "rdpid", "rdpru", "rdrnd", "rdseed",
			"retpoline", "retpoline-external-thunk", "retpoline-indirect-branches",
			"retpoline-indirect-calls", "rtm", "sahf", "sbb-dep-breaking", "serialize", "seses",
			"sgx", "sha", "sha512", "shstk", "slow-3ops-lea", "slow-incdec", "slow-lea",
			"slow-pmaddwd", "slow-pmulld", "slow-shld", "slow-two-mem-ops",
			"slow-unaligned-mem-16", "slow-unaligned-mem-32", "sm3", "sm4", "soft-float", "sse",
			"sse-unaligned-mem", "sse2", "sse3", "sse4.1", "sse4.2", "sse4a", "ssse3",
			"tagged-globals", "tbm", "tsxldtrk", "tuning-fast-imm-vector-shift", "uintr",
			"use-glm-div-sqrt-costs", "use-slm-arith-costs", "usermsr", "vaes", "vpclmulqdq",
			"vzeroupper", "waitpkg", "wbnoinvd", "widekl", "x87", "xop", "xsave", "xsavec",
			"xsaveopt", "xsaves", "zu",
		};

		constexpr std::string_view kAArch64KnownFeatures[] = {
			"CONTEXTIDREL2", "a320", "a35", "a510", "a520", "a520ae", "a53", "a55", "a57",
			"a64fx", "a65", "a710", "a715", "a72", "a720", "a720ae", "a73", "a75", "a76", "a77",
			"a78", "a78ae", "a78c", "addr-lsl-slow-14", "aes", "aggressive-fma", "all",
			"alternate-sextload-cvt-f32-pattern", "altnzcv", "alu-lsl-fast", "am", "ampere1",
			"ampere1a", "ampere1b", "amvs", "apple-a10", "apple-a11", "apple-a12", "apple-a13",
			"apple-a14", "apple-a15", "apple-a16", "apple-a17", "apple-a7", "apple-m4",
			"arith-bcc-fusion", "arith-cbz-fusion", "ascend-store-address", "avoid-ldapur",
			"balance-fp-ops", "bf16", "brbe", "bti", "call-saved-x10", "call-saved-x11",
			"call-saved-x12", "call-saved-x13", "call-saved-x14", "call-saved-x15",
			"call-saved-x18", "call-saved-x8", "call-saved-x9", "carmel", "ccdp", "ccidx", "ccpp",
			"chk", "clrbhb", "cmp-bcc-fusion", "cmpbr", "complxnum", "cortex-a725", "cortex-r82",
			"cortex-r82ae", "cortex-x1", "cortex-x2", "cortex-x3", "cortex-x4", "cortex-x925",
			"cpa", "crc", "crypto", "cssc", "d128", "disable-fast-inc-vl",
			"disable-latency-sched-heuristic", "disable-ldp", "disable-stp", "dit", "dotprod",
			"ecv", "el2vmsa", "el3", "enable-select-opt", "ete", "execute-only",
			"exynos-cheap-as-move", "exynosm3", "exynosm4", "f32mm", "f64mm", "f8f16mm",
			"f8f32mm", "falkor", "faminmax", "fgt", "fix-cortex-a53-835769", "flagm", "fmv",
			"force-32bit-jump-tables", "fp-armv8", "fp16fml", "fp8", "fp8dot2", "fp8dot4",
			"fp8fma", "fpac", "fprcvt", "fptoint", "fujitsu-monaka", "fullfp16", "fuse-address",
			"fuse-addsub-2reg-const1", "fuse-adrp-add", "fuse-aes", "fuse-arith-logic",
			"fuse-crypto-eor", "fuse-csel", "fuse-literals", "gcs", "harden-sls-blr",
			"harden-sls-nocomdat", "harden-sls-retbr", "hbc", "hcx", "i8mm", "ite", "jsconv",
			"kryo", "ldp-aligned-only", "lor", "ls64", "lse", "lse128", "lse2", "lsfe", "lsui",
			"lut", "mec", "mops", "mpam", "mte", "neon", "neoverse512tvb", "neoversee1",
			"neoversen1", "neoversen2", "neoversen3", "neoversev1", "neoversev2", "neoversev3",
			"neoversev3AE", "nmi", "no-bti-at-return-twice", "no-neg-immediates",
			"no-sve-fp-ld1r", "no-zcz-fp", "nv", "occmo", "olympus", "oryon-1", "outline-atomics",
			"pan", "pan-rwv", "pauth", "pauth-lr", "pcdphint", "perfmon", "pops",
			"predictable-select-expensive", "predres", "prfm-slc-target", "rand", "ras", "rasv2",
			"rcpc", "rcpc-immo", "rcpc3", "rdm", "reserve-lr-for-ra", "reserve-x1", "reserve-x10",
			"reserve-x11", "reserve-x12", "reserve-x13", "reserve-x14", "reserve-x15",
			"reserve-x18", "reserve-x2", "reserve-x20", "reserve-x21", "reserve-x22",
			"reserve-x23", "reserve-x24", "reserve-x25", "reserve-x26", "reserve-x27",
			"reserve-x28", "reserve-x3", "reserve-x4", "reserve-x5", "reserve-x6", "reserve-x7",
			"reserve-x9", "rme", "saphira", "sb", "sel2", "sha2", "sha3",
			"slow-misaligned-128store", "slow-paired-128", "slow-strqro-store", "sm4", "sme",
			"sme-b16b16", "sme-f16f16", "sme-f64f64", "sme-f8f16", "sme-f8f32", "sme-fa64",
			"sme-i16i64", "sme-lutv2", "sme-mop4", "sme-tmop", "sme2", "sme2p1", "sme2p2", "spe",
			"spe-eef", "specres2", "specrestrict", "ssbs", "ssve-aes", "ssve-bitperm",
			"ssve-fexpa", "ssve-fp8dot2", "ssve-fp8dot4", "ssve-fp8fma", "store-pair-suppress",
			"stp-aligned-only", "strict-align", "sve", "sve-aes", "sve-aes2", "sve-b16b16",
			"sve-bfscale", "sve-bitperm", "sve-f16f32mm", "sve-sha3", "sve-sm4", "sve2",
			"sve2-aes", "sve2-bitperm", "sve2-sha3", "sve2-sm4", "sve2p1", "sve2p2",
			"tagged-globals", "the", "thunderx", "thunderx2t99", "thunderx3t110", "thunderxt81",
			"thunderxt83", "thunderxt88", "tlb-rmi", "tlbiw", "tme", "tpidr-el1", "tpidr-el2",
			"tpidr-el3", "tpidrro-el0", "tracev8.4", "trbe", "tsv110", "uaops",
			"use-experimental-zeroing-pseudos", "use-fixed-over-scalable-if-equal-cost",
			"use-postra-scheduler", "use-reciprocal-square-root", "v8.1a", "v8.2a", "v8.3a",
			"v8.4a", "v8.5a", "v8.6a", "v8.7a", "v8.8a", "v8.9a", "v8a", "v8r", "v9.1a", "v9.2a",
			"v9.3a", "v9.4a", "v9.5a", "v9.6a", "v9a", "vh", "wfxt", "xs", "zcm-fpr32",
			"zcm-fpr64", "zcm-gpr32", "zcm-gpr64", "zcz", "zcz-fp-workaround", "zcz-gp",
		};

		constexpr std::string_view kRiscV64KnownFeatures[] = {
			"32bit", "64bit", "a", "andes45", "auipc-addi-fusion", "b", "c",
			"conditional-cmv-fusion", "d", "disable-latency-sched-heuristic", "dlen-factor-2", "e",
			"exact-asm", "experimental", "experimental-p", "experimental-rvm23u32",
			"experimental-smctr", "experimental-ssctr", "experimental-svukte", "experimental-xqccmp",
			"experimental-xqcia", "experimental-xqciac", "experimental-xqcibi",
			"experimental-xqcibm", "experimental-xqcicli", "experimental-xqcicm",
			"experimental-xqcics", "experimental-xqcicsr", "experimental-xqciint",
			"experimental-xqciio", "experimental-xqcilb", "experimental-xqcili",
			"experimental-xqcilia", "experimental-xqcilo", "experimental-xqcilsm",
			"experimental-xqcisim", "experimental-xqcisls", "experimental-xqcisync",
			"experimental-xrivosvisni", "experimental-xrivosvizip", "experimental-xsfmclic",
			"experimental-xsfsclic", "experimental-zalasr", "experimental-zicfilp",
			"experimental-zicfiss", "experimental-zvbc32e", "experimental-zvkgs",
			"experimental-zvqdotq", "f", "forced-atomics", "h", "i", "ld-add-fusion",
			"log-vrgather", "lui-addi-fusion", "m", "mips-p8700", "no-default-unroll",
			"no-sink-splat-operands", "no-trailing-seq-cst-fence",
			"optimized-nf2-segment-load-store", "optimized-nf3-segment-load-store",
			"optimized-nf4-segment-load-store", "optimized-nf5-segment-load-store",
			"optimized-nf6-segment-load-store", "optimized-nf7-segment-load-store",
			"optimized-nf8-segment-load-store", "optimized-zero-stride-load",
			"predictable-select-expensive", "prefer-vsetvli-over-read-vlenb", "prefer-w-inst", "q",
			"relax", "reserve-x1", "reserve-x10", "reserve-x11", "reserve-x12", "reserve-x13",
			"reserve-x14", "reserve-x15", "reserve-x16", "reserve-x17", "reserve-x18",
			"reserve-x19", "reserve-x2", "reserve-x20", "reserve-x21", "reserve-x22",
			"reserve-x23", "reserve-x24", "reserve-x25", "reserve-x26", "reserve-x27",
			"reserve-x28", "reserve-x29", "reserve-x3", "reserve-x30", "reserve-x31", "reserve-x4",
			"reserve-x5", "reserve-x6", "reserve-x7", "reserve-x8", "reserve-x9", "rva20s64",
			"rva20u64", "rva22s64", "rva22u64", "rva23s64", "rva23u64", "rvb23s64", "rvb23u64",
			"rvi20u32", "rvi20u64", "save-restore", "sdext", "sdtrig", "sha", "shcounterenw",
			"shgatpa", "shifted-zextw-fusion", "shlcofideleg", "short-forward-branch-opt",
			"shtvala", "shvsatpa", "shvstvala", "shvstvecd", "sifive7", "smaia", "smcdeleg",
			"smcntrpmf", "smcsrind", "smdbltrp", "smepmp", "smmpm", "smnpm", "smrnmi",
			"smstateen", "ssaia", "ssccfg", "ssccptr", "sscofpmf", "sscounterenw", "sscsrind",
			"ssdbltrp", "ssnpm", "sspm", "ssqosid", "ssstateen", "ssstrict", "sstc", "sstvala",
			"sstvecd", "ssu64xl", "supm", "svade", "svadu", "svbare", "svinval", "svnapot",
			"svpbmt", "svvptc", "tagged-globals", "unaligned-scalar-mem", "unaligned-vector-mem",
			"use-postra-scheduler", "v", "ventana-veyron", "vl-dependent-latency",
			"vxrm-pipeline-flush", "xandesbfhcvt", "xandesperf", "xandesvbfhcvt", "xandesvdot",
			"xandesvpackfph", "xandesvsintload", "xcvalu", "xcvbi", "xcvbitmanip", "xcvelw",
			"xcvmac", "xcvmem", "xcvsimd", "xmipscbop", "xmipscmov", "xmipslsp", "xsfcease",
			"xsfmm128t", "xsfmm16t", "xsfmm32a16f", "xsfmm32a32f", "xsfmm32a8f", "xsfmm32a8i",
			"xsfmm32t", "xsfmm64a64f", "xsfmm64t", "xsfmmbase", "xsfvcp", "xsfvfnrclipxfqf",
			"xsfvfwmaccqqq", "xsfvqmaccdod", "xsfvqmaccqoq", "xsifivecdiscarddlone",
			"xsifivecflushdlone", "xtheadba", "xtheadbb", "xtheadbs", "xtheadcmo",
			"xtheadcondmov", "xtheadfmemidx", "xtheadmac", "xtheadmemidx", "xtheadmempair",
			"xtheadsync", "xtheadvdot", "xventanacondops", "xwchc", "za128rs", "za64rs", "zaamo",
			"zabha", "zacas", "zalrsc", "zama16b", "zawrs", "zba", "zbb", "zbc", "zbkb", "zbkc",
			"zbkx", "zbs", "zca", "zcb", "zcd", "zce", "zcf", "zclsd", "zcmop", "zcmp", "zcmt",
			"zdinx", "zexth-fusion", "zextw-fusion", "zfa", "zfbfmin", "zfh", "zfhmin", "zfinx",
			"zhinx", "zhinxmin", "zic64b", "zicbom", "zicbop", "zicboz", "ziccamoa", "ziccamoc",
			"ziccif", "zicclsm", "ziccrse", "zicntr", "zicond", "zicsr", "zifencei", "zihintntl",
			"zihintpause", "zihpm", "zilsd", "zimop", "zk", "zkn", "zknd", "zkne", "zknh", "zkr",
			"zks", "zksed", "zksh", "zkt", "zmmul", "ztso", "zvbb", "zvbc", "zve32f", "zve32x",
			"zve64d", "zve64f", "zve64x", "zvfbfmin", "zvfbfwma", "zvfh", "zvfhmin", "zvkb",
			"zvkg", "zvkn", "zvknc", "zvkned", "zvkng", "zvknha", "zvknhb", "zvks", "zvksc",
			"zvksed", "zvksg", "zvksh", "zvkt", "zvl1024b", "zvl128b", "zvl16384b", "zvl2048b",
			"zvl256b", "zvl32768b", "zvl32b", "zvl4096b", "zvl512b", "zvl64b", "zvl65536b",
			"zvl8192b",
		};

		// RV64 CPUs with vector (`v`/`zve*`) enabled by default vs integer-only cores (no `f`/`d`/`c`).
		constexpr std::string_view kRiscV64VectorCpus[] = {
			"andes-ax45mpv", "sifive-p470", "sifive-p670", "sifive-p870", "sifive-x280",
			"sifive-x390", "spacemit-x60", "syntacore-scr7", "tt-ascalon-d8",
			"xiangshan-kunminghu",
		};

		constexpr std::string_view kRiscV64IntOnlyCpus[] = {
			"generic", "generic-rv64", "rocket-rv64", "sifive-s21", "sifive-s51",
			"syntacore-scr3-rv64",
		};

		constexpr std::string_view kRiscV64NoCCpus[] = {
			"generic", "generic-rv64", "rocket-rv64",
		};

		// Exact transitive implication sets extracted from LLVM 21's RV64 subtarget tables
		// for every extension touching the RV64 fatal consistency invariants (`f`/`zfinx`,
		// `zvl*b`/`v`+`zve*`, and `zcmp`+`zcmt`+`xqccmp`/`c`+`zcd`+`d`).
		constexpr std::string_view kRiscV64ImpliesF[] = {
			"d", "f", "q", "rva20s64", "rva20u64", "rva22s64", "rva22u64", "rva23s64", "rva23u64",
			"rvb23s64", "rvb23u64", "v", "xandesbfhcvt", "xandesvbfhcvt", "xandesvpackfph",
			"xsfmm32a16f", "xsfmm32a32f", "xsfmm32a8f", "xsfmm64a64f", "xsfvfnrclipxfqf",
			"xsfvfwmaccqqq", "xtheadvdot", "zcd", "zfa", "zfbfmin", "zfh", "zfhmin", "zve32f",
			"zve64d", "zve64f", "zvfbfmin", "zvfbfwma", "zvfh", "zvfhmin",
		};

		constexpr std::string_view kRiscV64ImpliesZfinx[] = {
			"zdinx", "zfinx", "zhinx", "zhinxmin",
		};

		constexpr std::string_view kRiscV64ImpliesVec[] = {
			"experimental-zvbc32e", "experimental-zvkgs", "experimental-zvqdotq", "rva23s64",
			"rva23u64", "v", "xandesvbfhcvt", "xandesvdot", "xandesvsintload", "xsfmm128t",
			"xsfmm16t", "xsfmm32a16f", "xsfmm32a32f", "xsfmm32a8f", "xsfmm32a8i", "xsfmm32t",
			"xsfmm64a64f", "xsfmm64t", "xsfmmbase", "xsfvcp", "xsfvfnrclipxfqf", "xsfvfwmaccqqq",
			"xsfvqmaccdod", "xsfvqmaccqoq", "xtheadvdot", "zvbb", "zvbc", "zve32f", "zve32x",
			"zve64d", "zve64f", "zve64x", "zvfbfmin", "zvfbfwma", "zvfh", "zvfhmin", "zvkb",
			"zvkg", "zvkn", "zvknc", "zvkned", "zvkng", "zvknha", "zvknhb", "zvks", "zvksc",
			"zvksed", "zvksg", "zvksh",
		};

		constexpr std::string_view kRiscV64ImpliesD[] = {
			"d", "q", "rva20s64", "rva20u64", "rva22s64", "rva22u64", "rva23s64", "rva23u64",
			"rvb23s64", "rvb23u64", "v", "xsfmm64a64f", "xtheadvdot", "zcd", "zve64d",
		};

		constexpr std::string_view kRiscV64ImpliesC[] = {
			"c", "rva20s64", "rva20u64", "rva22s64", "rva22u64", "rva23s64", "rva23u64",
			"rvb23s64", "rvb23u64",
		};

		// x86-64 subtarget features that transitively enable SSE2 (and SSE) in LLVM's
		// subtarget DAG, used to model `-sse`/`-sse2` recovery accurately without LLVM.
		constexpr std::string_view kX86ImpliesSse2[] = {
			"aes", "avx", "avx10.1-256", "avx10.1-512", "avx10.2-256", "avx10.2-512", "avx2",
			"avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f",
			"avx512fp16", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni",
			"avx512vp2intersect", "avx512vpopcntdq", "avxifma", "avxneconvert", "avxvnni",
			"avxvnniint16", "avxvnniint8", "f16c", "fma", "fma4", "gfni", "kl", "pclmul", "sha",
			"sha512", "sm3", "sm4", "sse2", "sse3", "sse4.1", "sse4.2", "sse4a", "ssse3", "vaes",
			"vpclmulqdq", "widekl", "xop",
		};

		// Allowed lowercase vendor tokens for canonical 64-bit target triples.
		constexpr std::string_view kAllowedVendors[] = {
			"almalinux", "alpine", "amazon", "amd", "apple", "arch", "arm", "azurelinux", "bios",
			"buildroot", "centos", "clearlinux", "conda", "cros", "debian", "espressif", "fedora",
			"gentoo", "ibm", "intel", "mageia", "mandriva", "mariner", "nixos", "none", "nvidia",
			"oe", "openeuler", "openmandriva", "oracle", "pc", "poky", "portbld", "redhat",
			"rocky", "sifive", "slackware", "suse", "ubuntu", "unknown", "void", "w64", "wrs",
		};

		// CPUs and features introduced in LLVM 21 (absent in LLVM 20). When the loaded
		// LLVM library is major version < 21, rejecting/warning on these prevents LLVM 20
		// fatal errors and raw stderr warnings.
		constexpr std::string_view kAArch64CpusLlvm21Only[] = {
			"apple-a18", "apple-s10", "apple-s6", "apple-s7", "apple-s8", "apple-s9",
			"cortex-a320", "gb10", "olympus",
		};

		constexpr std::string_view kRiscV64CpusLlvm21Only[] = {
			"andes-ax25", "andes-ax45", "andes-ax45mpv", "andes-nx45", "sifive-p870",
			"sifive-x390", "xiangshan-kunminghu",
		};

		constexpr std::string_view kAArch64FeaturesLlvm21Only[] = {
			"a320", "disable-fast-inc-vl", "execute-only", "olympus", "ssve-fexpa",
			"sve-sha3", "sve-sm4", "zcm-fpr32", "zcm-fpr64", "zcm-gpr32", "zcm-gpr64",
		};

		constexpr std::string_view kRiscV64FeaturesLlvm21Only[] = {
			"andes45", "exact-asm", "experimental-p", "experimental-xqccmp", "experimental-xqcibi",
			"experimental-xqcibm", "experimental-xqciio", "experimental-xqcilb",
			"experimental-xqcili", "experimental-xqcilia", "experimental-xqcisim",
			"experimental-xqcisync", "experimental-xrivosvisni", "experimental-xrivosvizip",
			"experimental-xsfmclic", "experimental-xsfsclic", "experimental-zvqdotq",
			"log-vrgather", "prefer-vsetvli-over-read-vlenb", "q", "sdext", "sdtrig",
			"shlcofideleg", "smcntrpmf", "vl-dependent-latency", "xandesbfhcvt", "xandesperf",
			"xandesvbfhcvt", "xandesvdot", "xandesvpackfph", "xandesvsintload", "xmipscbop",
			"xmipscmov", "xsfmm128t", "xsfmm16t", "xsfmm32a16f", "xsfmm32a32f", "xsfmm32a8f",
			"xsfmm32a8i", "xsfmm32t", "xsfmm64a64f", "xsfmm64t", "xsfmmbase", "zclsd",
			"ziccamoc", "zilsd",
		};

		template <std::size_t N>
		bool InSortedTable(const std::string_view (&table)[N], std::string_view key)
		{
			return std::binary_search(std::begin(table), std::end(table), key);
		}

		// Validates user-supplied CPU and `--mattr` feature tokens WITHOUT invoking LLVM.
		// Rejects 32-bit/invalid CPUs and fatal subtarget mode/extension combinations as
		// structured errors, and strips unrecognized user features into deduplicated
		// structured warnings. `llvm_major == 0` means LLVM is not yet loaded (`--check`).
		bool ValidateAndSanitizeUserCpuAndFeatures(
			std::string_view          triple,
			std::string_view          req_cpu,
			std::string_view          req_features,
			unsigned                  llvm_major,
			std::string&              out_cpu,
			std::string&              out_features,
			std::string&              out_error,
			std::vector<std::string>& out_warnings
		)
		{
			out_cpu.assign(req_cpu);
			out_features.clear();
			out_error.clear();
			out_warnings.clear();

			if (triple.find(';') != std::string_view::npos)
			{
				out_error = "target triple `" + std::string(triple)
				          + "` contains invalid metadata delimiter `;`";
				return false;
			}

			const bool is_x86      = IsX86Triple(triple);
			const bool is_arm64    = IsAArch64Triple(triple);
			const bool is_rv64     = IsRISCV64Triple(triple);
			const bool is_wasm64   = IsWasm64Triple(triple);
			const bool pre_llvm_21 = llvm_major > 0 && llvm_major < 21u;

			if (!req_cpu.empty() && req_cpu != "generic" && req_cpu != "native")
			{
				if (is_wasm64)
				{
					out_error = "CPU `" + std::string(req_cpu)
					          + "` is not supported for 64-bit WebAssembly target `"
					          + std::string(triple) + "` (use `generic`)";
					return false;
				}
				if (is_x86)
				{
					if (InSortedTable(kX8632OnlyCpus, req_cpu))
					{
						out_error = "CPU `" + std::string(req_cpu)
						          + "` is a 32-bit x86 processor and cannot be used with 64-bit "
						            "target `"
						          + std::string(triple) + "`";
						return false;
					}
					if (!InSortedTable(kX8664ValidCpus, req_cpu))
					{
						out_error = "CPU `" + std::string(req_cpu)
						          + "` is not a recognized 64-bit x86 processor for target `"
						          + std::string(triple) + "`";
						return false;
					}
				}
				else if (is_rv64)
				{
					const bool looks_rv32 = InSortedTable(kRiscV32OnlyCpus, req_cpu)
					                     || req_cpu.find("rv32") != std::string_view::npos
					                     || req_cpu.rfind("sifive-e", 0) == 0
					                     || req_cpu.rfind("esp32", 0) == 0;
					if (looks_rv32)
					{
						out_error = "CPU `" + std::string(req_cpu)
						          + "` is a 32-bit or non-RV64 RISC-V processor and cannot be "
						            "used with 64-bit target `"
						          + std::string(triple) + "`";
						return false;
					}
					if (!InSortedTable(kRiscV64ValidCpus, req_cpu)
					    || (pre_llvm_21 && InSortedTable(kRiscV64CpusLlvm21Only, req_cpu)))
					{
						out_error = "CPU `" + std::string(req_cpu)
						          + "` is not a recognized 64-bit RISC-V processor for target `"
						          + std::string(triple) + "`";
						return false;
					}
				}
				else if (is_arm64)
				{
					if (!InSortedTable(kAArch64ValidCpus, req_cpu)
					    || (pre_llvm_21 && InSortedTable(kAArch64CpusLlvm21Only, req_cpu)))
					{
						out_warnings.push_back(
							"'" + std::string(req_cpu)
							+ "' is not a recognized processor for this target (ignoring processor)"
						);
						out_cpu = "generic";
					}
				}
			}

			if (req_features.empty())
				return true;

			std::unordered_set<std::string> seen_warned;
			const std::string_view          eff_cpu =
				(req_cpu.empty() || req_cpu == "native") ? std::string_view("generic") : req_cpu;
			const bool cpu_has_v = is_rv64 && InSortedTable(kRiscV64VectorCpus, eff_cpu);
			bool rv_has_e        = false;
			bool rv_has_vec      = cpu_has_v;
			bool rv_has_zvl      = cpu_has_v;
			bool rv_has_f        = is_rv64 && !InSortedTable(kRiscV64IntOnlyCpus, eff_cpu);
			bool rv_has_d        = rv_has_f;
			bool rv_has_c        = is_rv64 && !InSortedTable(kRiscV64NoCCpus, eff_cpu);
			bool rv_has_zcd      = false;
			bool rv_has_zfinx    = false;
			bool rv_has_zcmp     = false;
			bool rv_has_zcmt     = false;
			bool rv_has_xqccmp   = false;
			bool x86_soft_float  = false;
			bool x86_has_sse     = true;
			bool x86_has_sse2    = true;
			bool x86_has_x87     = true;
			bool x86_user_sse    = false;

			std::size_t pos = 0;
			while (pos <= req_features.size())
			{
				const std::size_t comma = req_features.find(',', pos);
				std::string_view  tok =
					comma == std::string_view::npos
						? req_features.substr(pos)
						: req_features.substr(pos, comma - pos);
				if (!tok.empty())
				{
					// LLVM's `LLVMCreateTargetMachine` interprets any feature token without a
					// leading `+` as disabling (and debug LLVM asserts), so require explicit
					// `+` or `-` prefixes on all user-supplied `--mattr` tokens.
					if (tok.front() != '+' && tok.front() != '-')
					{
						out_error = "target feature token `" + std::string(tok)
						          + "` must begin with `+` or `-`";
						return false;
					}
					const bool             enabling = tok.front() == '+';
					const std::string_view name     = tok.substr(1);

					if (is_x86
					    && ((!enabling && (name == "64bit" || name == "64bit-mode"))
					        || (enabling && (name == "32bit-mode" || name == "16bit-mode"))))
					{
						out_error = "target feature `" + std::string(tok)
						          + "` is incompatible with 64-bit x86-64 target `"
						          + std::string(triple) + "`";
						return false;
					}
					if (is_arm64 && enabling
					    && (name.rfind("call-saved-x", 0) == 0 || name.rfind("reserve-x", 0) == 0
					        || name == "reserve-lr-for-ra"))
					{
						out_error = "target feature `" + std::string(tok)
						          + "` alters the AArch64 register/calling-convention ABI and is "
						            "not supported";
						return false;
					}
					if (is_rv64)
					{
						if (enabling && name.rfind("reserve-x", 0) == 0)
						{
							out_error = "target feature `" + std::string(tok)
							          + "` alters the RISC-V register reservation ABI and is not "
							            "supported";
							return false;
						}
						if (!enabling && name == "64bit")
						{
							out_error = "target feature `-64bit` is incompatible with 64-bit "
							            "RISC-V target `"
							          + std::string(triple) + "`";
							return false;
						}
						if (enabling
						    && (name == "32bit" || name == "rvi20u32"
						        || name == "experimental-rvm23u32" || name == "zcf"
						        || name == "zclsd" || name == "zilsd" || name == "xwchc"
						        || (name.rfind("experimental-xqci", 0) == 0)))
						{
							out_error = "target feature `" + std::string(tok)
							          + "` is RV32-only and incompatible with 64-bit RISC-V "
							            "target `"
							          + std::string(triple) + "`";
							return false;
						}
						// Track `experimental-xqccmp` conflict even on pre-LLVM-21 runtimes so
						// `+zcmp,+experimental-xqccmp` fails consistently across LLVM 20 and 21.
						if (name == "experimental-xqccmp")
							rv_has_xqccmp = enabling;
					}

					bool recognized = true;
					if (is_x86)
						recognized = !name.empty() && InSortedTable(kX86KnownFeatures, name);
					else if (is_arm64)
						recognized = !name.empty() && InSortedTable(kAArch64KnownFeatures, name)
						          && !(pre_llvm_21
						               && InSortedTable(kAArch64FeaturesLlvm21Only, name));
					else if (is_rv64)
						recognized = !name.empty() && InSortedTable(kRiscV64KnownFeatures, name)
						          && !(pre_llvm_21
						               && InSortedTable(kRiscV64FeaturesLlvm21Only, name));
					else if (is_wasm64)
						recognized = false;

					if (recognized)
					{
						if (is_x86)
						{
							if (enabling)
							{
								if (name == "soft-float")
									x86_soft_float = true;
								else if (name == "sse")
								{
									x86_has_sse  = true;
									x86_user_sse = true;
								}
								else if (InSortedTable(kX86ImpliesSse2, name))
								{
									x86_has_sse  = true;
									x86_has_sse2 = true;
									x86_user_sse = true;
								}
								else if (name == "x87")
									x86_has_x87 = true;
							}
							else
							{
								if (name == "soft-float")
									x86_soft_float = false;
								else if (name == "sse")
								{
									x86_has_sse  = false;
									x86_has_sse2 = false;
									x86_user_sse = false;
								}
								else if (name == "sse2")
									x86_has_sse2 = false;
								else if (name == "x87")
									x86_has_x87 = false;
							}
						}
						if (is_rv64)
						{
							if (enabling)
							{
								if (name == "e")
									rv_has_e = true;
								if (InSortedTable(kRiscV64ImpliesF, name))
									rv_has_f = true;
								if (InSortedTable(kRiscV64ImpliesZfinx, name))
									rv_has_zfinx = true;
								if (InSortedTable(kRiscV64ImpliesVec, name))
								{
									rv_has_vec = true;
									rv_has_zvl = true;
								}
								if (name.rfind("zvl", 0) == 0 && name.back() == 'b')
									rv_has_zvl = true;
								if (InSortedTable(kRiscV64ImpliesD, name))
									rv_has_d = true;
								if (InSortedTable(kRiscV64ImpliesC, name))
									rv_has_c = true;
								if (name == "zcd")
									rv_has_zcd = true;
								if (name == "zcmp")
									rv_has_zcmp = true;
								if (name == "zcmt")
									rv_has_zcmt = true;
								if (name == "zce")
								{
									rv_has_zcmp = true;
									rv_has_zcmt = true;
								}
								if (name == "experimental-xqccmp")
									rv_has_xqccmp = true;
							}
							else
							{
								// Exact transitive disable transitions matching LLVM's
								// `SubtargetFeatures::ToggleFeature` TableGen dependency DAG.
								// Note: `-zca` leaves `c` enabled conservatively because LLVM 20
								// does not make `c` depend transitively on `zca` (use `-c` to
								// disable `c` portably across LLVM 20 and LLVM 21).
								if (name == "zicsr")
								{
									rv_has_vec   = false;
									rv_has_f     = false;
									rv_has_d     = false;
									rv_has_zcd   = false;
									rv_has_zfinx = false;
									rv_has_zcmt  = false;
								}
								else if (name == "zve32x")
								{
									rv_has_vec = false;
								}
								else if (name == "zvl32b")
								{
									rv_has_zvl = false;
									rv_has_vec = false;
								}
								else if (name == "f")
								{
									rv_has_f   = false;
									rv_has_d   = false;
									rv_has_zcd = false;
								}
								else if (name == "d")
								{
									rv_has_d   = false;
									rv_has_zcd = false;
								}
								else if (name == "c")
								{
									rv_has_c = false;
								}
								else if (name == "zcd")
								{
									rv_has_zcd = false;
								}
								else if (name == "zca")
								{
									rv_has_zcd    = false;
									rv_has_zcmp   = false;
									rv_has_zcmt   = false;
									rv_has_xqccmp = false;
								}
								else if (name == "zfinx")
								{
									rv_has_zfinx = false;
								}
								else if (name == "zcmp")
								{
									rv_has_zcmp = false;
								}
								else if (name == "zcmt")
								{
									rv_has_zcmt = false;
								}
								else if (name == "e")
								{
									rv_has_e = false;
								}
								else if (name == "experimental-xqccmp")
								{
									rv_has_xqccmp = false;
								}
							}
						}
						if (!out_features.empty())
							out_features.push_back(',');
						out_features.append(tok.data(), tok.size());
					}
					else
					{
						const std::string tok_str(tok);
						if (seen_warned.insert(tok_str).second)
							out_warnings.push_back(
								"'" + tok_str
								+ "' is not a recognized feature for this target (ignoring feature)"
							);
					}
				}
				if (comma == std::string_view::npos)
					break;
				pos = comma + 1;
			}

			if (is_x86 && x86_soft_float && x86_user_sse)
			{
				out_error = "target feature `+soft-float` on 64-bit x86-64 target `"
				          + std::string(triple)
				          + "` cannot be combined with hardware SSE/AVX extensions";
				return false;
			}
			if (is_x86 && x86_soft_float)
			{
				// LLVM's X86 backend requires SSE/x87 to be disabled alongside `+soft-float`
				// (leaving `HasSSE2 && UseSoftFloat` triggers crashes during vector legalization).
				if (x86_has_sse || x86_has_sse2)
				{
					if (!out_features.empty())
						out_features.push_back(',');
					out_features += "-sse";
				}
				if (x86_has_x87)
				{
					if (!out_features.empty())
						out_features.push_back(',');
					out_features += "-x87";
				}
			}
			if (is_x86 && !x86_soft_float && (!x86_has_sse || !x86_has_sse2)
			    && (x86_has_x87 || x86_has_sse))
			{
				out_error = "disabling SSE/SSE2 on 64-bit x86-64 target `" + std::string(triple)
				          + "` without `+soft-float` or `-sse,-x87` produces an unsupported "
				            "floating-point ABI";
				return false;
			}
			if (is_rv64)
			{
				if (rv_has_e && rv_has_vec)
				{
					out_error = "RISC-V `e` (`lp64e`) extension cannot be combined with vector "
					            "extensions (`+v`/`+zve*`)";
					return false;
				}
				if (rv_has_zvl && !rv_has_vec)
				{
					out_error = "RISC-V `zvl*b` feature requires `+v` or `+zve*` extension to "
					            "also be specified";
					return false;
				}
				if (rv_has_f && rv_has_zfinx)
				{
					out_error = "RISC-V `f` and `zfinx` extensions are incompatible";
					return false;
				}
				if (rv_has_zcmp && rv_has_xqccmp)
				{
					out_error =
						"RISC-V `zcmp` and `experimental-xqccmp` extensions are incompatible";
					return false;
				}
				if ((rv_has_zcmp || rv_has_zcmt || rv_has_xqccmp) && rv_has_d
				    && (rv_has_c || rv_has_zcd))
				{
					out_error = "RISC-V `zcmp`/`zcmt`/`xqccmp` extension is incompatible with "
					            "`c`/`zcd` when `d` extension is enabled";
					return false;
				}
			}
			return true;
		}

		std::string NormalizeWithLLVM(std::string_view raw_triple)
		{
			std::string input(raw_triple);
			if (input.empty())
			{
				char* def = LLVM().LLVMGetDefaultTargetTriple();
				input     = def == nullptr ? std::string{} : std::string(def);
				if (def)
					LLVM().LLVMDisposeMessage(def);
			}
			if (input.empty())
				return input;
			char*       norm = LLVM().LLVMNormalizeTargetTriple(input.c_str());
			std::string out  = norm == nullptr ? input : std::string(norm);
			if (norm)
				LLVM().LLVMDisposeMessage(norm);
			return out;
		}

		// Single authoritative CPU & target-feature resolver shared by `ProbeTargetConfig`
		// and `LLVMCodeGenerator::ConfigureTarget`. Expects already-validated user CPU and
		// user features (`raw_req_features_empty` reflects whether the caller omitted `--mattr`).
		void ResolveTargetCpuAndFeatures(
			const std::string& normalized_triple,
			bool               triple_was_empty,
			bool               implicit_default_cpu,
			bool               raw_req_features_empty,
			std::string_view   sanitized_cpu,
			std::string_view   sanitized_features,
			std::string&       out_cpu,
			std::string&       out_features
		)
		{
			out_cpu.assign(sanitized_cpu);
			out_features.assign(sanitized_features);
			if (out_cpu == "native")
			{
				const std::string host_norm = NormalizeWithLLVM("");
				const bool matches_host     = triple_was_empty || normalized_triple == host_norm;
				if (matches_host)
				{
					if (char* host_cpu = LLVM().LLVMGetHostCPUName())
					{
						out_cpu = host_cpu;
						LLVM().LLVMDisposeMessage(host_cpu);
					}
					else
					{
						out_cpu = "generic";
					}
					if (out_features.empty() && raw_req_features_empty)
					{
						if (char* host_feats = LLVM().LLVMGetHostCPUFeatures())
						{
							out_features = host_feats;
							LLVM().LLVMDisposeMessage(host_feats);
						}
					}
				}
				else
				{
					out_cpu = "generic";
				}
			}
			if (IsRISCV64Triple(normalized_triple))
			{
				// Only inject Clang-compatible default ISA extensions when the caller
				// omitted `--mcpu` (leaving the `"generic"` placeholder) and `--mattr`.
				// Preserve explicit `--mcpu=generic-rv64` (RV64I, `lp64`, `e_flags=0x0`)
				// and named CPUs untouched so cross-language linking with Clang matches.
				if (out_cpu.empty() || out_cpu == "generic")
					out_cpu = "generic-rv64";
				// Inject Clang-compatible default ISA extensions whenever the caller omitted
				// `--mcpu` and passed no recognized `--mattr` overrides (so ignored bogus
				// feature flags never silently downgrade `lp64d` to `lp64`).
				if (implicit_default_cpu && out_features.empty())
				{
					if (IsRiscV64HostedDoubleFloatTarget(normalized_triple))
						out_features = "+m,+a,+f,+d,+c";
					else
						out_features = "+m,+a,+c";
				}
			}
		}

		bool IsDarwinOs(std::string_view os)
		{
			return os == "darwin" || os == "ios" || os == "tvos" || os == "watchos"
			    || os == "xros";
		}

		bool IsDarwinTargetTriple(std::string_view triple)
		{
			const CanonicalTargetTriple parsed = ParseCanonicalTargetTriple(triple, true);
			return parsed.valid && IsDarwinOs(parsed.os);
		}

		void InspectObjectBytesFormatAndAbi(
			const std::uint8_t* bytes,
			std::size_t         size,
			std::string_view    normalized_triple,
			std::string&        out_format,
			std::string&        out_abi
		)
		{
			out_format.clear();
			out_abi.clear();
			if (bytes == nullptr || size < 4u)
				return;

			// 1. ELF64 (little-endian or big-endian)
			if (size >= 64u && bytes[0] == 0x7fu && bytes[1] == 'E' && bytes[2] == 'L'
			    && bytes[3] == 'F' && bytes[4] == 2u && (bytes[5] == 1u || bytes[5] == 2u))
			{
				out_format    = "elf";
				const bool be = bytes[5] == 2u;
				auto rd16     = [&](std::size_t off) -> std::uint16_t
				{
					if (be)
						return static_cast<std::uint16_t>(
							(static_cast<std::uint16_t>(bytes[off]) << 8u) | bytes[off + 1]
						);
					return static_cast<std::uint16_t>(
						bytes[off] | (static_cast<std::uint16_t>(bytes[off + 1]) << 8u)
					);
				};
				auto rd32 = [&](std::size_t off) -> std::uint32_t
				{
					if (be)
						return (static_cast<std::uint32_t>(bytes[off]) << 24u)
						     | (static_cast<std::uint32_t>(bytes[off + 1]) << 16u)
						     | (static_cast<std::uint32_t>(bytes[off + 2]) << 8u)
						     | static_cast<std::uint32_t>(bytes[off + 3]);
					return static_cast<std::uint32_t>(bytes[off])
					     | (static_cast<std::uint32_t>(bytes[off + 1]) << 8u)
					     | (static_cast<std::uint32_t>(bytes[off + 2]) << 16u)
					     | (static_cast<std::uint32_t>(bytes[off + 3]) << 24u);
				};
				const std::uint16_t e_machine = rd16(18u);
				if (e_machine == 243u)  // EM_RISCV
				{
					const std::uint32_t e_flags = rd32(48u);
					if ((e_flags & 0x8u) != 0u)
						out_abi = "lp64e";
					else if ((e_flags & 0x6u) == 0x4u)
						out_abi = "lp64d";
					else if ((e_flags & 0x6u) == 0x2u)
						out_abi = "lp64f";
					else if ((e_flags & 0x6u) == 0x6u)
						out_abi = "lp64q";
					else
						out_abi = "lp64";
				}
				else if (e_machine == 62u)  // EM_X86_64
				{
					out_abi = IsWindowsTriple(normalized_triple) ? "win64" : "sysv64";
				}
				else if (e_machine == 183u)  // EM_AARCH64
				{
					out_abi = IsWindowsTriple(normalized_triple)
					            ? "win64"
					            : (IsDarwinTargetTriple(normalized_triple) ? "aapcs64-darwin"
					                                                       : "aapcs64");
				}
				return;
			}

			// 2. Mach-O 64 (little-endian MH_MAGIC_64 or big-endian MH_CIGAM_64)
			if ((bytes[0] == 0xcfu && bytes[1] == 0xfau && bytes[2] == 0xedu && bytes[3] == 0xfeu)
			    || (bytes[0] == 0xfeu && bytes[1] == 0xedu && bytes[2] == 0xfau
			        && bytes[3] == 0xcfu))
			{
				out_format = "macho";
				if (IsWindowsTriple(normalized_triple))
					out_abi = "win64";
				else if (IsAArch64Triple(normalized_triple))
					out_abi =
						IsDarwinTargetTriple(normalized_triple) ? "aapcs64-darwin" : "aapcs64";
				else if (IsX86Triple(normalized_triple))
					out_abi = "sysv64";
				return;
			}

			// 3. WebAssembly 64-bit relocatable object (`\0asm` version 1)
			if (size >= 8u && bytes[0] == 0x00u && bytes[1] == 0x61u && bytes[2] == 0x73u
			    && bytes[3] == 0x6du && bytes[4] == 0x01u && bytes[5] == 0x00u
			    && bytes[6] == 0x00u && bytes[7] == 0x00u)
			{
				if (IsWasm64Triple(normalized_triple))
				{
					out_format = "wasm";
					out_abi    = "wasm64-lp64";
				}
				return;
			}

			// 4. PE/COFF relocatable object (AMD64 = 0x8664, ARM64 = 0xAA64)
			const std::uint16_t coff_machine = static_cast<std::uint16_t>(
				bytes[0] | (static_cast<std::uint16_t>(bytes[1]) << 8u)
			);
			if (coff_machine == 0x8664u || coff_machine == 0xaa64u)
			{
				out_format = "coff";
				out_abi    = "win64";
				return;
			}
		}

		std::optional<std::vector<std::string>> ReadElf64UndefinedSymbolsFromBytes(
			const std::uint8_t* bytes,
			std::size_t         size
		)
		{
			if (bytes == nullptr || size < 64u || bytes[0] != 0x7fu || bytes[1] != 'E'
			    || bytes[2] != 'L' || bytes[3] != 'F' || bytes[4] != 2u
			    || (bytes[5] != 1u && bytes[5] != 2u))
				return std::nullopt;
			const bool is_be = bytes[5] == 2u;

			auto rd16 = [&](std::size_t off) -> std::uint16_t
			{
				if (is_be)
					return static_cast<std::uint16_t>(
						(static_cast<std::uint16_t>(bytes[off]) << 8u) | bytes[off + 1]
					);
				return static_cast<std::uint16_t>(bytes[off])
				     | static_cast<std::uint16_t>(static_cast<std::uint16_t>(bytes[off + 1]) << 8u);
			};
			auto rd32 = [&](std::size_t off) -> std::uint32_t
			{
				if (is_be)
					return (static_cast<std::uint32_t>(bytes[off]) << 24u)
					     | (static_cast<std::uint32_t>(bytes[off + 1]) << 16u)
					     | (static_cast<std::uint32_t>(bytes[off + 2]) << 8u)
					     | static_cast<std::uint32_t>(bytes[off + 3]);
				return static_cast<std::uint32_t>(bytes[off])
				     | (static_cast<std::uint32_t>(bytes[off + 1]) << 8u)
				     | (static_cast<std::uint32_t>(bytes[off + 2]) << 16u)
				     | (static_cast<std::uint32_t>(bytes[off + 3]) << 24u);
			};
			auto rd64 = [&](std::size_t off) -> std::uint64_t
			{
				std::uint64_t v = 0;
				if (is_be)
				{
					for (unsigned i = 0; i < 8u; ++i)
						v = (v << 8u) | static_cast<std::uint64_t>(bytes[off + i]);
				}
				else
				{
					for (unsigned i = 0; i < 8u; ++i)
						v |= static_cast<std::uint64_t>(bytes[off + i]) << (i * 8u);
				}
				return v;
			};

			if (rd16(16u) != 1u)  // ET_REL
				return std::nullopt;
			const std::uint64_t shoff   = rd64(40u);
			const std::uint16_t shentsz = rd16(58u);
			const std::uint16_t shnum   = rd16(60u);
			if (shentsz < 64u || shnum == 0u || shoff > size
			    || static_cast<std::uint64_t>(shnum) * shentsz > size - shoff)
				return std::nullopt;

			std::unordered_set<std::string> undef_set;
			bool                            saw_symtab = false;
			for (std::uint16_t si = 0; si < shnum; ++si)
			{
				const std::size_t sh_off =
					static_cast<std::size_t>(shoff + static_cast<std::uint64_t>(si) * shentsz);
				if (rd32(sh_off + 4u) != 2u)  // SHT_SYMTAB
					continue;
				saw_symtab                    = true;
				const std::uint64_t sym_off   = rd64(sh_off + 24u);
				const std::uint64_t sym_size  = rd64(sh_off + 32u);
				const std::uint32_t str_idx   = rd32(sh_off + 40u);
				const std::uint64_t sym_entsz = rd64(sh_off + 56u);
				if (sym_entsz < 24u || (sym_size % sym_entsz) != 0u || str_idx >= shnum
				    || sym_off > size || sym_size > size - sym_off)
					return std::nullopt;
				const std::size_t str_sh_off = static_cast<std::size_t>(
					shoff + static_cast<std::uint64_t>(str_idx) * shentsz
				);
				if (rd32(str_sh_off + 4u) != 3u)  // SHT_STRTAB
					return std::nullopt;
				const std::uint64_t str_off  = rd64(str_sh_off + 24u);
				const std::uint64_t str_size = rd64(str_sh_off + 32u);
				if (str_off > size || str_size > size - str_off)
					return std::nullopt;

				const std::size_t count = static_cast<std::size_t>(sym_size / sym_entsz);
				for (std::size_t i = 1; i < count; ++i)
				{
					const std::size_t ent_off = static_cast<std::size_t>(
						sym_off + static_cast<std::uint64_t>(i) * sym_entsz
					);
					const std::uint32_t st_name  = rd32(ent_off + 0u);
					const std::uint8_t  st_info  = bytes[ent_off + 4u];
					const std::uint16_t st_shndx = rd16(ent_off + 6u);
					const std::uint8_t  st_type  = static_cast<std::uint8_t>(st_info & 0x0fu);
					if (st_shndx != 0u || st_type == 3u || st_type == 4u || st_name == 0u)
						continue;
					if (st_name >= str_size)
						return std::nullopt;
					const char*       start = reinterpret_cast<const char*>(bytes + str_off + st_name);
					const std::size_t avail = static_cast<std::size_t>(str_size - st_name);
					std::size_t       len   = 0;
					while (len < avail && start[len] != '\0')
						++len;
					if (len == avail)
						return std::nullopt;
					if (len > 0)
						undef_set.emplace(start, len);
				}
			}
			if (!saw_symtab)
				return std::nullopt;
			std::vector<std::string> undefs(undef_set.begin(), undef_set.end());
			std::sort(undefs.begin(), undefs.end());
			return undefs;
		}

		void SilentDiagnosticHandler(LLVMDiagnosticInfoRef, void*) {}

		void CollectorDiagnosticHandler(LLVMDiagnosticInfoRef info, void* user_data)
		{
			if (!info || !user_data)
				return;
			const LLVMDiagnosticSeverity sev = LLVM().LLVMGetDiagInfoSeverity(info);
			if (sev != LLVMDSError && sev != LLVMDSWarning)
				return;
			char* msg = LLVM().LLVMGetDiagInfoDescription(info);
			if (!msg)
				return;
			auto* diags = static_cast<std::vector<Diagnostic>*>(user_data);
			diags->push_back(Diagnostic{
				sev == LLVMDSError ? DiagnosticSeverity::Error : DiagnosticSeverity::Warning,
				DiagnosticPhase::CodeGenerator,
				SourceSpan{},
				std::string(msg),
				{},
			});
			LLVM().LLVMDisposeMessage(msg);
		}

		int g_fatal_json_fd = -1;

		void JsonLLVMFatalHandler(const char* reason)
		{
			if (g_fatal_json_fd >= 0)
			{
				std::ostringstream out;
				out.imbue(std::locale::classic());
				const std::vector<Diagnostic> diags{Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::CodeGenerator,
					SourceSpan{},
					std::string("LLVM fatal error: ") + (reason ? reason : "unknown fatal error"),
					{},
				}};
				out << "{\"ok\":false,\"diagnostics\":";
				AppendDiagnosticsJsonArray(out, diags, "rheniumc");
				out << "}\n";
				const std::string payload = out.str();
#if !defined(_WIN32)
				std::size_t written = 0;
				while (written < payload.size())
				{
					const ssize_t n =
						::write(g_fatal_json_fd, payload.data() + written, payload.size() - written);
					if (n <= 0)
						break;
					written += static_cast<std::size_t>(n);
				}
#else
				std::size_t written = 0;
				while (written < payload.size())
				{
					const unsigned chunk = static_cast<unsigned>(
						std::min<std::size_t>(payload.size() - written, 0x7fffffffu)
					);
					const int n = ::_write(g_fatal_json_fd, payload.data() + written, chunk);
					if (n <= 0)
						break;
					written += static_cast<std::size_t>(n);
				}
#endif
			}
			std::_Exit(1);
		}

		using ContextPtr            = std::unique_ptr<LLVMOpaqueContext, ContextDisposer>;
		using ModulePtr             = std::unique_ptr<LLVMOpaqueModule, ModuleDisposer>;
		using BuilderPtr            = std::unique_ptr<LLVMOpaqueBuilder, BuilderDisposer>;
		using DIBuilderPtr          = std::unique_ptr<LLVMOpaqueDIBuilder, DIBuilderDisposer>;
		using TargetMachinePtr      = std::unique_ptr<LLVMOpaqueTargetMachine, TargetMachineDisposer>;
		using TargetDataPtr         = std::unique_ptr<LLVMOpaqueTargetData, TargetDataDisposer>;
		using PassBuilderOptionsPtr =
			std::unique_ptr<LLVMOpaquePassBuilderOptions, PassBuilderOptionsDisposer>;

		__extension__ using Int128  = __int128;
		__extension__ using UInt128 = unsigned __int128;

		std::uint64_t MaskBits(std::uint64_t value, std::uint32_t width)
		{
			return width >= 64 ? value : (value & ((std::uint64_t{1} << width) - 1));
		}

		std::int64_t SignExtendBits(std::uint64_t value, std::uint32_t width)
		{
			const std::uint64_t masked = MaskBits(value, width);
			if (width >= 64)
				return static_cast<std::int64_t>(masked);
			const std::uint64_t sign_bit = std::uint64_t{1} << (width - 1);
			if ((masked & sign_bit) == 0)
				return static_cast<std::int64_t>(masked);
			const std::uint64_t extended = masked | (~std::uint64_t{0} << width);
			return static_cast<std::int64_t>(extended);
		}

		bool IsTerminated(LLVMBuilderRef builder)
		{
			LLVMBasicBlockRef block = LLVM().LLVMGetInsertBlock(builder);
			return block != nullptr && LLVM().LLVMGetBasicBlockTerminator(block) != nullptr;
		}

		class Backend
		{
		public:
			Backend(const Module& ast, const SemanticModel& semantics, LLVMCodegenOptions options)
				: m_ast(ast)
				, m_semantics(semantics)
				, m_options(std::move(options))
				, m_context(LLVM().LLVMContextCreate())
				, m_module(
					  LLVM().LLVMModuleCreateWithNameInContext(
						  m_options.module_name.c_str(),
						  m_context.get()
					  )
				  )
				, m_builder(LLVM().LLVMCreateBuilderInContext(m_context.get()))
			{
				LLVM().LLVMContextSetDiagnosticHandler(
					m_context.get(), &CollectorDiagnosticHandler, &m_diagnostics
				);
			}

			LLVMCodegenResult Run(const std::optional<std::string>& object_path)
			{
				LLVMCodegenResult result;
				if (!m_semantics.type_checked || !m_semantics.proof_checked
				    || !m_semantics.proof_complete)
				{
					AddError(
						SourceSpan{},
						"refusing LLVM emission because safety proof is incomplete",
						"type checking and the prover must complete without an unresolved "
						"obligation"
					);
					result.diagnostics = std::move(m_diagnostics);
					return result;
				}
				if (!ConfigureTarget(result))
					return result;
				if (!ValidateForeignTarget())
				{
					result.target_triple = m_triple;
					result.diagnostics   = std::move(m_diagnostics);
					return result;
				}
				DeclareStructs();
				DeclareGlobals();
				DeclareFunctions();
				if (!HasErrors(m_diagnostics) && m_options.debug_info)
					InitializeDebugInfo();
				if (!HasErrors(m_diagnostics))
				{
					EmitFunctions();
					if (!HasErrors(m_diagnostics) && m_options.checked_exports)
						EmitCheckedExportWrappers();
					// Ensure EVERY generated function definition (user functions, checked-export
					// wrappers, and compiler-emitted helpers like __rhenium_pext64/__rhenium_clmul64/
					// __rhenium_cpu_features) carries `noredzone` on bare-metal x86-64.
					if (!HasErrors(m_diagnostics) && IsX86Target() && IsBareMetalTarget())
					{
						for (LLVMValueRef fn = LLVM().LLVMGetFirstFunction(m_module.get());
						     fn != nullptr;
						     fn = LLVM().LLVMGetNextFunction(fn))
						{
							if (LLVM().LLVMGetFirstBasicBlock(fn) != nullptr)
								AddAttribute(fn, LLVMAttributeFunctionIndex, "noredzone");
						}
					}
				}
				if (m_di_builder)
					LLVM().LLVMDIBuilderFinalize(m_di_builder.get());
				if (!HasErrors(m_diagnostics))
				{
					VerifyModule("LLVM module verification failed");
				}
				const OptLevel opt_level    = m_options.EffectiveOptLevel();
				const bool     is_optimized = opt_level != OptLevel::O0;
				std::string    pre_opt_ir;
				if (!HasErrors(m_diagnostics) && is_optimized)
				{
					if (m_options.verify_translation)
					{
						char* pre_ir = LLVM().LLVMPrintModuleToString(m_module.get());
						if (pre_ir)
						{
							pre_opt_ir = pre_ir;
							LLVM().LLVMDisposeMessage(pre_ir);
						}
					}
					const char* pass_pipeline = "default<O2>";
					switch (opt_level)
					{
						case OptLevel::O0: pass_pipeline = "default<O0>"; break;
						case OptLevel::O1: pass_pipeline = "default<O1>"; break;
						case OptLevel::O2: pass_pipeline = "default<O2>"; break;
						case OptLevel::O3: pass_pipeline = "default<O3>"; break;
						case OptLevel::Os: pass_pipeline = "default<Os>"; break;
						case OptLevel::Oz: pass_pipeline = "default<Oz>"; break;
					}
					PassBuilderOptionsPtr pass_options(LLVM().LLVMCreatePassBuilderOptions());
					if (LLVMErrorRef pass_error = LLVM().LLVMRunPasses(
							m_module.get(),
							pass_pipeline,
							m_target_machine.get(),
							pass_options.get()
						))
					{
						char* message = LLVM().LLVMGetErrorMessage(pass_error);
						AddError(
							SourceSpan{},
							"LLVM optimization pipeline failed",
							message == nullptr ? std::string{} : std::string(message)
						);
						if (message)
							LLVM().LLVMDisposeErrorMessage(message);
					}
					else
					{
						if (opt_level == OptLevel::O2 || opt_level == OptLevel::O3)
							UnsinkConstantStepLoopUpdates();
						VerifyModule("LLVM optimized module verification failed");
					}
				}
				if (!HasErrors(m_diagnostics))
				{
					char* ir = LLVM().LLVMPrintModuleToString(m_module.get());
					if (ir)
					{
						result.llvm_ir = ir;
						LLVM().LLVMDisposeMessage(ir);
					}
					if (is_optimized && m_options.verify_translation && !pre_opt_ir.empty())
					{
						TranslationValidationResult tv = ValidateLLVMTranslation(
							pre_opt_ir,
							result.llvm_ir,
							m_options.translation_validation
						);
						for (const Diagnostic& d: tv.diagnostics)
							m_diagnostics.push_back(d);
						result.translation_validation = std::move(tv);
					}
					if (!HasErrors(m_diagnostics) && object_path)
					{
						// Emit to an in-memory LLVM buffer first so object ABI, format, and
						// ELF64 undefined symbols are inspected without ever reopening the
						// destination path (safe for non-seekable pipes like `/dev/stdout`
						// across ELF, Mach-O, and COFF).
						char*               error = nullptr;
						LLVMMemoryBufferRef buf   = nullptr;
						if (LLVM().LLVMTargetMachineEmitToMemoryBuffer(
								m_target_machine.get(),
								m_module.get(),
								LLVMObjectFile,
								&error,
								&buf
							)
						        != 0
						    || buf == nullptr)
						{
							AddError(
								SourceSpan{},
								"LLVM failed to emit an object file",
								error == nullptr ? std::string{} : std::string(error)
							);
						}
						else if (!HasErrors(m_diagnostics))
						{
							const auto* data = reinterpret_cast<const std::uint8_t*>(
								LLVM().LLVMGetBufferStart(buf)
							);
							const std::size_t sz = LLVM().LLVMGetBufferSize(buf);
							InspectObjectBytesFormatAndAbi(
								data, sz, m_triple, result.object_format, result.target_abi
							);
							if (m_options.explain_codegen)
								result.object_undefined_symbols =
									ReadElf64UndefinedSymbolsFromBytes(data, sz);

							std::ofstream out(*object_path, std::ios::binary);
							if (!out)
							{
								AddError(
									SourceSpan{},
									"failed to open object output `" + *object_path + "`",
									std::strerror(errno)
								);
							}
							else
							{
								if (sz > 0)
									out.write(
										reinterpret_cast<const char*>(data),
										static_cast<std::streamsize>(sz)
									);
								out.flush();
								out.close();
								if (!out)
								{
									AddError(
										SourceSpan{},
										"failed to write object output `" + *object_path + "`",
										std::strerror(errno)
									);
								}
								else
								{
									result.object_emitted = true;
								}
							}
							LLVM().LLVMDisposeMemoryBuffer(buf);
						}
						else
						{
							LLVM().LLVMDisposeMemoryBuffer(buf);
						}
						if (error)
							LLVM().LLVMDisposeMessage(error);
					}
				}
				result.target_triple     = m_triple;
				result.resolved_cpu      = m_resolved_cpu;
				result.resolved_features = m_resolved_features;
				if (m_target_machine && !HasErrors(m_diagnostics)
				    && (result.target_abi.empty() || !IsRISCV64Target()))
				{
					const TargetProbeResult probe = ProbeTargetConfig(
						m_options.target_triple, m_options.cpu, m_options.features
					);
					if (!probe.target_abi.empty())
						result.target_abi = probe.target_abi;
					if (result.object_format.empty() && !probe.object_format.empty())
						result.object_format = probe.object_format;
				}
				result.diagnostics = std::move(m_diagnostics);
				return result;
			}

		private:
			void VerifyModule(const std::string& message)
			{
				char* verification_message = nullptr;
				if (LLVM().LLVMVerifyModule(
						m_module.get(),
						LLVMReturnStatusAction,
						&verification_message
					)
				    != 0)
				{
					AddError(
						SourceSpan{},
						message,
						verification_message == nullptr ? std::string{}
														: std::string(verification_message)
					);
				}
				if (verification_message)
					LLVM().LLVMDisposeMessage(verification_message);
			}

			bool ValidateForeignTarget()
			{
				const CanonicalTargetTriple parsed = ParseCanonicalTargetTriple(m_triple);
				const bool                  lp64_supported =
					parsed.valid && (parsed.os == "linux" || IsDarwinOs(parsed.os));
				for (const auto& declaration: m_ast.declarations)
					if (declaration->function
					    && declaration->function->export_linkage == ExportLinkage::Cxx
					    && !lp64_supported)
					{
						AddError(
							declaration->function->span,
							"C++ exports currently require a 64-bit Linux or macOS LP64 target",
							"the GCC/Clang Itanium mangler does not yet model `usize` and "
							"`isize` on `"
								+ m_triple + "`"
						);
						return false;
					}
				if (!ValidateSemanticModelForTarget(m_semantics, m_triple, m_diagnostics))
					return false;
				return true;
			}

			std::string NativeFunctionSymbolName(const FunctionSymbol& symbol) const
			{
				if (symbol.export_linkage == ExportLinkage::Cxx)
				{
					const std::string_view origin =
						symbol.origin_module.empty() ? std::string_view(m_ast.name)
						                             : std::string_view(symbol.origin_module);
					return ForeignSymbolName(origin, symbol, m_triple, &m_semantics);
				}
				return symbol.link_name;
			}

			struct Value
			{
				Type         type;
				LLVMValueRef value        = nullptr;
				LLVMValueRef address      = nullptr;
				LLVMValueRef length       = nullptr;
				LLVMValueRef tail_end_ptr = nullptr;
			};

			struct Local
			{
				Type                                            type;
				LLVMValueRef                                    address          = nullptr;
				LLVMValueRef                                    pointer          = nullptr;
				LLVMValueRef                                    length           = nullptr;
				const void*                                     symbol           = nullptr;
				bool                                            is_const         = false;
				bool                                            is_range_element = false;
				std::string                                     range_global_key;
				std::optional<std::uint64_t>                    const_u64_value;
				const Expr*                                     const_init_expr        = nullptr;
				bool                                            const_init_in_wrapping = false;
				bool                                            is_tail_slice          = false;
				const void*                                     tail_symbol            = nullptr;
				LLVMValueRef                                    tail_init_ptr          = nullptr;
				LLVMValueRef                                    tail_init_len          = nullptr;
				LLVMValueRef                                    tail_end_ptr           = nullptr;
				LLVMValueRef                                    tail_init_store        = nullptr;
				std::unordered_map<std::uint64_t, LLVMValueRef> tail_limits;
				bool                                            is_index_cursor        = false;
				bool                                            index_cursor_is_const  = false;
				const void*                                     index_cursor_slice_sym = nullptr;
				LLVMValueRef                                    index_cursor_base_ptr  = nullptr;
				LLVMValueRef                                    index_cursor_len       = nullptr;
			};

			struct ConstArrayRangeInfo
			{
				bool                       is_signed = false;
				std::uint32_t              bit_width = 0;
				Int128                     min_val   = 0;
				Int128                     max_val   = 0;
				std::vector<std::uint64_t> u64_values;
			};

			struct Cleanup
			{
				enum class Kind : std::uint8_t
				{
					Free,
					Defer,
				};

				Kind          kind               = Kind::Free;
				LLVMValueRef  pointer            = nullptr;
				const Stmt*   defer_body         = nullptr;
				std::size_t   declaration_offset = 0;
				std::uint32_t wrapping_depth     = 0;
			};

			struct Scope
			{
				SourceSpan                             span;
				std::unordered_map<std::string, Local> locals;
				std::vector<Cleanup>                   cleanups;
				LLVMMetadataRef                        di_scope = nullptr;
			};

			struct BranchTarget
			{
				LLVMBasicBlockRef block       = nullptr;
				std::size_t       scope_depth = 0;
				LLVMMetadataRef   loop_md     = nullptr;
			};

			enum class BranchHint : std::uint8_t
			{
				None,
				Likely,
				Unlikely,
			};

			static constexpr std::uint32_t kBranchWeightHot  = 2000;
			static constexpr std::uint32_t kBranchWeightCold = 1;

			static BranchHint FlipBranchHint(BranchHint hint)
			{
				if (hint == BranchHint::Likely)
					return BranchHint::Unlikely;
				if (hint == BranchHint::Unlikely)
					return BranchHint::Likely;
				return BranchHint::None;
			}

			bool ConfigureTarget(LLVMCodegenResult& result)
			{
				CanonicalTargetTriple raw_parsed;
				if (!m_options.target_triple.empty())
				{
					raw_parsed = ParseCanonicalTargetTriple(m_options.target_triple, false);
					if (raw_parsed.has_delimiter)
					{
						AddError(
							SourceSpan{},
							"target triple `" + m_options.target_triple
								+ "` contains invalid metadata delimiter `;`",
							"ABI metadata tags are reserved for `.rhi` interface records"
						);
						result.diagnostics = m_diagnostics;
						return false;
					}
					if (raw_parsed.unsupported_format)
					{
						AddError(
							SourceSpan{},
							"target `" + m_options.target_triple
								+ "` uses an unsupported object format `" + raw_parsed.format + "`",
							"supported object formats are ELF, COFF, Mach-O, and Wasm (wasm64)"
						);
						result.diagnostics = m_diagnostics;
						return false;
					}
					if (!raw_parsed.valid)
					{
						AddError(
							SourceSpan{},
							"target `" + m_options.target_triple
								+ "` does not use 64-bit pointers or is not a supported 64-bit "
								  "target",
							"the current usize/isize model supports only lowercase 64-bit x86_64, "
							"AArch64, RISC-V 64, and wasm64 targets"
						);
						result.diagnostics = m_diagnostics;
						return false;
					}
				}
				LLVM().InitializeTargets();
				m_triple = NormalizeWithLLVM(m_options.target_triple);
				{
					const CanonicalTargetTriple norm_parsed =
						ParseCanonicalTargetTriple(m_triple, false);
					if (!norm_parsed.valid
					    || (!m_options.target_triple.empty()
					        && !NormalizedTripleMatchesCanonical(raw_parsed, norm_parsed)))
					{
						AddError(
							SourceSpan{},
							"normalized target `" + m_triple + "` is not a supported 64-bit target",
							"target triple `" + m_options.target_triple
								+ "` normalizes to an unsupported or ambiguous ABI/format "
								  "combination"
						);
						result.diagnostics = m_diagnostics;
						return false;
					}
				}
				LLVMTargetRef target = nullptr;
				char*         error  = nullptr;
				if (LLVM().LLVMGetTargetFromTriple(m_triple.c_str(), &target, &error) != 0)
				{
					AddError(
						SourceSpan{},
						"LLVM does not support target triple `" + m_triple + "`",
						error == nullptr ? std::string{} : std::string(error)
					);
					if (error)
						LLVM().LLVMDisposeMessage(error);
					result.diagnostics = m_diagnostics;
					return false;
				}
				const char* target_name = LLVM().LLVMGetTargetName(target);
				m_target_name           = target_name == nullptr ? std::string{} : target_name;

				std::string              sanitized_cpu;
				std::string              sanitized_features;
				std::string              val_error;
				std::vector<std::string> val_warnings;
				if (!ValidateAndSanitizeUserCpuAndFeatures(
						m_triple,
						m_options.cpu,
						m_options.features,
						RuntimeLlvmMajorVersion(),
						sanitized_cpu,
						sanitized_features,
						val_error,
						val_warnings
					))
				{
					AddError(SourceSpan{}, val_error);
					result.diagnostics = m_diagnostics;
					return false;
				}
				for (const std::string& w: val_warnings)
				{
					m_diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Warning,
						DiagnosticPhase::CodeGenerator,
						SourceSpan{},
						w,
						{},
					});
				}

				std::string resolved_cpu;
				std::string resolved_features;
				const bool  implicit_default_cpu =
					m_options.cpu.empty() || m_options.cpu == "generic";
				ResolveTargetCpuAndFeatures(
					m_triple,
					m_options.target_triple.empty(),
					implicit_default_cpu,
					m_options.features.empty(),
					sanitized_cpu,
					sanitized_features,
					resolved_cpu,
					resolved_features
				);
				m_resolved_cpu      = resolved_cpu;
				m_resolved_features = resolved_features;
				LLVMCodeGenOptLevel codegen_opt_level = LLVMCodeGenLevelAggressive;
				switch (m_options.EffectiveOptLevel())
				{
					case OptLevel::O0: codegen_opt_level = LLVMCodeGenLevelNone; break;
					case OptLevel::O1:
					case OptLevel::Os:
					case OptLevel::Oz: codegen_opt_level = LLVMCodeGenLevelDefault; break;
					case OptLevel::O2:
					case OptLevel::O3: codegen_opt_level = LLVMCodeGenLevelAggressive; break;
				}
				m_target_machine.reset(
					LLVM().LLVMCreateTargetMachine(
						target,
						m_triple.c_str(),
						resolved_cpu.c_str(),
						resolved_features.c_str(),
						codegen_opt_level,
						IsWasm64Triple(m_triple) ? LLVMRelocStatic : LLVMRelocPIC,
						LLVMCodeModelDefault
					)
				);
				if (!m_target_machine)
				{
					AddError(
						SourceSpan{},
						"LLVM failed to create target machine for `" + m_triple + "`"
					);
					result.diagnostics = m_diagnostics;
					return false;
				}
				LLVM().LLVMSetTarget(m_module.get(), m_triple.c_str());
				m_target_data.reset(LLVM().LLVMCreateTargetDataLayout(m_target_machine.get()));
				if (LLVM().LLVMPointerSize(m_target_data.get()) != 8)
				{
					AddError(
						SourceSpan{},
						"target `" + m_triple + "` does not use 64-bit pointers",
						"the current usize/isize model supports only 64-bit target data layouts"
					);
					result.diagnostics = m_diagnostics;
					return false;
				}
				char* layout = LLVM().LLVMCopyStringRepOfTargetData(m_target_data.get());
				if (layout)
				{
					LLVM().LLVMSetDataLayout(m_module.get(), layout);
					LLVM().LLVMDisposeMessage(layout);
				}
				return true;
			}

			bool IsX86Target() const
			{
				return m_target_name == "x86-64" || m_target_name == "x86"
				    || IsX86Triple(m_triple);
			}

			bool IsAArch64Target() const
			{
				return m_target_name == "aarch64" || m_target_name == "aarch64_be"
				    || m_target_name == "arm64" || IsAArch64Triple(m_triple);
			}

			bool IsRISCV64Target() const
			{
				return m_target_name == "riscv64" || IsRISCV64Triple(m_triple);
			}

			bool IsBareMetalTarget() const
			{
				return IsBareMetalTriple(m_triple);
			}

			bool IsDarwinTarget() const
			{
				return IsDarwinTargetTriple(m_triple);
			}

			static unsigned RuntimeLlvmMajorVersion()
			{
				unsigned major = 0;
				unsigned minor = 0;
				unsigned patch = 0;
				LLVM().LLVMGetVersion(&major, &minor, &patch);
				return major;
			}

			bool FeatureBelongsToTarget(std::string_view feat) const
			{
				if (feat == "aes")
					return IsX86Target() || IsAArch64Target();
				if (IsX86Target())
					return feat == "ssse3" || feat == "sse4.1" || feat == "sse4.2"
					    || feat == "popcnt" || feat == "pclmul" || feat == "avx"
					    || feat == "fma" || feat == "avx2" || feat == "bmi1"
					    || feat == "bmi2" || feat == "adx" || feat == "sha"
					    || feat == "avx512f" || feat == "avx512dq" || feat == "avx512bw"
					    || feat == "avx512vl";
				if (IsAArch64Target())
					return feat == "neon" || feat == "pmull" || feat == "sha2"
					    || feat == "crc" || feat == "dotprod" || feat == "sve";
				return false;
			}

			std::string FeatureToLLVMName(std::string_view feat) const
			{
				if (IsX86Target() && feat == "bmi1")
					return "bmi";
				if (IsAArch64Target() && feat == "pmull")
					return "aes";
				return std::string(feat);
			}

			static int CpuFeatureMaskBit(std::string_view feat)
			{
				if (feat == "ssse3") return 0;
				if (feat == "sse4.1") return 1;
				if (feat == "sse4.2") return 2;
				if (feat == "popcnt") return 3;
				if (feat == "pclmul") return 4;
				if (feat == "aes") return 5;
				if (feat == "avx") return 6;
				if (feat == "fma") return 7;
				if (feat == "avx2") return 8;
				if (feat == "bmi1") return 9;
				if (feat == "bmi2") return 10;
				if (feat == "adx") return 11;
				if (feat == "sha") return 12;
				if (feat == "avx512f") return 13;
				if (feat == "avx512dq") return 14;
				if (feat == "avx512bw") return 15;
				if (feat == "avx512vl") return 16;
				if (feat == "neon") return 17;
				if (feat == "pmull") return 18;
				if (feat == "sha2") return 19;
				if (feat == "crc") return 20;
				if (feat == "dotprod") return 21;
				if (feat == "sve") return 22;
				return -1;
			}

			static void ExpandFeatureClosure(std::vector<std::string>& feats)
			{
				auto has = [&](std::string_view name)
				{
					return std::find(feats.begin(), feats.end(), name) != feats.end();
				};
				bool changed = true;
				while (changed)
				{
					changed    = false;
					auto imply = [&](const char* from, const char* to)
					{
						if (has(from) && !has(to))
						{
							feats.emplace_back(to);
							changed = true;
						}
					};
					imply("avx512bw", "avx512f");
					imply("avx512dq", "avx512f");
					imply("avx512vl", "avx512f");
					imply("avx512f", "avx2");
					imply("avx512f", "fma");
					imply("avx2", "avx");
					imply("fma", "avx");
					imply("avx", "sse4.2");
					imply("sse4.2", "sse4.1");
					imply("sse4.1", "ssse3");
					imply("pmull", "neon");
					imply("sha2", "neon");
					imply("dotprod", "neon");
					imply("sve", "neon");
				}
			}

			bool BaselineTargetHasFeature(std::string_view feat) const
			{
				auto is_baseline_or_target_feat = [&](std::string_view name) -> bool
				{
					if (FeatureBelongsToTarget(name))
						return true;
					if (IsX86Target()
					    && (name == "sse" || name == "sse2" || name == "sse3"
					        || name == "f16c"))
						return true;
					if (IsAArch64Target() && (name == "fp-armv8" || name == "fullfp16"))
						return true;
					return false;
				};
				if (!is_baseline_or_target_feat(feat))
					return false;

				auto expand_baseline_closure = [&](std::vector<std::string>& feats)
				{
					auto has = [&](std::string_view name)
					{
						return std::find(feats.begin(), feats.end(), name) != feats.end();
					};
					bool changed = true;
					while (changed)
					{
						changed    = false;
						auto imply = [&](const char* from, const char* to)
						{
							if (has(from) && !has(to))
							{
								feats.emplace_back(to);
								changed = true;
							}
						};
						if (IsX86Target())
						{
							imply("avx512bw", "avx512f");
							imply("avx512dq", "avx512f");
							imply("avx512vl", "avx512f");
							imply("avx512f", "avx2");
							imply("avx512f", "fma");
							imply("avx512f", "f16c");
							imply("avx2", "avx");
							imply("fma", "avx");
							imply("f16c", "avx");
							imply("avx", "sse4.2");
							imply("sse4.2", "sse4.1");
							imply("sse4.1", "ssse3");
							imply("ssse3", "sse3");
							imply("sse3", "sse2");
							imply("sse2", "sse");
							imply("pclmul", "sse2");
							imply("aes", "sse2");
							imply("sha", "sse2");
						}
						else if (IsAArch64Target())
						{
							imply("aes", "neon");
							imply("pmull", "neon");
							imply("sha2", "neon");
							imply("dotprod", "neon");
							imply("sve", "fullfp16");
							imply("fullfp16", "fp-armv8");
							imply("neon", "fp-armv8");
						}
					}
				};

				std::unordered_set<std::string> enabled;
				auto add_with_closure = [&](std::string_view name)
				{
					std::vector<std::string> list{std::string(name)};
					expand_baseline_closure(list);
					for (const std::string& f: list)
						enabled.insert(f);
				};
				auto remove_with_dependents = [&](std::string_view name)
				{
					for (auto it = enabled.begin(); it != enabled.end();)
					{
						std::vector<std::string> closure{*it};
						expand_baseline_closure(closure);
						if (std::find(closure.begin(), closure.end(), name) != closure.end())
							it = enabled.erase(it);
						else
							++it;
					}
				};

				// Conservative baseline microarchitecture feature implications matching LLVM's
				// MCSubtargetInfo tables for named `--mcpu` values.
				if (IsX86Target())
				{
					add_with_closure("sse2");
					const bool is_v2 = (m_resolved_cpu == "x86-64-v2");
					const bool is_v3 =
						(m_resolved_cpu == "x86-64-v3" || m_resolved_cpu == "haswell"
						 || m_resolved_cpu == "broadwell" || m_resolved_cpu == "skylake"
						 || m_resolved_cpu == "znver1" || m_resolved_cpu == "znver2"
						 || m_resolved_cpu == "znver3" || m_resolved_cpu == "alderlake"
						 || m_resolved_cpu == "raptorlake");
					const bool is_v4 =
						(m_resolved_cpu == "x86-64-v4" || m_resolved_cpu == "skylake-avx512"
						 || m_resolved_cpu == "icelake-client"
						 || m_resolved_cpu == "icelake-server"
						 || m_resolved_cpu == "tigerlake"
						 || m_resolved_cpu == "sapphirerapids" || m_resolved_cpu == "znver4"
						 || m_resolved_cpu == "znver5");
					const bool has_pclmul =
						(m_resolved_cpu == "haswell" || m_resolved_cpu == "broadwell"
						 || m_resolved_cpu == "skylake" || m_resolved_cpu == "skylake-avx512"
						 || m_resolved_cpu == "icelake-client"
						 || m_resolved_cpu == "icelake-server"
						 || m_resolved_cpu == "tigerlake" || m_resolved_cpu == "alderlake"
						 || m_resolved_cpu == "raptorlake"
						 || m_resolved_cpu == "sapphirerapids" || m_resolved_cpu == "znver1"
						 || m_resolved_cpu == "znver2" || m_resolved_cpu == "znver3"
						 || m_resolved_cpu == "znver4" || m_resolved_cpu == "znver5");
					// Note: LLVM's X86 CPU table does NOT enable `+aes` on `haswell` or
					// `broadwell`; only `skylake`+ and `znver1`+ enable `+aes` by default.
					const bool has_aes =
						(m_resolved_cpu == "skylake" || m_resolved_cpu == "skylake-avx512"
						 || m_resolved_cpu == "icelake-client"
						 || m_resolved_cpu == "icelake-server"
						 || m_resolved_cpu == "tigerlake" || m_resolved_cpu == "alderlake"
						 || m_resolved_cpu == "raptorlake"
						 || m_resolved_cpu == "sapphirerapids" || m_resolved_cpu == "znver1"
						 || m_resolved_cpu == "znver2" || m_resolved_cpu == "znver3"
						 || m_resolved_cpu == "znver4" || m_resolved_cpu == "znver5");
					const bool has_adx =
						(m_resolved_cpu == "broadwell" || m_resolved_cpu == "skylake"
						 || m_resolved_cpu == "skylake-avx512"
						 || m_resolved_cpu == "icelake-client"
						 || m_resolved_cpu == "icelake-server"
						 || m_resolved_cpu == "tigerlake" || m_resolved_cpu == "alderlake"
						 || m_resolved_cpu == "raptorlake"
						 || m_resolved_cpu == "sapphirerapids" || m_resolved_cpu == "znver1"
						 || m_resolved_cpu == "znver2" || m_resolved_cpu == "znver3"
						 || m_resolved_cpu == "znver4" || m_resolved_cpu == "znver5");
					const bool has_sha =
						(m_resolved_cpu == "icelake-client"
						 || m_resolved_cpu == "icelake-server"
						 || m_resolved_cpu == "tigerlake" || m_resolved_cpu == "alderlake"
						 || m_resolved_cpu == "raptorlake"
						 || m_resolved_cpu == "sapphirerapids" || m_resolved_cpu == "znver1"
						 || m_resolved_cpu == "znver2" || m_resolved_cpu == "znver3"
						 || m_resolved_cpu == "znver4" || m_resolved_cpu == "znver5");
					if (is_v2 || is_v3 || is_v4)
					{
						add_with_closure("sse4.2");
						add_with_closure("popcnt");
					}
					if (is_v3 || is_v4)
					{
						add_with_closure("avx2");
						add_with_closure("fma");
						add_with_closure("f16c");
						add_with_closure("bmi1");
						add_with_closure("bmi2");
					}
					if (has_pclmul)
						add_with_closure("pclmul");
					if (has_aes)
						add_with_closure("aes");
					if (has_adx)
						add_with_closure("adx");
					if (has_sha)
						add_with_closure("sha");
					if (is_v4)
					{
						add_with_closure("avx512f");
						add_with_closure("avx512bw");
						add_with_closure("avx512vl");
						add_with_closure("avx512dq");
					}
				}
				else if (IsAArch64Target())
				{
					add_with_closure("neon");
				}

				// Apply explicit --mattr / native host LLVM feature tokens left-to-right
				// (last toggle wins). Only recognize REAL LLVM feature names — ignore
				// Rhenium-only aliases (`bmi1`, AArch64 `pmull`) that LLVM itself ignores.
				std::size_t pos = 0;
				while (pos < m_resolved_features.size())
				{
					const std::size_t comma = m_resolved_features.find(',', pos);
					const std::size_t end =
						comma == std::string::npos ? m_resolved_features.size() : comma;
					const std::string_view tok(m_resolved_features.data() + pos, end - pos);
					if (tok.size() > 1 && (tok.front() == '+' || tok.front() == '-'))
					{
						const bool             on  = (tok.front() == '+');
						const std::string_view raw = tok.substr(1);
						auto apply = [&](std::string_view rhn_name)
						{
							if (on)
								add_with_closure(rhn_name);
							else
								remove_with_dependents(rhn_name);
						};
						if (IsX86Target() && raw == "soft-float")
						{
							if (on)
								remove_with_dependents("sse");
						}
						else if (IsX86Target() && raw == "bmi")
							apply("bmi1");
						else if (IsX86Target() && raw == "bmi1")
							;  // Ignored by LLVM (`+bmi` is the real LLVM x86 feature name).
						else if (IsAArch64Target() && raw == "aes")
						{
							apply("aes");
							apply("pmull");
						}
						else if (IsAArch64Target() && raw == "pmull")
							;  // Ignored by LLVM (`+aes` enables PMULL on AArch64 in LLVM).
						else if (is_baseline_or_target_feat(raw))
							apply(raw);
					}
					if (comma == std::string::npos)
						break;
					pos = comma + 1;
				}
				return enabled.count(std::string(feat)) != 0;
			}

			bool HasTargetFeature(std::string_view feat) const
			{
				if (m_current_symbol && !m_current_symbol->target_features.empty())
				{
					std::vector<std::string> closed = m_current_symbol->target_features;
					ExpandFeatureClosure(closed);
					for (const std::string& f: closed)
						if (f == feat && FeatureBelongsToTarget(f))
							return true;
				}
				return BaselineTargetHasFeature(feat);
			}

			LLVMValueRef EmitCpuFeaturesHelper()
			{
				const char* fn_name  = "__rhenium_cpu_features";
				const char* mask_sym = "__rhenium_cpu_mask";
				LLVMTypeRef i64_ty   = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef fty      = LLVM().LLVMFunctionType(i64_ty, nullptr, 0, 0);
				if (LLVMValueRef existing = LLVM().LLVMGetNamedFunction(m_module.get(), fn_name))
					return existing;

				LLVMValueRef cache_global = LLVM().LLVMGetNamedGlobal(m_module.get(), mask_sym);
				if (!cache_global)
				{
					cache_global = LLVM().LLVMAddGlobal(m_module.get(), i64_ty, mask_sym);
					LLVM().LLVMSetLinkage(cache_global, LLVMInternalLinkage);
					LLVM().LLVMSetInitializer(cache_global, LLVM().LLVMConstInt(i64_ty, 0, false));
					LLVM().LLVMSetAlignment(cache_global, 8);
				}

				LLVMValueRef fn = LLVM().LLVMAddFunction(m_module.get(), fn_name, fty);
				LLVM().LLVMSetLinkage(fn, LLVMInternalLinkage);
				AddAttribute(fn, LLVMAttributeFunctionIndex, "noinline");
				if (IsX86Target() && IsBareMetalTarget())
					AddAttribute(fn, LLVMAttributeFunctionIndex, "noredzone");

				LLVMBasicBlockRef saved_bb = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVMBasicBlockRef entry =
					LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "entry");
				LLVMBasicBlockRef fast_ret =
					LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "cached");
				LLVMBasicBlockRef compute =
					LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "probe");

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), entry);
				LLVMValueRef cached =
					LLVM().LLVMBuildLoad2(m_builder.get(), i64_ty, cache_global, "cpu.cached");
				LLVM().LLVMSetAlignment(cached, 8);
				LLVMValueRef is_init = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntSLT,
					cached,
					LLVM().LLVMConstInt(i64_ty, 0, false),
					"cpu.init"
				);
				LLVM().LLVMBuildCondBr(m_builder.get(), is_init, fast_ret, compute);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), fast_ret);
				LLVM().LLVMBuildRet(m_builder.get(), cached);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), compute);
				LLVMValueRef init_sentinel =
					LLVM().LLVMConstInt(i64_ty, std::uint64_t{1} << 63, false);

				auto set_bit_if = [&](LLVMValueRef mask, LLVMValueRef cond_i1, int bit) -> LLVMValueRef
				{
					LLVMValueRef bit_val =
						LLVM().LLVMConstInt(i64_ty, std::uint64_t{1} << bit, false);
					LLVMValueRef add = LLVM().LLVMBuildSelect(
						m_builder.get(),
						cond_i1,
						bit_val,
						LLVM().LLVMConstInt(i64_ty, 0, false),
						"feat.bit"
					);
					return LLVM().LLVMBuildOr(m_builder.get(), mask, add, "feat.or");
				};

				if (IsX86Target())
				{
					LLVMTypeRef i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
					LLVMTypeRef i1_ty  = LLVM().LLVMInt1TypeInContext(m_context.get());
					LLVMTypeRef cpuid_fields[4] = {i32_ty, i32_ty, i32_ty, i32_ty};
					LLVMTypeRef cpuid_ret_ty =
						LLVM().LLVMStructTypeInContext(m_context.get(), cpuid_fields, 4, 0);
					LLVMTypeRef  cpuid_params[2] = {i32_ty, i32_ty};
					LLVMTypeRef  cpuid_fty =
						LLVM().LLVMFunctionType(cpuid_ret_ty, cpuid_params, 2, 0);
					const char*  cpuid_asm = "cpuid";
					const char*  cpuid_con = "={eax},={ebx},={ecx},={edx},{eax},{ecx}";
					LLVMValueRef cpuid_fn  = LLVM().LLVMGetInlineAsm(
                        cpuid_fty,
                        cpuid_asm,
                        5,
                        cpuid_con,
                        std::char_traits<char>::length(cpuid_con),
                        1,
                        0,
                        LLVMInlineAsmDialectATT,
                        0
                    );

					auto call_cpuid = [&](std::uint32_t leaf, std::uint32_t subleaf)
					{
						LLVMValueRef args[2] = {
							LLVM().LLVMConstInt(i32_ty, leaf, false),
							LLVM().LLVMConstInt(i32_ty, subleaf, false),
						};
						return LLVM().LLVMBuildCall2(
							m_builder.get(),
							cpuid_fty,
							cpuid_fn,
							args,
							2,
							"cpuid"
						);
					};
					auto test_u32_bit = [&](LLVMValueRef reg, unsigned bit)
					{
						LLVMValueRef masked = LLVM().LLVMBuildAnd(
							m_builder.get(),
							reg,
							LLVM().LLVMConstInt(i32_ty, std::uint32_t{1} << bit, false),
							"bit.and"
						);
						return LLVM().LLVMBuildICmp(
							m_builder.get(),
							LLVMIntNE,
							masked,
							LLVM().LLVMConstInt(i32_ty, 0, false),
							"bit.nz"
						);
					};

					LLVMValueRef leaf0    = call_cpuid(0, 0);
					LLVMValueRef max_leaf = LLVM().LLVMBuildExtractValue(m_builder.get(), leaf0, 0, "max.leaf");
					LLVMValueRef has_l1   = LLVM().LLVMBuildICmp(
                        m_builder.get(),
                        LLVMIntUGE,
                        max_leaf,
                        LLVM().LLVMConstInt(i32_ty, 1, false),
                        "has.l1"
                    );

					LLVMBasicBlockRef bb_l1 =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "leaf1");
					LLVMBasicBlockRef bb_xgetbv =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "xgetbv");
					LLVMBasicBlockRef bb_after_l1 =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "after.l1");
					LLVMBasicBlockRef bb_l7 =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "leaf7");
					LLVMBasicBlockRef bb_store =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "store");

					LLVM().LLVMBuildCondBr(m_builder.get(), has_l1, bb_l1, bb_store);

					// Leaf 1
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), bb_l1);
					LLVMValueRef leaf1 = call_cpuid(1, 0);
					LLVMValueRef ecx1  = LLVM().LLVMBuildExtractValue(m_builder.get(), leaf1, 2, "ecx1");
					LLVMValueRef m1    = init_sentinel;
					m1                 = set_bit_if(m1, test_u32_bit(ecx1, 9), 0);   // ssse3
					m1                 = set_bit_if(m1, test_u32_bit(ecx1, 19), 1);  // sse4.1
					m1                 = set_bit_if(m1, test_u32_bit(ecx1, 20), 2);  // sse4.2
					m1                 = set_bit_if(m1, test_u32_bit(ecx1, 23), 3);  // popcnt
					m1                 = set_bit_if(m1, test_u32_bit(ecx1, 1), 4);   // pclmul
					m1                 = set_bit_if(m1, test_u32_bit(ecx1, 25), 5);  // aes
					LLVMValueRef has_osxsave = test_u32_bit(ecx1, 27);
					LLVM().LLVMBuildCondBr(m_builder.get(), has_osxsave, bb_xgetbv, bb_after_l1);

					// XGETBV(0)
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), bb_xgetbv);
					LLVMTypeRef xgetbv_fields[2] = {i32_ty, i32_ty};
					LLVMTypeRef xgetbv_ret_ty =
						LLVM().LLVMStructTypeInContext(m_context.get(), xgetbv_fields, 2, 0);
					LLVMTypeRef  xgetbv_params[1] = {i32_ty};
					LLVMTypeRef  xgetbv_fty =
						LLVM().LLVMFunctionType(xgetbv_ret_ty, xgetbv_params, 1, 0);
					const char*  xgetbv_asm = ".byte 0x0f, 0x01, 0xd0";
					const char*  xgetbv_con = "={eax},={edx},{ecx}";
					LLVMValueRef xgetbv_fn  = LLVM().LLVMGetInlineAsm(
                        xgetbv_fty,
                        xgetbv_asm,
                        std::char_traits<char>::length(xgetbv_asm),
                        xgetbv_con,
                        std::char_traits<char>::length(xgetbv_con),
                        1,
                        0,
                        LLVMInlineAsmDialectATT,
                        0
                    );
					LLVMValueRef xarg[1] = {LLVM().LLVMConstInt(i32_ty, 0, false)};
					LLVMValueRef xres =
						LLVM().LLVMBuildCall2(m_builder.get(), xgetbv_fty, xgetbv_fn, xarg, 1, "xcr0");
					LLVMValueRef xcr0_lo =
						LLVM().LLVMBuildExtractValue(m_builder.get(), xres, 0, "xcr0.lo");
					LLVMValueRef os_avx_ok = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntEQ,
						LLVM().LLVMBuildAnd(
							m_builder.get(),
							xcr0_lo,
							LLVM().LLVMConstInt(i32_ty, 0x6, false),
							"xcr0.avx"
						),
						LLVM().LLVMConstInt(i32_ty, 0x6, false),
						"os.avx"
					);
					LLVMValueRef os_avx512_ok = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntEQ,
						LLVM().LLVMBuildAnd(
							m_builder.get(),
							xcr0_lo,
							LLVM().LLVMConstInt(i32_ty, 0xE6, false),
							"xcr0.512"
						),
						LLVM().LLVMConstInt(i32_ty, 0xE6, false),
						"os.avx512"
					);
					LLVMValueRef m1_avx = m1;
					m1_avx = set_bit_if(
						m1_avx,
						LLVM().LLVMBuildAnd(m_builder.get(), os_avx_ok, test_u32_bit(ecx1, 28), "avx.ok"),
						6  // avx
					);
					m1_avx = set_bit_if(
						m1_avx,
						LLVM().LLVMBuildAnd(m_builder.get(), os_avx_ok, test_u32_bit(ecx1, 12), "fma.ok"),
						7  // fma
					);
					LLVM().LLVMBuildBr(m_builder.get(), bb_after_l1);

					// After leaf 1 / xgetbv
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), bb_after_l1);
					LLVMValueRef mask_l1 = LLVM().LLVMBuildPhi(m_builder.get(), i64_ty, "mask.l1");
					LLVMValueRef avx_phi = LLVM().LLVMBuildPhi(m_builder.get(), i1_ty, "os.avx.p");
					LLVMValueRef a512_phi = LLVM().LLVMBuildPhi(m_builder.get(), i1_ty, "os.512.p");
					LLVMValueRef      false_i1 = LLVM().LLVMConstInt(i1_ty, 0, false);
					LLVMValueRef      m_in[2]  = {m1, m1_avx};
					LLVMValueRef      a_in[2]  = {false_i1, os_avx_ok};
					LLVMValueRef      z_in[2]  = {false_i1, os_avx512_ok};
					LLVMBasicBlockRef b_in[2]  = {bb_l1, bb_xgetbv};
					LLVM().LLVMAddIncoming(mask_l1, m_in, b_in, 2);
					LLVM().LLVMAddIncoming(avx_phi, a_in, b_in, 2);
					LLVM().LLVMAddIncoming(a512_phi, z_in, b_in, 2);

					LLVMValueRef has_l7 = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntUGE,
						max_leaf,
						LLVM().LLVMConstInt(i32_ty, 7, false),
						"has.l7"
					);
					LLVM().LLVMBuildCondBr(m_builder.get(), has_l7, bb_l7, bb_store);

					// Leaf 7, subleaf 0
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), bb_l7);
					LLVMValueRef leaf7 = call_cpuid(7, 0);
					LLVMValueRef ebx7  = LLVM().LLVMBuildExtractValue(m_builder.get(), leaf7, 1, "ebx7");
					LLVMValueRef m7    = mask_l1;
					m7 = set_bit_if(
						m7,
						LLVM().LLVMBuildAnd(m_builder.get(), avx_phi, test_u32_bit(ebx7, 5), "avx2.ok"),
						8  // avx2
					);
					m7 = set_bit_if(m7, test_u32_bit(ebx7, 3), 9);   // bmi1
					m7 = set_bit_if(m7, test_u32_bit(ebx7, 8), 10);  // bmi2
					m7 = set_bit_if(m7, test_u32_bit(ebx7, 19), 11); // adx
					m7 = set_bit_if(m7, test_u32_bit(ebx7, 29), 12); // sha
					m7 = set_bit_if(
						m7,
						LLVM().LLVMBuildAnd(m_builder.get(), a512_phi, test_u32_bit(ebx7, 16), "512f.ok"),
						13  // avx512f
					);
					m7 = set_bit_if(
						m7,
						LLVM().LLVMBuildAnd(m_builder.get(), a512_phi, test_u32_bit(ebx7, 17), "512dq.ok"),
						14  // avx512dq
					);
					m7 = set_bit_if(
						m7,
						LLVM().LLVMBuildAnd(m_builder.get(), a512_phi, test_u32_bit(ebx7, 30), "512bw.ok"),
						15  // avx512bw
					);
					m7 = set_bit_if(
						m7,
						LLVM().LLVMBuildAnd(m_builder.get(), a512_phi, test_u32_bit(ebx7, 31), "512vl.ok"),
						16  // avx512vl
					);
					LLVM().LLVMBuildBr(m_builder.get(), bb_store);

					// Store and return
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), bb_store);
					LLVMValueRef      final_mask = LLVM().LLVMBuildPhi(m_builder.get(), i64_ty, "cpu.mask");
					LLVMValueRef      f_vals[3]  = {init_sentinel, mask_l1, m7};
					LLVMBasicBlockRef f_bbs[3]   = {compute, bb_after_l1, bb_l7};
					LLVM().LLVMAddIncoming(final_mask, f_vals, f_bbs, 3);
					LLVMValueRef st = LLVM().LLVMBuildStore(m_builder.get(), final_mask, cache_global);
					LLVM().LLVMSetAlignment(st, 8);
					LLVM().LLVMBuildRet(m_builder.get(), final_mask);
				}
				else if (IsAArch64Target())
				{
					const CanonicalTargetTriple parsed_triple = ParseCanonicalTargetTriple(m_triple);
					if (parsed_triple.valid && IsDarwinOs(parsed_triple.os))
					{
						// macOS arm64 (Apple Silicon M1+) guarantees NEON + AES + PMULL + SHA2
						// + CRC32 + DOTPROD (no SVE). iOS/tvOS/watchOS arm64 targets may run on
						// older Apple A-series CPUs (A7-A12), so only assert the universal A7+
						// baseline (NEON + AES + PMULL + SHA2).
						const bool is_embedded_apple =
							parsed_triple.os == "ios" || parsed_triple.os == "tvos"
							|| parsed_triple.os == "watchos";
						std::uint64_t darwin_bits = (std::uint64_t{1} << 63)
						                          | (std::uint64_t{1} << 17)
						                          | (std::uint64_t{1} << 5)
						                          | (std::uint64_t{1} << 18)
						                          | (std::uint64_t{1} << 19);
						if (!is_embedded_apple)
							darwin_bits |= (std::uint64_t{1} << 20) | (std::uint64_t{1} << 21);
						LLVMValueRef mask = LLVM().LLVMConstInt(i64_ty, darwin_bits, false);
						LLVMValueRef st =
							LLVM().LLVMBuildStore(m_builder.get(), mask, cache_global);
						LLVM().LLVMSetAlignment(st, 8);
						LLVM().LLVMBuildRet(m_builder.get(), mask);
					}
					else if (parsed_triple.valid && parsed_triple.os == "linux")
					{
						// Linux AArch64 runtime detection via libc getauxval(AT_HWCAP=16).
						LLVMTypeRef  g_params[1] = {i64_ty};
						LLVMTypeRef  g_fty       = LLVM().LLVMFunctionType(i64_ty, g_params, 1, 0);
						LLVMValueRef getauxval =
							LLVM().LLVMGetNamedFunction(m_module.get(), "getauxval");
						if (!getauxval)
							getauxval = LLVM().LLVMAddFunction(m_module.get(), "getauxval", g_fty);
						LLVMValueRef g_args[1] = {LLVM().LLVMConstInt(i64_ty, 16, false)};
						LLVMValueRef hwcap     = LLVM().LLVMBuildCall2(
                            m_builder.get(),
                            g_fty,
                            getauxval,
                            g_args,
                            1,
                            "hwcap"
                        );
						auto test_hwcap = [&](unsigned bit)
						{
							LLVMValueRef masked = LLVM().LLVMBuildAnd(
								m_builder.get(),
								hwcap,
								LLVM().LLVMConstInt(i64_ty, std::uint64_t{1} << bit, false),
								"hc.and"
							);
							return LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntNE,
								masked,
								LLVM().LLVMConstInt(i64_ty, 0, false),
								"hc.nz"
							);
						};
						LLVMValueRef mask = LLVM().LLVMConstInt(
							i64_ty,
							(std::uint64_t{1} << 63),  // init sentinel; query ASIMD/NEON via HWCAP
							false
						);
						mask = set_bit_if(mask, test_hwcap(1), 17);  // HWCAP_ASIMD -> neon
						mask = set_bit_if(mask, test_hwcap(3), 5);   // HWCAP_AES -> aes
						mask = set_bit_if(mask, test_hwcap(4), 18);  // HWCAP_PMULL -> pmull
						mask = set_bit_if(mask, test_hwcap(6), 19);  // HWCAP_SHA2 -> sha2
						mask = set_bit_if(mask, test_hwcap(7), 20);  // HWCAP_CRC32 -> crc
						mask = set_bit_if(mask, test_hwcap(20), 21); // HWCAP_ASIMDDP -> dotprod
						mask = set_bit_if(mask, test_hwcap(22), 22); // HWCAP_SVE -> sve
						LLVMValueRef st =
							LLVM().LLVMBuildStore(m_builder.get(), mask, cache_global);
						LLVM().LLVMSetAlignment(st, 8);
						LLVM().LLVMBuildRet(m_builder.get(), mask);
					}
					else
					{
						// Freestanding and other AArch64 targets without runtime discovery:
						// conservatively advertise only features guaranteed by the compiled
						// target baseline (never advertise NEON under `-neon` or `-fp-armv8`).
						std::uint64_t baseline_bits = (std::uint64_t{1} << 63);
						if (BaselineTargetHasFeature("neon"))
							baseline_bits |= (std::uint64_t{1} << 17);
						if (BaselineTargetHasFeature("aes"))
							baseline_bits |= (std::uint64_t{1} << 5);
						if (BaselineTargetHasFeature("pmull"))
							baseline_bits |= (std::uint64_t{1} << 18);
						if (BaselineTargetHasFeature("sha2"))
							baseline_bits |= (std::uint64_t{1} << 19);
						if (BaselineTargetHasFeature("crc"))
							baseline_bits |= (std::uint64_t{1} << 20);
						if (BaselineTargetHasFeature("dotprod"))
							baseline_bits |= (std::uint64_t{1} << 21);
						if (BaselineTargetHasFeature("sve"))
							baseline_bits |= (std::uint64_t{1} << 22);
						LLVMValueRef mask = LLVM().LLVMConstInt(i64_ty, baseline_bits, false);
						LLVMValueRef st =
							LLVM().LLVMBuildStore(m_builder.get(), mask, cache_global);
						LLVM().LLVMSetAlignment(st, 8);
						LLVM().LLVMBuildRet(m_builder.get(), mask);
					}
				}
				else
				{
					LLVMValueRef st =
						LLVM().LLVMBuildStore(m_builder.get(), init_sentinel, cache_global);
					LLVM().LLVMSetAlignment(st, 8);
					LLVM().LLVMBuildRet(m_builder.get(), init_sentinel);
				}

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), saved_bb);
				return fn;
			}

			LLVMValueRef EmitCpuHasCall(std::string_view raw_literal)
			{
				LLVMTypeRef              i1_ty   = LLVM().LLVMInt1TypeInContext(m_context.get());
				const DecodedByteLiteral decoded = DecodeByteLiteral(raw_literal);
				const std::string        text(decoded.bytes.begin(), decoded.bytes.end());
				std::vector<std::string> feats;
				std::size_t              pos = 0;
				while (pos <= text.size())
				{
					const std::size_t comma = text.find(',', pos);
					const std::size_t end   = comma == std::string::npos ? text.size() : comma;
					std::size_t       lo    = pos;
					std::size_t       hi    = end;
					while (lo < hi && (text[lo] == ' ' || text[lo] == '\t'))
						++lo;
					while (hi > lo && (text[hi - 1] == ' ' || text[hi - 1] == '\t'))
						--hi;
					if (hi > lo)
						feats.push_back(text.substr(lo, hi - lo));
					if (comma == std::string::npos)
						break;
					pos = comma + 1;
				}
				std::uint64_t required_mask = 0;
				bool          all_static    = true;
				for (const std::string& f: feats)
				{
					if (!FeatureBelongsToTarget(f))
						return LLVM().LLVMConstInt(i1_ty, 0, false);
					if (!HasTargetFeature(f))
						all_static = false;
					const int bit = CpuFeatureMaskBit(f);
					if (bit < 0)
						return LLVM().LLVMConstInt(i1_ty, 0, false);
					required_mask |= (std::uint64_t{1} << bit);
				}
				if (all_static)
					return LLVM().LLVMConstInt(i1_ty, 1, false);
				// Targets without runtime CPU feature discovery (e.g. freestanding AArch64,
				// RISC-V) can only rely on compile-time baseline features; fold non-baseline
				// `cpu_has(...)` queries directly to `false` so dead SIMD branches and
				// unreachable `target_feature(...)` helpers are eliminated completely.
				const CanonicalTargetTriple parsed_triple = ParseCanonicalTargetTriple(m_triple);
				const bool has_runtime_discovery =
					IsX86Target()
					|| (IsAArch64Target() && parsed_triple.valid
					    && (parsed_triple.os == "linux" || IsDarwinOs(parsed_triple.os)));
				if (!has_runtime_discovery)
					return LLVM().LLVMConstInt(i1_ty, 0, false);

				LLVMTypeRef  i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef  fty    = LLVM().LLVMFunctionType(i64_ty, nullptr, 0, 0);
				LLVMValueRef fn     = EmitCpuFeaturesHelper();
				LLVMValueRef mask   = LLVM().LLVMBuildCall2(
                    m_builder.get(),
                    fty,
                    fn,
                    nullptr,
                    0,
                    "cpu.feats"
                );
				LLVMValueRef req = LLVM().LLVMConstInt(i64_ty, required_mask, false);
				LLVMValueRef masked =
					LLVM().LLVMBuildAnd(m_builder.get(), mask, req, "cpu.masked");
				return LLVM().LLVMBuildICmp(m_builder.get(), LLVMIntEQ, masked, req, "cpu.has");
			}

			bool EvalTargetHasLiteral(std::string_view raw_literal) const
			{
				const DecodedByteLiteral decoded = DecodeByteLiteral(raw_literal);
				const std::string        text(decoded.bytes.begin(), decoded.bytes.end());
				std::vector<std::string> feats;
				std::size_t              pos = 0;
				while (pos <= text.size())
				{
					const std::size_t comma = text.find(',', pos);
					const std::size_t end   = comma == std::string::npos ? text.size() : comma;
					std::size_t       lo    = pos;
					std::size_t       hi    = end;
					while (lo < hi && (text[lo] == ' ' || text[lo] == '\t'))
						++lo;
					while (hi > lo && (text[hi - 1] == ' ' || text[hi - 1] == '\t'))
						--hi;
					if (hi > lo)
						feats.push_back(text.substr(lo, hi - lo));
					if (comma == std::string::npos)
						break;
					pos = comma + 1;
				}
				if (feats.empty())
					return false;
				for (const std::string& f: feats)
				{
					if (!FeatureBelongsToTarget(f) || !HasTargetFeature(f))
						return false;
				}
				return true;
			}

			bool IsBuiltinCallExpr(const Expr* expr, std::string_view builtin_name) const
			{
				return IsUnshadowedBuiltinCall(m_semantics, expr, builtin_name);
			}

			bool IsHintCall(const Expr* expr, std::string_view hint_name) const
			{
				return IsBuiltinCallExpr(expr, hint_name) && expr->arguments.size() == 1
				    && expr->arguments[0] != nullptr;
			}

			const Expr* UnwrapBranchHints(const Expr* expr) const
			{
				while (IsHintCall(expr, "likely") || IsHintCall(expr, "unlikely"))
					expr = expr->arguments[0].get();
				return expr;
			}

			std::optional<bool> TryEvalStaticTargetBool(const Expr* expr) const
			{
				if (!expr)
					return std::nullopt;
				expr = UnwrapBranchHints(expr);
				if (!expr)
					return std::nullopt;
				if (expr->kind == Expr::Kind::Bool)
					return expr->bool_value;
				if (expr->kind == Expr::Kind::Name
				    || (expr->kind == Expr::Kind::Member
				        && m_semantics.resolved_globals.count(expr) != 0))
				{
					if (const ExpressionInfo* info = m_semantics.Get(expr);
					    info && info->comptime_bool.has_value())
						return *info->comptime_bool;
					return std::nullopt;
				}
				if (IsBuiltinCallExpr(expr, "cfg") && expr->arguments.size() == 1)
				{
					if (const ExpressionInfo* info = m_semantics.Get(expr);
					    info && info->comptime_bool.has_value())
						return *info->comptime_bool;
					return std::nullopt;
				}
				if (IsBuiltinCallExpr(expr, "target_has") && expr->arguments.size() == 1
				    && expr->arguments[0] && expr->arguments[0]->kind == Expr::Kind::String)
				{
					return EvalTargetHasLiteral(expr->arguments[0]->text);
				}
				if (expr->kind == Expr::Kind::Unary && expr->text == "!" && expr->first)
				{
					if (const auto inner = TryEvalStaticTargetBool(expr->first.get()))
						return !*inner;
					return std::nullopt;
				}
				if (expr->kind == Expr::Kind::Binary && expr->first && expr->second)
				{
					// Only short-circuit when the left operand is itself a pure static boolean;
					// never skip a runtime left operand that may have side effects.
					if (expr->text == "&&")
					{
						if (const auto lhs = TryEvalStaticTargetBool(expr->first.get()))
						{
							if (!*lhs)
								return false;
							return TryEvalStaticTargetBool(expr->second.get());
						}
					}
					else if (expr->text == "||")
					{
						if (const auto lhs = TryEvalStaticTargetBool(expr->first.get()))
						{
							if (*lhs)
								return true;
							return TryEvalStaticTargetBool(expr->second.get());
						}
					}
					return std::nullopt;
				}
				if (expr->kind == Expr::Kind::Conditional && expr->first && expr->second
				    && expr->third)
				{
					if (const auto cond = TryEvalStaticTargetBool(expr->first.get()))
						return TryEvalStaticTargetBool(*cond ? expr->second.get() : expr->third.get());
					return std::nullopt;
				}
				return std::nullopt;
			}

			BranchHint ExtractExprBranchHint(const Expr* expr) const
			{
				if (!expr)
					return BranchHint::None;
				if (const ExpressionInfo* info = m_semantics.Get(expr);
				    info && info->type.is_secret)
					return BranchHint::None;
				if (IsHintCall(expr, "likely"))
					return BranchHint::Likely;
				if (IsHintCall(expr, "unlikely"))
					return BranchHint::Unlikely;
				if (expr->kind == Expr::Kind::Unary && expr->text == "!" && expr->first)
					return FlipBranchHint(ExtractExprBranchHint(expr->first.get()));
				return BranchHint::None;
			}

			void AttachBranchWeights(
				LLVMValueRef  br_inst,
				std::uint32_t true_weight,
				std::uint32_t false_weight
			)
			{
				if (!br_inst || !LLVM().LLVMIsAInstruction(br_inst))
					return;
				LLVMTypeRef     i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVMMetadataRef ops[3] = {
					LLVM().LLVMMDStringInContext2(m_context.get(), "branch_weights", 14),
					LLVM().LLVMValueAsMetadata(LLVM().LLVMConstInt(i32_ty, true_weight, false)),
					LLVM().LLVMValueAsMetadata(LLVM().LLVMConstInt(i32_ty, false_weight, false)),
				};
				LLVMMetadataRef md = LLVM().LLVMMDNodeInContext2(m_context.get(), ops, 3);
				const unsigned  prof_kind =
					LLVM().LLVMGetMDKindIDInContext(m_context.get(), "prof", 4);
				LLVM().LLVMSetMetadata(
					br_inst,
					prof_kind,
					LLVM().LLVMMetadataAsValue(m_context.get(), md)
				);
			}

			void ApplyBranchHint(LLVMValueRef br_inst, BranchHint hint)
			{
				if (hint == BranchHint::Likely)
					AttachBranchWeights(br_inst, kBranchWeightHot, kBranchWeightCold);
				else if (hint == BranchHint::Unlikely)
					AttachBranchWeights(br_inst, kBranchWeightCold, kBranchWeightHot);
			}

			LLVMMetadataRef CreateNoUnrollLoopMetadata()
			{
				// `nounroll` keeps hot tail/scalar/scatter loops compact and unexpanded:
				// disable both loop unrolling and loop auto-vectorization (prevents LLVM
				// from hoisting scatter-loop vector constants into caller prologues and
				// spilling them across hot calls). SLP and loop-idiom remain unaffected.
				LLVMMetadataRef temp = LLVM().LLVMTemporaryMDNode(m_context.get(), nullptr, 0);
				LLVMMetadataRef disable_str = LLVM().LLVMMDStringInContext2(
					m_context.get(),
					"llvm.loop.unroll.disable",
					24
				);
				LLVMMetadataRef disable_node =
					LLVM().LLVMMDNodeInContext2(m_context.get(), &disable_str, 1);
				LLVMTypeRef     i1_ty       = LLVM().LLVMInt1TypeInContext(m_context.get());
				LLVMMetadataRef vec_ops[2]  = {
                    LLVM().LLVMMDStringInContext2(
                        m_context.get(), "llvm.loop.vectorize.enable", 26
                    ),
                    LLVM().LLVMValueAsMetadata(LLVM().LLVMConstInt(i1_ty, 0, false)),
                };
				LLVMMetadataRef vec_node =
					LLVM().LLVMMDNodeInContext2(m_context.get(), vec_ops, 2);
				LLVMMetadataRef ops[3]  = {temp, disable_node, vec_node};
				LLVMMetadataRef loop_id = LLVM().LLVMMDNodeInContext2(m_context.get(), ops, 3);
				LLVM().LLVMMetadataReplaceAllUsesWith(temp, loop_id);
				return loop_id;
			}

			LLVMValueRef BuildInBoundsNUWGEP2(
				LLVMTypeRef   elem_ty,
				LLVMValueRef  base_ptr,
				LLVMValueRef* indices,
				unsigned      num_indices,
				const char*   name,
				bool          allow_nuw = true
			)
			{
				// Soundness gate for `inbounds nuw`: safe non-unsafe function, non-zero ABI
				// element size, caller guarantees unsigned non-negative index zero-extended
				// to pointer index width and bounds-proved access/endpoint.
				constexpr unsigned kGEPFlagInBoundsNUW = (1u << 0) | (1u << 2);
				const bool         use_nuw =
					allow_nuw && !m_current_function_has_unsafe && elem_ty != nullptr
					&& LLVM().LLVMABISizeOfType(m_target_data.get(), elem_ty) > 0;
				if (use_nuw && LLVM().LLVMBuildGEPWithNoWrapFlags != nullptr)
					return LLVM().LLVMBuildGEPWithNoWrapFlags(
						m_builder.get(),
						elem_ty,
						base_ptr,
						indices,
						num_indices,
						name,
						kGEPFlagInBoundsNUW
					);
				LLVMValueRef gep = LLVM().LLVMBuildInBoundsGEP2(
					m_builder.get(),
					elem_ty,
					base_ptr,
					indices,
					num_indices,
					name
				);
				if (use_nuw && LLVM().LLVMGEPSetNoWrapFlags != nullptr && gep != nullptr
				    && LLVM().LLVMIsAInstruction(gep) != nullptr)
					LLVM().LLVMGEPSetNoWrapFlags(gep, kGEPFlagInBoundsNUW);
				return gep;
			}

			void AttachLoopMetadata(LLVMValueRef br_inst, LLVMMetadataRef loop_md)
			{
				if (!br_inst || !loop_md || !LLVM().LLVMIsAInstruction(br_inst))
					return;
				const unsigned loop_kind =
					LLVM().LLVMGetMDKindIDInContext(m_context.get(), "llvm.loop", 9);
				LLVM().LLVMSetMetadata(
					br_inst,
					loop_kind,
					LLVM().LLVMMetadataAsValue(m_context.get(), loop_md)
				);
			}

			bool CanUseInboundsSeqGep(const Expr* seq_expr, const Type& seq_type) const
			{
				return !m_current_function_has_unsafe && seq_type.kind != Type::Kind::Pointer
				    && !InvolvesRawPointerDereference(seq_expr);
			}

			LLVMValueRef EmitSimdMismatch16Core(
				LLVMValueRef va,
				LLVMValueRef vb,
				bool         is_secret = false
			)
			{
				const bool is_big_endian =
					m_target_data && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian;
				LLVMTypeRef i1ty  = LLVM().LLVMInt1TypeInContext(m_context.get());
				LLVMTypeRef i32ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVMValueRef neq =
					LLVM().LLVMBuildICmp(m_builder.get(), LLVMIntNE, va, vb, "simd.neq");
				if (IsAArch64Target() && !is_big_endian)
				{
					// NEON nibble-pack: sext <16 x i1> -> <16 x i8> (0xFF per mismatch),
					// bitcast to <8 x i16>, logical shift right by 4, truncate to <8 x i8>
					// (lowers to a single `shrn`), bitcast to i64, then `cttz(word) >> 2`.
					LLVMTypeRef i8ty   = LLVM().LLVMInt8TypeInContext(m_context.get());
					LLVMTypeRef i16ty  = LLVM().LLVMIntTypeInContext(m_context.get(), 16);
					LLVMTypeRef i64ty  = LLVM().LLVMInt64TypeInContext(m_context.get());
					LLVMTypeRef v16i8  = LLVM().LLVMVectorType(i8ty, 16);
					LLVMTypeRef v8i16  = LLVM().LLVMVectorType(i16ty, 8);
					LLVMTypeRef v8i8   = LLVM().LLVMVectorType(i8ty, 8);
					LLVMValueRef m8    = LLVM().LLVMBuildSExt(m_builder.get(), neq, v16i8, "simd.m8");
					LLVMValueRef m16   = LLVM().LLVMBuildBitCast(m_builder.get(), m8, v8i16, "simd.m16");
					LLVMValueRef sh4   = EmitVecSplat(LLVM().LLVMConstInt(i16ty, 4, false), 8, "simd.sh4");
					LLVMValueRef shr   = LLVM().LLVMBuildLShr(m_builder.get(), m16, sh4, "simd.shr");
					LLVMValueRef pack8 = LLVM().LLVMBuildTrunc(m_builder.get(), shr, v8i8, "simd.shrn");
					LLVMValueRef word  = LLVM().LLVMBuildBitCast(m_builder.get(), pack8, i64ty, "simd.w64");
					LLVMValueRef ctz64 = EmitIntrinsicCall(
						"llvm.cttz.i64",
						i64ty,
						{i64ty, i1ty},
						{word, LLVM().LLVMConstInt(i1ty, 0, false)},
						"simd.ctz64"
					);
					LLVMValueRef idx64 = LLVM().LLVMBuildLShr(
						m_builder.get(),
						ctz64,
						LLVM().LLVMConstInt(i64ty, 2, false),
						"simd.idx64"
					);
					return LLVM().LLVMBuildTrunc(m_builder.get(), idx64, i32ty, "simd.mismatch");
				}
				LLVMTypeRef  i16ty = LLVM().LLVMIntTypeInContext(m_context.get(), 16);
				LLVMValueRef mask  = LLVM().LLVMBuildBitCast(m_builder.get(), neq, i16ty, "simd.mask");
				if (is_secret)
				{
					// Embed a guaranteed-nonzero sentinel bit at position 16 (LE) or bit 15
					// after shifting mask into upper 16 bits (BE), so `cttz.i32`/`ctlz.i32`
					// with `is_zero_poison = true` never emits a zero-check branch even on
					// x86-64 without BMI (`bsf` alone is branch-free).
					LLVMValueRef mask32 =
						LLVM().LLVMBuildZExt(m_builder.get(), mask, i32ty, "simd.mask32");
					LLVMValueRef guarded = nullptr;
					const char*  intr    = is_big_endian ? "llvm.ctlz.i32" : "llvm.cttz.i32";
					if (is_big_endian)
					{
						LLVMValueRef shifted = LLVM().LLVMBuildShl(
							m_builder.get(),
							mask32,
							LLVM().LLVMConstInt(i32ty, 16, false),
							"simd.mask32.hi"
						);
						guarded = LLVM().LLVMBuildOr(
							m_builder.get(),
							shifted,
							LLVM().LLVMConstInt(i32ty, std::uint64_t{1} << 15, false),
							"simd.mask32.nz"
						);
					}
					else
					{
						guarded = LLVM().LLVMBuildOr(
							m_builder.get(),
							mask32,
							LLVM().LLVMConstInt(i32ty, std::uint64_t{1} << 16, false),
							"simd.mask32.nz"
						);
					}
					return EmitIntrinsicCall(
						intr,
						i32ty,
						{i32ty, i1ty},
						{guarded, LLVM().LLVMConstInt(i1ty, 1, false)},
						is_big_endian ? "simd.clz32.ct" : "simd.ctz32.ct"
					);
				}
				const char*  intrinsic_name = is_big_endian ? "llvm.ctlz.i16" : "llvm.cttz.i16";
				LLVMValueRef cnt16          = EmitIntrinsicCall(
                    intrinsic_name,
                    i16ty,
                    {i16ty, i1ty},
                    {mask, LLVM().LLVMConstInt(i1ty, 0, false)},
                    is_big_endian ? "simd.clz16" : "simd.ctz16"
                );
				return LLVM().LLVMBuildZExt(m_builder.get(), cnt16, i32ty, "simd.mismatch");
			}

			LLVMValueRef EmitVecSplat(LLVMValueRef scalar, unsigned lanes, const char* name)
			{
				LLVMTypeRef  vec_ty = LLVM().LLVMVectorType(LLVM().LLVMTypeOf(scalar), lanes);
				LLVMTypeRef  i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVMValueRef v0     = LLVM().LLVMBuildInsertElement(
                    m_builder.get(),
                    LLVM().LLVMGetUndef(vec_ty),
                    scalar,
                    LLVM().LLVMConstInt(i32_ty, 0, false),
                    "splat.ins"
                );
				std::vector<LLVMValueRef> zeros(lanes, LLVM().LLVMConstInt(i32_ty, 0, false));
				LLVMValueRef mask = LLVM().LLVMConstVector(zeros.data(), lanes);
				return LLVM().LLVMBuildShuffleVector(
					m_builder.get(),
					v0,
					LLVM().LLVMGetUndef(vec_ty),
					mask,
					name
				);
			}

			LLVMValueRef EmitVecActiveLaneMask(LLVMValueRef count_i64, unsigned lanes)
			{
				LLVMTypeRef               i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				std::vector<LLVMValueRef> iota(lanes);
				for (unsigned i = 0; i < lanes; ++i)
					iota[i] = LLVM().LLVMConstInt(i64_ty, i, false);
				LLVMValueRef idx_vec = LLVM().LLVMConstVector(iota.data(), lanes);
				LLVMValueRef cnt_vec = EmitVecSplat(count_i64, lanes, "mask.cnt");
				return LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntULT,
					idx_vec,
					cnt_vec,
					"mask.first"
				);
			}

			static std::string VectorIntrinsicSuffix(const Type& vec_type)
			{
				std::string s = "v" + std::to_string(vec_type.array_length);
				if (vec_type.IsVectorMask())
					return s + "i1";
				if (vec_type.IsFloatVector())
					return s + "f" + std::to_string(vec_type.element->bit_width);
				return s + "i" + std::to_string(vec_type.element->bit_width);
			}

			LLVMValueRef EmitIntrinsicCall(
				const std::string&               intrinsic_name,
				LLVMTypeRef                      ret_ty,
				const std::vector<LLVMTypeRef>&  param_tys,
				const std::vector<LLVMValueRef>& args,
				const char*                      call_name
			)
			{
				LLVMTypeRef fty = LLVM().LLVMFunctionType(
					ret_ty,
					const_cast<LLVMTypeRef*>(param_tys.data()),
					static_cast<unsigned>(param_tys.size()),
					0
				);
				LLVMValueRef fn =
					LLVM().LLVMGetNamedFunction(m_module.get(), intrinsic_name.c_str());
				if (!fn)
					fn = LLVM().LLVMAddFunction(m_module.get(), intrinsic_name.c_str(), fty);
				return LLVM().LLVMBuildCall2(
					m_builder.get(),
					fty,
					fn,
					const_cast<LLVMValueRef*>(args.data()),
					static_cast<unsigned>(args.size()),
					call_name
				);
			}

			// Emit a private constant-time portable PEXT/PDEP helper once per module when
			// BMI2 is unavailable (e.g. AArch64 or baseline x86-64).
			LLVMValueRef EmitPortablePextPdepCall(
				bool          is_pext,
				std::uint32_t bits,
				LLVMValueRef  val,
				LLVMValueRef  mask
			)
			{
				const std::string fn_name =
					std::string("__rhenium_") + (is_pext ? "pext" : "pdep")
					+ std::to_string(bits);
				LLVMTypeRef  ity     = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
				LLVMTypeRef  ptys[2] = {ity, ity};
				LLVMTypeRef  fty     = LLVM().LLVMFunctionType(ity, ptys, 2, 0);
				LLVMValueRef fn      = LLVM().LLVMGetNamedFunction(m_module.get(), fn_name.c_str());
				if (!fn)
				{
					fn = LLVM().LLVMAddFunction(m_module.get(), fn_name.c_str(), fty);
					LLVM().LLVMSetLinkage(fn, LLVMInternalLinkage);
					if (IsX86Target() && IsBareMetalTarget())
						AddAttribute(fn, LLVMAttributeFunctionIndex, "noredzone");
					LLVMBasicBlockRef saved_bb = LLVM().LLVMGetInsertBlock(m_builder.get());
					LLVMBasicBlockRef entry =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "entry");
					LLVMBasicBlockRef loop =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "loop");
					LLVMBasicBlockRef done =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "done");
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), entry);
					LLVMValueRef p_val  = LLVM().LLVMGetParam(fn, 0);
					LLVMValueRef p_mask = LLVM().LLVMGetParam(fn, 1);
					LLVMValueRef zero   = LLVM().LLVMConstInt(ity, 0, false);
					LLVMValueRef one    = LLVM().LLVMConstInt(ity, 1, false);
					LLVM().LLVMBuildBr(m_builder.get(), loop);

					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), loop);
					LLVMValueRef i_phi   = LLVM().LLVMBuildPhi(m_builder.get(), ity, "i");
					LLVMValueRef res_phi = LLVM().LLVMBuildPhi(m_builder.get(), ity, "res");
					LLVMValueRef dst_phi = LLVM().LLVMBuildPhi(m_builder.get(), ity, "dst");
					// Constant-time per-bit iteration: no branch on mask bits!
					LLVMValueRef m_bit = LLVM().LLVMBuildAnd(
						m_builder.get(),
						LLVM().LLVMBuildLShr(m_builder.get(), p_mask, i_phi, "msh"),
						one,
						"mbit"
					);
					LLVMValueRef m_set = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntNE,
						m_bit,
						zero,
						"mset"
					);
					LLVMValueRef contrib = nullptr;
					if (is_pext)
					{
						LLVMValueRef v_bit = LLVM().LLVMBuildAnd(
							m_builder.get(),
							LLVM().LLVMBuildLShr(m_builder.get(), p_val, i_phi, "vsh"),
							one,
							"vbit"
						);
						LLVMValueRef shifted =
							LLVM().LLVMBuildShl(m_builder.get(), v_bit, dst_phi, "pext.sh");
						contrib = LLVM().LLVMBuildSelect(
							m_builder.get(),
							m_set,
							shifted,
							zero,
							"pext.c"
						);
					}
					else
					{
						LLVMValueRef v_bit = LLVM().LLVMBuildAnd(
							m_builder.get(),
							LLVM().LLVMBuildLShr(m_builder.get(), p_val, dst_phi, "vsh"),
							one,
							"vbit"
						);
						LLVMValueRef shifted =
							LLVM().LLVMBuildShl(m_builder.get(), v_bit, i_phi, "pdep.sh");
						contrib = LLVM().LLVMBuildSelect(
							m_builder.get(),
							m_set,
							shifted,
							zero,
							"pdep.c"
						);
					}
					LLVMValueRef res_next =
						LLVM().LLVMBuildOr(m_builder.get(), res_phi, contrib, "res.next");
					LLVMValueRef dst_next =
						LLVM().LLVMBuildAdd(m_builder.get(), dst_phi, m_bit, "dst.next");
					LLVMValueRef i_next =
						LLVM().LLVMBuildAdd(m_builder.get(), i_phi, one, "i.next");
					LLVMValueRef cont = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntULT,
						i_next,
						LLVM().LLVMConstInt(ity, bits, false),
						"cont"
					);
					LLVM().LLVMBuildCondBr(m_builder.get(), cont, loop, done);

					LLVMValueRef      i_vals[2]   = {zero, i_next};
					LLVMValueRef      res_vals[2] = {zero, res_next};
					LLVMValueRef      dst_vals[2] = {zero, dst_next};
					LLVMBasicBlockRef bbs[2]      = {entry, loop};
					LLVM().LLVMAddIncoming(i_phi, i_vals, bbs, 2);
					LLVM().LLVMAddIncoming(res_phi, res_vals, bbs, 2);
					LLVM().LLVMAddIncoming(dst_phi, dst_vals, bbs, 2);

					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), done);
					LLVM().LLVMBuildRet(m_builder.get(), res_next);
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), saved_bb);
				}
				LLVMValueRef args[2] = {val, mask};
				return LLVM().LLVMBuildCall2(m_builder.get(), fty, fn, args, 2, "pextdep.sw");
			}

			// Emit a private constant-time portable 64x64->128 GF(2) carry-less multiply helper
			// when PCLMULQDQ/PMULL is unavailable.
			LLVMValueRef EmitPortableClmul64Call(LLVMValueRef a, LLVMValueRef b)
			{
				const char*  fn_name = "__rhenium_clmul64";
				LLVMTypeRef  i64_ty  = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef  i128_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 128);
				LLVMTypeRef  ptys[2] = {i64_ty, i64_ty};
				LLVMTypeRef  fty     = LLVM().LLVMFunctionType(i128_ty, ptys, 2, 0);
				LLVMValueRef fn      = LLVM().LLVMGetNamedFunction(m_module.get(), fn_name);
				if (!fn)
				{
					fn = LLVM().LLVMAddFunction(m_module.get(), fn_name, fty);
					LLVM().LLVMSetLinkage(fn, LLVMInternalLinkage);
					if (IsX86Target() && IsBareMetalTarget())
						AddAttribute(fn, LLVMAttributeFunctionIndex, "noredzone");
					LLVMBasicBlockRef saved_bb = LLVM().LLVMGetInsertBlock(m_builder.get());
					LLVMBasicBlockRef entry =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "entry");
					LLVMBasicBlockRef loop =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "loop");
					LLVMBasicBlockRef done =
						LLVM().LLVMAppendBasicBlockInContext(m_context.get(), fn, "done");
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), entry);
					LLVMValueRef pa   = LLVM().LLVMBuildZExt(m_builder.get(), LLVM().LLVMGetParam(fn, 0), i128_ty, "pa");
					LLVMValueRef pb   = LLVM().LLVMGetParam(fn, 1);
					LLVMValueRef z64  = LLVM().LLVMConstInt(i64_ty, 0, false);
					LLVMValueRef o64  = LLVM().LLVMConstInt(i64_ty, 1, false);
					LLVMValueRef z128 = LLVM().LLVMConstInt(i128_ty, 0, false);
					LLVM().LLVMBuildBr(m_builder.get(), loop);

					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), loop);
					LLVMValueRef i_phi   = LLVM().LLVMBuildPhi(m_builder.get(), i64_ty, "i");
					LLVMValueRef acc_phi = LLVM().LLVMBuildPhi(m_builder.get(), i128_ty, "acc");
					LLVMValueRef b_bit   = LLVM().LLVMBuildAnd(
                        m_builder.get(),
                        LLVM().LLVMBuildLShr(m_builder.get(), pb, i_phi, "bsh"),
                        o64,
                        "bbit"
                    );
					LLVMValueRef b_set = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntNE,
						b_bit,
						z64,
						"bset"
					);
					LLVMValueRef i128 = LLVM().LLVMBuildZExt(m_builder.get(), i_phi, i128_ty, "i128");
					LLVMValueRef term = LLVM().LLVMBuildSelect(
						m_builder.get(),
						b_set,
						LLVM().LLVMBuildShl(m_builder.get(), pa, i128, "ash"),
						z128,
						"term"
					);
					LLVMValueRef acc_next =
						LLVM().LLVMBuildXor(m_builder.get(), acc_phi, term, "acc.next");
					LLVMValueRef i_next =
						LLVM().LLVMBuildAdd(m_builder.get(), i_phi, o64, "i.next");
					LLVMValueRef cont = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntULT,
						i_next,
						LLVM().LLVMConstInt(i64_ty, 64, false),
						"cont"
					);
					LLVM().LLVMBuildCondBr(m_builder.get(), cont, loop, done);

					LLVMValueRef      i_vals[2]   = {z64, i_next};
					LLVMValueRef      acc_vals[2] = {z128, acc_next};
					LLVMBasicBlockRef bbs[2]      = {entry, loop};
					LLVM().LLVMAddIncoming(i_phi, i_vals, bbs, 2);
					LLVM().LLVMAddIncoming(acc_phi, acc_vals, bbs, 2);

					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), done);
					LLVM().LLVMBuildRet(m_builder.get(), acc_next);
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), saved_bb);
				}
				LLVMValueRef args[2] = {a, b};
				return LLVM().LLVMBuildCall2(m_builder.get(), fty, fn, args, 2, "clmul.sw");
			}

			LLVMTypeRef LowerType(const Type& type) const
			{
				switch (type.kind)
				{
					case Type::Kind::Void: return LLVM().LLVMVoidTypeInContext(m_context.get());
					case Type::Kind::Bool: return LLVM().LLVMInt1TypeInContext(m_context.get());
					case Type::Kind::Integer:
					case Type::Kind::Enum:
						return LLVM().LLVMIntTypeInContext(m_context.get(), type.bit_width);
					case Type::Kind::Float:
						switch (type.bit_width)
						{
							case 16: return LLVM().LLVMHalfTypeInContext(m_context.get());
							case 32: return LLVM().LLVMFloatTypeInContext(m_context.get());
							case 64: return LLVM().LLVMDoubleTypeInContext(m_context.get());
							case 128: return LLVM().LLVMFP128TypeInContext(m_context.get());
							default: return LLVM().LLVMDoubleTypeInContext(m_context.get());
						}
					case Type::Kind::Vector:
						return LLVM().LLVMVectorType(
							LowerType(*type.element),
							static_cast<unsigned>(type.array_length)
						);
					case Type::Kind::VectorMask:
						return LLVM().LLVMVectorType(
							LLVM().LLVMInt1TypeInContext(m_context.get()),
							static_cast<unsigned>(type.array_length)
						);
					case Type::Kind::Array:
						return LLVM().LLVMArrayType2(LowerType(*type.element), type.array_length);
					case Type::Kind::Struct:
						{
							const auto found = m_struct_types.find(type.name);
							if (found != m_struct_types.end())
								return found->second;
							return LLVM().LLVMInt8TypeInContext(m_context.get());
						}
					case Type::Kind::Union:
						{
							const auto found = m_union_types.find(type.name);
							if (found != m_union_types.end())
								return found->second;
							return LLVM().LLVMInt8TypeInContext(m_context.get());
						}
					case Type::Kind::Slice: return SliceStructType();
					case Type::Kind::DynamicArray:
					case Type::Kind::Pointer:
					case Type::Kind::Null:
						return LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
					case Type::Kind::UntypedInteger:
						return LLVM().LLVMInt64TypeInContext(m_context.get());
					case Type::Kind::UntypedFloat:
						return LLVM().LLVMDoubleTypeInContext(m_context.get());
					case Type::Kind::Error: return LLVM().LLVMInt8TypeInContext(m_context.get());
				}
				return LLVM().LLVMInt8TypeInContext(m_context.get());
			}

			LLVMTypeRef SliceStructType() const
			{
				LLVMTypeRef fields[2] = {
					LLVM().LLVMPointerTypeInContext(m_context.get(), 0),
					LLVM().LLVMInt64TypeInContext(m_context.get()),
				};
				return LLVM().LLVMStructTypeInContext(m_context.get(), fields, 2, 0);
			}

			LLVMValueRef PackSlice(LLVMValueRef pointer, LLVMValueRef length)
			{
				LLVMValueRef slice = LLVM().LLVMGetUndef(SliceStructType());
				slice = LLVM().LLVMBuildInsertValue(m_builder.get(), slice, pointer, 0, "slice.ptr");
				slice = LLVM().LLVMBuildInsertValue(m_builder.get(), slice, length, 1, "slice.len");
				return slice;
			}

			void AddValueAttribute(
				LLVMValueRef  function,
				unsigned      index,
				const char*   name,
				std::uint64_t val
			)
			{
				const unsigned kind = LLVM().LLVMGetEnumAttributeKindForName(
					name,
					std::char_traits<char>::length(name)
				);
				if (kind != 0)
					LLVM().LLVMAddAttributeAtIndex(
						function,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), kind, val)
					);
			}

			void AddCallValueAttribute(
				LLVMValueRef  call,
				unsigned      index,
				const char*   name,
				std::uint64_t val
			)
			{
				const unsigned kind = LLVM().LLVMGetEnumAttributeKindForName(
					name,
					std::char_traits<char>::length(name)
				);
				if (kind != 0)
					LLVM().LLVMAddCallSiteAttribute(
						call,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), kind, val)
					);
			}

			void AddCapturesNoneAttribute(LLVMValueRef function, unsigned index)
			{
				// LLVM 21+ replaced `nocapture` with `captures(none)` (`captures` enum val 0).
				const unsigned cap_kind = LLVM().LLVMGetEnumAttributeKindForName("captures", 8);
				if (cap_kind != 0)
				{
					LLVM().LLVMAddAttributeAtIndex(
						function,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), cap_kind, 0)
					);
					return;
				}
				const unsigned nocap_kind = LLVM().LLVMGetEnumAttributeKindForName("nocapture", 9);
				if (nocap_kind != 0)
					LLVM().LLVMAddAttributeAtIndex(
						function,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), nocap_kind, 0)
					);
			}

			void AddAttribute(LLVMValueRef function, unsigned index, const char* name)
			{
				const unsigned kind = LLVM().LLVMGetEnumAttributeKindForName(
					name,
					std::char_traits<char>::length(name)
				);
				if (kind != 0)
					LLVM().LLVMAddAttributeAtIndex(
						function,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), kind, 0)
					);
			}

			void AddCallAttribute(LLVMValueRef call, unsigned index, const char* name)
			{
				const unsigned kind = LLVM().LLVMGetEnumAttributeKindForName(
					name,
					std::char_traits<char>::length(name)
				);
				if (kind != 0)
					LLVM().LLVMAddCallSiteAttribute(
						call,
						index,
						LLVM().LLVMCreateEnumAttribute(m_context.get(), kind, 0)
					);
			}

			const char* ExtensionAttribute(const Type& type) const
			{
				// AAPCS64 (AArch64 Linux/ELF) passes narrow integers unextended in registers,
				// so callers do not sign/zero-extend and callees must extend internally;
				// Darwin arm64 and System V x86-64 require `signext`/`zeroext` for < 32-bit;
				// RV64 psABI additionally requires `signext` for all 32-bit integers.
				if (IsAArch64Target() && !IsDarwinTarget())
					return nullptr;
				if (IsRISCV64Target()
				    && (type.kind == Type::Kind::Integer || type.kind == Type::Kind::Enum)
				    && type.bit_width == 32)
					return "signext";
				if (type.WithoutSecret() == Type::Bool()
				    || ((type.kind == Type::Kind::Integer || type.kind == Type::Kind::Enum)
				        && type.bit_width < 32))
					return type.is_signed ? "signext" : "zeroext";
				return nullptr;
			}

			void DeclareStructs()
			{
				for (const auto& [name, symbol]: m_semantics.structs)
				{
					(void)symbol;
					m_struct_types.emplace(
						name,
						LLVM().LLVMStructCreateNamed(m_context.get(), name.c_str())
					);
				}
				for (const auto& [name, symbol]: m_semantics.unions)
				{
					(void)symbol;
					m_union_types.emplace(
						name,
						LLVM().LLVMStructCreateNamed(m_context.get(), name.c_str())
					);
				}
				for (const auto& [name, symbol]: m_semantics.structs)
				{
					if (symbol.is_opaque)
						continue;
					std::vector<LLVMTypeRef> field_types;
					field_types.reserve(symbol.fields.size());
					for (const StructFieldSymbol& field: symbol.fields)
						field_types.push_back(LowerType(field.type));
					LLVM().LLVMStructSetBody(
						m_struct_types.at(name),
						field_types.data(),
						static_cast<unsigned>(field_types.size()),
						0
					);
				}
				for (const auto& [name, symbol]: m_semantics.unions)
				{
					std::vector<LLVMTypeRef> body;
					body.push_back(LLVM().LLVMIntTypeInContext(m_context.get(), symbol.tag_bit_width));
					if (symbol.payload_size != 0)
					{
						const std::uint64_t unit_bytes =
							std::clamp<std::uint64_t>(symbol.payload_align, 1, 16);
						const std::uint64_t unit_count =
							(symbol.payload_size + unit_bytes - 1) / unit_bytes;
						LLVMTypeRef unit_type = LLVM().LLVMIntTypeInContext(
							m_context.get(),
							static_cast<unsigned>(unit_bytes * 8u)
						);
						body.push_back(LLVM().LLVMArrayType2(unit_type, unit_count));
					}
					LLVM().LLVMStructSetBody(
						m_union_types.at(name),
						body.data(),
						static_cast<unsigned>(body.size()),
						0
					);
				}
			}

			const Expr* ResolveConstantStructFieldExpr(const Expr& expression) const
			{
				if (expression.kind != Expr::Kind::Member || !expression.first)
					return nullptr;
				const ExpressionInfo* base_info = m_semantics.Get(expression.first.get());
				if (!base_info || base_info->type.kind != Type::Kind::Struct)
					return nullptr;
				const auto struct_it = m_semantics.structs.find(base_info->type.name);
				if (struct_it == m_semantics.structs.end())
					return nullptr;
				const auto field_it = struct_it->second.field_indices.find(expression.text);
				if (field_it == struct_it->second.field_indices.end())
					return nullptr;
				const std::uint32_t target_index = field_it->second;

				const Expr* base_expr = expression.first.get();
				for (int depth = 0; depth < 32 && base_expr; ++depth)
				{
					if (base_expr->kind == Expr::Kind::Name)
					{
						const auto g = m_semantics.globals.find(base_expr->text);
						if (g != m_semantics.globals.end() && g->second.declaration
						    && g->second.declaration->value)
						{
							base_expr = g->second.declaration->value.get();
							continue;
						}
						return nullptr;
					}
					if (base_expr->kind == Expr::Kind::Member)
					{
						const auto resolved_g = m_semantics.resolved_globals.find(base_expr);
						if (resolved_g != m_semantics.resolved_globals.end())
						{
							const auto g = m_semantics.globals.find(resolved_g->second);
							if (g != m_semantics.globals.end() && g->second.declaration
							    && g->second.declaration->value)
							{
								base_expr = g->second.declaration->value.get();
								continue;
							}
							return nullptr;
						}
						base_expr = ResolveConstantStructFieldExpr(*base_expr);
						continue;
					}
					break;
				}
				if (!base_expr || base_expr->kind != Expr::Kind::CompoundLiteral)
					return nullptr;
				for (std::size_t index = 0; index < base_expr->initializers.size(); ++index)
				{
					const Expr::InitializerItem& item = base_expr->initializers[index];
					if (item.field_name.empty())
					{
						if (index == target_index)
							return item.value.get();
					}
					else if (item.field_name == expression.text)
						return item.value.get();
				}
				return nullptr;
			}

			LLVMValueRef BuildUnionConstant(
				const UnionSymbol& tagged,
				std::uint32_t      tag,
				LLVMValueRef       payload_const
			)
			{
				LLVMTypeRef  i8_type  = LLVM().LLVMInt8TypeInContext(m_context.get());
				LLVMTypeRef  tag_type = LLVM().LLVMIntTypeInContext(m_context.get(), tagged.tag_bit_width);
				LLVMValueRef tag_val  = LLVM().LLVMConstInt(tag_type, tag, false);
				if (tagged.payload_size == 0)
					return LLVM().LLVMConstNamedStruct(m_union_types.at(tagged.name), &tag_val, 1);

				std::vector<LLVMValueRef> parts;
				parts.push_back(tag_val);
				const std::uint64_t tag_bytes = tagged.tag_bit_width / 8u;
				if (tagged.payload_offset > tag_bytes)
					parts.push_back(
						LLVM().LLVMConstNull(
							LLVM().LLVMArrayType2(i8_type, tagged.payload_offset - tag_bytes)
						)
					);
				std::uint64_t written = tagged.payload_offset;
				if (payload_const)
				{
					parts.push_back(payload_const);
					written += LLVM().LLVMABISizeOfType(
						m_target_data.get(),
						LLVM().LLVMTypeOf(payload_const)
					);
				}
				if (tagged.size > written)
					parts.push_back(
						LLVM().LLVMConstNull(LLVM().LLVMArrayType2(i8_type, tagged.size - written))
					);
				return LLVM().LLVMConstStructInContext(
					m_context.get(),
					parts.data(),
					static_cast<unsigned>(parts.size()),
					1
				);
			}

			void DeclareGlobals()
			{
				for (const auto& iface: m_semantics.imported_modules)
				{
					if (!iface || !iface->module)
						continue;
					for (const auto& declaration: iface->module->declarations)
					{
						if (declaration->kind != Decl::Kind::Global || !declaration->global)
							continue;
						const GlobalDecl& global = *declaration->global;
						const std::string key    = iface->alias + "." + global.name;
						const auto        symbol = m_semantics.globals.find(key);
						if (symbol == m_semantics.globals.end())
							continue;
						LLVMTypeRef type = LowerType(symbol->second.type);
						LLVMValueRef initializer =
							global.value ? EmitConstant(*global.value, symbol->second.type)
							             : nullptr;
						LLVMTypeRef global_type =
							initializer ? LLVM().LLVMTypeOf(initializer) : type;
						LLVMValueRef value = LLVM().LLVMGetNamedGlobal(
							m_module.get(),
							symbol->second.link_name.c_str()
						);
						if (!value)
						{
							value = LLVM().LLVMAddGlobal(
								m_module.get(),
								global_type,
								symbol->second.link_name.c_str()
							);
							if (symbol->second.type.kind == Type::Kind::Union)
							{
								if (const auto u = m_semantics.unions.find(symbol->second.type.name);
								    u != m_semantics.unions.end() && u->second.align > 1)
									LLVM().LLVMSetAlignment(
										value, static_cast<unsigned>(u->second.align)
									);
							}
							LLVM().LLVMSetGlobalConstant(value, 1);
							LLVM().LLVMSetLinkage(value, LLVMExternalLinkage);
						}
						m_globals.emplace(key, value);
						m_const_globals.insert(key);
						if (initializer)
							m_global_initializers.emplace(key, initializer);
						if (global.value)
							if (auto bits = EvaluateConstantBits(*global.value, symbol->second.type))
								m_global_int_values.emplace(key, *bits);
					}
				}
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Global || !declaration->global)
						continue;
					const GlobalDecl& global = *declaration->global;
					const auto        symbol = m_semantics.globals.find(global.name);
					if (symbol == m_semantics.globals.end())
						continue;
					LLVMTypeRef  type        = LowerType(symbol->second.type);
					LLVMValueRef initializer = EmitConstant(*global.value, symbol->second.type);
					if (!initializer)
					{
						AddError(global.span, "global initializer is not a compile-time constant");
						initializer = LLVM().LLVMConstNull(type);
					}
					LLVMTypeRef  global_type = LLVM().LLVMTypeOf(initializer);
					if (LLVM().LLVMGetNamedGlobal(m_module.get(), symbol->second.link_name.c_str())
					    != nullptr)
					{
						AddError(
							global.span,
							"native symbol `" + symbol->second.link_name
								+ "` collides with an existing global"
						);
						continue;
					}
					LLVMValueRef value       = LLVM().LLVMAddGlobal(
                        m_module.get(),
                        global_type,
                        symbol->second.link_name.c_str()
                    );
					if (symbol->second.type.kind == Type::Kind::Union)
					{
						if (const auto u = m_semantics.unions.find(symbol->second.type.name);
						    u != m_semantics.unions.end() && u->second.align > 1)
							LLVM().LLVMSetAlignment(value, static_cast<unsigned>(u->second.align));
					}
					LLVM().LLVMSetInitializer(value, initializer);
					LLVM().LLVMSetGlobalConstant(value, 1);
					if (!global.is_pub)
						LLVM().LLVMSetLinkage(value, LLVMInternalLinkage);
					m_globals.emplace(global.name, value);
					m_const_globals.insert(global.name);
					m_global_initializers.emplace(global.name, initializer);
					if (auto bits = EvaluateConstantBits(*global.value, symbol->second.type))
						m_global_int_values.emplace(global.name, *bits);
					// Record definitive non-interposable internal `const` integer array bounds
					// directly from the lowered LLVM constant initializer.
					if (!global.is_pub && initializer
					    && symbol->second.type.kind == Type::Kind::Array
					    && symbol->second.type.element
					    && symbol->second.type.element->IsConcreteInteger()
					    && !symbol->second.type.element->is_secret)
					{
						const Type&         et = *symbol->second.type.element;
						const std::uint32_t w  = et.bit_width;
						LLVMTypeRef         it = LLVM().LLVMTypeOf(initializer);
						if ((w == 8 || w == 16 || w == 32 || w == 64)
						    && LLVM().LLVMGetTypeKind(it) == LLVMArrayTypeKind)
						{
							const std::uint64_t len = LLVM().LLVMGetArrayLength2(it);
							if (len > 0 && len <= 65536)
							{
								ConstArrayRangeInfo info;
								info.is_signed = et.is_signed;
								info.bit_width = w;
								bool all_const = true;
								if (!et.is_signed)
									info.u64_values.reserve(static_cast<std::size_t>(len));
								for (std::uint64_t idx = 0; idx < len; ++idx)
								{
									LLVMValueRef elem = LLVM().LLVMGetAggregateElement(
										initializer,
										static_cast<unsigned>(idx)
									);
									if (!elem || !LLVM().LLVMIsAConstantInt(elem))
									{
										all_const = false;
										break;
									}
									Int128 cur = 0;
									if (et.is_signed)
									{
										const std::uint64_t raw =
											LLVM().LLVMConstIntGetZExtValue(elem);
										cur = static_cast<Int128>(SignExtendBits(raw, w));
									}
									else
									{
										const std::uint64_t raw =
											MaskBits(LLVM().LLVMConstIntGetZExtValue(elem), w);
										cur = static_cast<Int128>(raw);
										info.u64_values.push_back(raw);
									}
									if (idx == 0)
									{
										info.min_val = cur;
										info.max_val = cur;
									}
									else
									{
										if (cur < info.min_val)
											info.min_val = cur;
										if (cur > info.max_val)
											info.max_val = cur;
									}
								}
								if (all_const)
									m_const_array_info.emplace(global.name, std::move(info));
							}
						}
					}
				}
			}

			std::optional<std::uint64_t> EvaluateConstantBits(
				const Expr& expression,
				const Type& expected
			) const
			{
				if (expected != Type::Bool() && expected.kind != Type::Kind::Enum
				    && (!expected.IsConcreteInteger() || expected.bit_width > 64))
					return std::nullopt;
				const std::uint32_t width =
					expected == Type::Bool() ? 1u : expected.bit_width;
				switch (expression.kind)
				{
					case Expr::Kind::Integer:
						return MaskBits(expression.integer_value, width);
					case Expr::Kind::Bool:
						return expression.bool_value ? std::uint64_t{1} : std::uint64_t{0};
					case Expr::Kind::ByteCharacter:
						{
							const std::vector<std::uint8_t> bytes =
								DecodeByteLiteral(expression.text).bytes;
							return bytes.empty() ? std::uint64_t{0}
							                     : static_cast<std::uint64_t>(bytes.front());
						}
					case Expr::Kind::Sizeof:
					case Expr::Kind::Alignof:
						{
							const ExpressionInfo* info = m_semantics.Get(&expression);
							return info && info->interval.known
							         ? std::optional<std::uint64_t>(
										   MaskBits(info->interval.lower, width)
									   )
							         : std::nullopt;
						}
					case Expr::Kind::EnumShorthand:
						{
							const ExpressionInfo* info = m_semantics.Get(&expression);
							return info && info->interval.known
							         ? std::optional<std::uint64_t>(
										   MaskBits(info->interval.lower, width)
									   )
							         : std::nullopt;
						}
					case Expr::Kind::Name:
						{
							const auto rg  = m_semantics.resolved_globals.find(&expression);
							const auto key = rg != m_semantics.resolved_globals.end()
							                   ? rg->second
							                   : expression.text;
							const auto found = m_global_int_values.find(key);
							return found == m_global_int_values.end()
							         ? std::nullopt
							         : std::optional<std::uint64_t>(
										   MaskBits(found->second, width)
									   );
						}
					case Expr::Kind::Member:
						{
							if (const auto rg = m_semantics.resolved_globals.find(&expression);
							    rg != m_semantics.resolved_globals.end())
							{
								const auto found = m_global_int_values.find(rg->second);
								if (found != m_global_int_values.end())
									return MaskBits(found->second, width);
							}
							const ExpressionInfo* info = m_semantics.Get(&expression);
							if (info && info->signed_constant.known)
								return MaskBits(
									static_cast<std::uint64_t>(info->signed_constant.value),
									width
								);
							if (info && info->interval.known
							    && info->interval.lower == info->interval.upper)
								return MaskBits(info->interval.lower, width);
							if (expression.text == "len" && expression.first)
							{
								const ExpressionInfo* base = m_semantics.Get(expression.first.get());
								if (base && base->type.kind == Type::Kind::Array)
									return MaskBits(base->type.array_length, width);
							}
							if (const Expr* field_expr = ResolveConstantStructFieldExpr(expression))
								return EvaluateConstantBits(*field_expr, expected);
							return std::nullopt;
						}
					case Expr::Kind::Unary:
						{
							if (!expression.first)
								return std::nullopt;
							const ExpressionInfo* operand_info =
								m_semantics.Get(expression.first.get());
							const Type operand_type = operand_info ? operand_info->type : expected;
							auto operand = EvaluateConstantBits(*expression.first, operand_type);
							if (!operand)
								return std::nullopt;
							if (expression.text == "+")
								return MaskBits(*operand, width);
							if (expression.text == "-")
								return MaskBits(std::uint64_t{0} - *operand, width);
							if (expression.text == "!")
								return *operand == 0 ? std::uint64_t{1} : std::uint64_t{0};
							if (expression.text == "~")
								return MaskBits(~(*operand), width);
							return std::nullopt;
						}
					case Expr::Kind::Binary:
						{
							if (!expression.first || !expression.second)
								return std::nullopt;
							const ExpressionInfo* left_info =
								m_semantics.Get(expression.first.get());
							const ExpressionInfo* right_info =
								m_semantics.Get(expression.second.get());
							if (!left_info || !right_info)
								return std::nullopt;
							auto lhs = EvaluateConstantBits(*expression.first, left_info->type);
							auto rhs = EvaluateConstantBits(*expression.second, right_info->type);
							if (!lhs || !rhs)
								return std::nullopt;
							if (expression.text == "&&")
								return (*lhs != 0 && *rhs != 0) ? 1 : 0;
							if (expression.text == "||")
								return (*lhs != 0 || *rhs != 0) ? 1 : 0;
							const std::uint32_t op_width =
								left_info->type == Type::Bool() ? 1u : left_info->type.bit_width;
							const bool op_signed = left_info->type.is_signed;
							if (expression.text == "==")
								return MaskBits(*lhs, op_width) == MaskBits(*rhs, op_width) ? 1 : 0;
							if (expression.text == "!=")
								return MaskBits(*lhs, op_width) != MaskBits(*rhs, op_width) ? 1 : 0;
							if (expression.text == "<" || expression.text == "<="
							    || expression.text == ">" || expression.text == ">=")
							{
								if (op_signed)
								{
									const std::int64_t a = SignExtendBits(*lhs, op_width);
									const std::int64_t b = SignExtendBits(*rhs, op_width);
									if (expression.text == "<")
										return a < b ? 1 : 0;
									if (expression.text == "<=")
										return a <= b ? 1 : 0;
									if (expression.text == ">")
										return a > b ? 1 : 0;
									return a >= b ? 1 : 0;
								}
								const std::uint64_t a = MaskBits(*lhs, op_width);
								const std::uint64_t b = MaskBits(*rhs, op_width);
								if (expression.text == "<")
									return a < b ? 1 : 0;
								if (expression.text == "<=")
									return a <= b ? 1 : 0;
								if (expression.text == ">")
									return a > b ? 1 : 0;
								return a >= b ? 1 : 0;
							}
							if (expression.text == "+")
								return MaskBits(*lhs + *rhs, width);
							if (expression.text == "-")
								return MaskBits(*lhs - *rhs, width);
							if (expression.text == "*")
								return MaskBits(*lhs * *rhs, width);
							if (expression.text == "/")
							{
								if (op_signed)
								{
									const std::int64_t a = SignExtendBits(*lhs, op_width);
									const std::int64_t b = SignExtendBits(*rhs, op_width);
									if (b == 0)
										return std::nullopt;
									if (b == -1)
										return MaskBits(std::uint64_t{0} - *lhs, width);
									return MaskBits(static_cast<std::uint64_t>(a / b), width);
								}
								const std::uint64_t b = MaskBits(*rhs, op_width);
								return b == 0 ? std::nullopt
								              : std::optional<std::uint64_t>(
													MaskBits(MaskBits(*lhs, op_width) / b, width)
												);
							}
							if (expression.text == "%")
							{
								if (op_signed)
								{
									const std::int64_t a = SignExtendBits(*lhs, op_width);
									const std::int64_t b = SignExtendBits(*rhs, op_width);
									if (b == 0)
										return std::nullopt;
									if (b == -1)
										return std::uint64_t{0};
									return MaskBits(static_cast<std::uint64_t>(a % b), width);
								}
								const std::uint64_t b = MaskBits(*rhs, op_width);
								return b == 0 ? std::nullopt
								              : std::optional<std::uint64_t>(
													MaskBits(MaskBits(*lhs, op_width) % b, width)
												);
							}
							if (expression.text == "&")
								return MaskBits(*lhs & *rhs, width);
							if (expression.text == "|")
								return MaskBits(*lhs | *rhs, width);
							if (expression.text == "^")
								return MaskBits(*lhs ^ *rhs, width);
							if (expression.text == "<<")
							{
								if (*rhs >= width)
									return std::nullopt;
								return MaskBits(*lhs << *rhs, width);
							}
							if (expression.text == ">>")
							{
								if (*rhs >= width)
									return std::nullopt;
								if (op_signed)
									return MaskBits(
										static_cast<std::uint64_t>(
											SignExtendBits(*lhs, op_width) >> *rhs
										),
										width
									);
								return MaskBits(MaskBits(*lhs, op_width) >> *rhs, width);
							}
							return std::nullopt;
						}
					case Expr::Kind::Conditional:
						{
							if (!expression.first || !expression.second || !expression.third)
								return std::nullopt;
							auto cond = EvaluateConstantBits(*expression.first, Type::Bool());
							if (!cond)
								return std::nullopt;
							return EvaluateConstantBits(
								*cond != 0 ? *expression.second : *expression.third,
								expected
							);
						}
					case Expr::Kind::Call:
						{
							if (const ExpressionInfo* call_info = m_semantics.Get(&expression);
							    call_info && call_info->comptime_bool.has_value())
								return *call_info->comptime_bool ? std::uint64_t{1}
								                                 : std::uint64_t{0};
							if (expression.arguments.size() != 1)
								return std::nullopt;
							const ExpressionInfo* source_info =
								m_semantics.Get(expression.arguments.front().get());
							if (!source_info)
								return std::nullopt;
							auto source = EvaluateConstantBits(
								*expression.arguments.front(),
								source_info->type
							);
							if (!source)
								return std::nullopt;
							if (expected == Type::Bool())
								return *source != 0 ? std::uint64_t{1} : std::uint64_t{0};
							if (source_info->type == Type::Bool())
								return *source != 0 ? std::uint64_t{1} : std::uint64_t{0};
							if (source_info->type.is_signed)
								return MaskBits(
									static_cast<std::uint64_t>(
										SignExtendBits(*source, source_info->type.bit_width)
									),
									width
								);
							return MaskBits(*source, width);
						}
					case Expr::Kind::Index:
						{
							if (expression.first && expression.first->kind == Expr::Kind::Member
							    && expression.first->text == "bits" && expression.first->first
							    && expression.second && expression.second->kind == Expr::Kind::Range
							    && expression.second->first)
							{
								const ExpressionInfo* source_info =
									m_semantics.Get(expression.first->first.get());
								if (!source_info || !source_info->type.IsConcreteInteger())
									return std::nullopt;
								auto source = EvaluateConstantBits(
									*expression.first->first,
									source_info->type
								);
								const ExpressionInfo* begin_info =
									m_semantics.Get(expression.second->first.get());
								const std::uint64_t begin = begin_info && begin_info->interval.known
								                              ? begin_info->interval.lower
								                              : expression.second->first->integer_value;
								if (!source || begin >= 64)
									return std::nullopt;
								return MaskBits(*source >> begin, width);
							}
							return std::nullopt;
						}
					default: return std::nullopt;
				}
			}

			LLVMValueRef EmitFloatConstant(
				const Expr& expression,
				const Type& expected,
				bool        negative = false
			)
			{
				if (expression.kind == Expr::Kind::Unary && expression.first
				    && (expression.text == "+" || expression.text == "-"))
					return EmitFloatConstant(
						*expression.first,
						expected,
						negative != (expression.text == "-")
					);
				if (expression.kind == Expr::Kind::Name || expression.kind == Expr::Kind::Member)
				{
					const auto rg = m_semantics.resolved_globals.find(&expression);
					if (rg != m_semantics.resolved_globals.end())
					{
						const auto found = m_semantics.globals.find(rg->second);
						if (found != m_semantics.globals.end() && found->second.declaration
						    && found->second.declaration->value)
							return EmitFloatConstant(
								*found->second.declaration->value,
								expected,
								negative
							);
						return nullptr;
					}
					if (expression.kind == Expr::Kind::Name)
					{
						const auto found = m_semantics.globals.find(expression.text);
						if (found != m_semantics.globals.end() && found->second.declaration
						    && found->second.declaration->value)
							return EmitFloatConstant(
								*found->second.declaration->value,
								expected,
								negative
							);
						return nullptr;
					}
				}
				if (expression.kind == Expr::Kind::Conditional && expression.first
				    && expression.second && expression.third)
				{
					if (auto cond = EvaluateConstantBits(*expression.first, Type::Bool()))
						return EmitFloatConstant(
							*cond != 0 ? *expression.second : *expression.third,
							expected,
							negative
						);
					return nullptr;
				}
				if (expression.kind != Expr::Kind::Float)
					return nullptr;
				const ParsedFloatLiteral parsed = ParseFloatLiteral(expression.text);
				if (!parsed.valid)
					return nullptr;
				std::string normalized;
				normalized.reserve(parsed.numeric_length + (negative ? 1u : 0u));
				if (negative)
					normalized.push_back('-');
				for (std::size_t index = 0; index < parsed.numeric_length; ++index)
					if (expression.text[index] != '_')
						normalized.push_back(expression.text[index]);
				return LLVM().LLVMConstRealOfStringAndSize(
					LowerType(expected),
					normalized.data(),
					normalized.size()
				);
			}

			LLVMValueRef EmitConstant(const Expr& expression, const Type& expected)
			{
				if (expression.kind == Expr::Kind::Name)
				{
					const auto found = m_global_initializers.find(expression.text);
					if (found != m_global_initializers.end())
						return found->second;
				}
				if (expression.kind == Expr::Kind::Conditional && expression.first
				    && expression.second && expression.third)
				{
					if (auto cond = EvaluateConstantBits(*expression.first, Type::Bool()))
						return EmitConstant(
							*cond != 0 ? *expression.second : *expression.third,
							expected
						);
				}
				if (expected.IsFloat())
					if (LLVMValueRef value = EmitFloatConstant(expression, expected))
						return value;
				if (auto bits = EvaluateConstantBits(expression, expected))
					return LLVM().LLVMConstInt(LowerType(expected), *bits, false);
				const ExpressionInfo* constant_info = m_semantics.Get(&expression);
				if ((expected.IsConcreteInteger() || expected.kind == Type::Kind::Enum
				     || expected == Type::Bool())
				    && constant_info && constant_info->interval.known
				    && constant_info->interval.lower == constant_info->interval.upper)
					return LLVM()
					    .LLVMConstInt(LowerType(expected), constant_info->interval.lower, false);
				if (expression.kind == Expr::Kind::Integer)
					return LLVM()
					    .LLVMConstInt(LowerType(expected), expression.integer_value, false);
				if (expression.kind == Expr::Kind::Bool)
					return LLVM()
					    .LLVMConstInt(LowerType(expected), expression.bool_value ? 1 : 0, false);
				if (expression.kind == Expr::Kind::Null)
					return LLVM().LLVMConstNull(LowerType(expected));
				if (expression.kind == Expr::Kind::ByteCharacter)
				{
					const std::vector<std::uint8_t> bytes =
						DecodeByteLiteral(expression.text).bytes;
					return LLVM().LLVMConstInt(
						LowerType(expected),
						bytes.empty() ? 0 : bytes.front(),
						false
					);
				}
				if (expression.kind == Expr::Kind::Unary && expression.first)
				{
					LLVMValueRef operand = EmitConstant(*expression.first, expected);
					if (!operand)
						return nullptr;
					if (expression.text == "+")
						return operand;
					if (expression.text == "-")
						return LLVM().LLVMConstNeg(operand);
					if (expression.text == "!" || expression.text == "~")
						return LLVM().LLVMConstNot(operand);
				}
				if ((expression.kind == Expr::Kind::ByteString
				     || expression.kind == Expr::Kind::String)
				    && expected.kind == Type::Kind::Array && expected.element)
				{
					const std::vector<std::uint8_t> bytes =
						DecodeByteLiteral(expression.text).bytes;
					std::vector<LLVMValueRef> values;
					values.reserve(bytes.size());
					LLVMTypeRef element_type = LowerType(*expected.element);
					for (std::uint8_t byte: bytes)
						values.push_back(LLVM().LLVMConstInt(element_type, byte, false));
					return LLVM().LLVMConstArray2(element_type, values.data(), values.size());
				}
				if (expected.kind == Type::Kind::Union)
				{
					const auto union_it = m_semantics.unions.find(expected.name);
					if (union_it == m_semantics.unions.end())
						return nullptr;
					const UnionSymbol&    tagged = union_it->second;
					const ExpressionInfo* info   = m_semantics.Get(&expression);
					if (!info || !info->interval.known)
						return nullptr;
					const std::uint32_t tag = static_cast<std::uint32_t>(info->interval.lower);
					if (tag >= tagged.variants.size())
						return nullptr;
					const UnionVariantSymbol& variant = tagged.variants[tag];
					if (variant.type.kind == Type::Kind::Void)
						return BuildUnionConstant(tagged, tag, nullptr);
					const Expr* payload_expr = nullptr;
					if (expression.kind == Expr::Kind::Call && expression.arguments.size() == 1)
						payload_expr = expression.arguments[0].get();
					else if (expression.kind == Expr::Kind::CompoundLiteral
					         && expression.initializers.size() == 1)
						payload_expr = expression.initializers[0].value.get();
					if (!payload_expr)
						return nullptr;
					LLVMValueRef payload_const = EmitConstant(*payload_expr, variant.type);
					if (!payload_const)
						return nullptr;
					return BuildUnionConstant(tagged, tag, payload_const);
				}
				if (expression.kind == Expr::Kind::Member)
				{
					if (const auto rg = m_semantics.resolved_globals.find(&expression);
					    rg != m_semantics.resolved_globals.end())
					{
						const auto found = m_global_initializers.find(rg->second);
						if (found != m_global_initializers.end())
							return found->second;
					}
					if (const Expr* field_expr = ResolveConstantStructFieldExpr(expression))
						return EmitConstant(*field_expr, expected);
					const ExpressionInfo* info = m_semantics.Get(&expression);
					if (info && info->interval.known)
						return LLVM()
						    .LLVMConstInt(LowerType(expected), info->interval.lower, false);
				}
				if (expression.kind == Expr::Kind::EnumShorthand)
				{
					const ExpressionInfo* info = m_semantics.Get(&expression);
					if (info && info->interval.known)
						return LLVM()
						    .LLVMConstInt(LowerType(expected), info->interval.lower, false);
				}
				if (expression.kind == Expr::Kind::Call && expression.arguments.size() == 1
				    && (expected.IsVector() || expected.IsVectorMask()))
				{
					const Type   lane_type =
						expected.IsVectorMask() ? Type::Bool() : *expected.element;
					LLVMValueRef lane = EmitConstant(*expression.arguments[0], lane_type);
					if (!lane)
						return nullptr;
					std::vector<LLVMValueRef> lanes(
						static_cast<std::size_t>(expected.array_length),
						lane
					);
					return LLVM().LLVMConstVector(
						lanes.data(),
						static_cast<unsigned>(lanes.size())
					);
				}
				if (expression.kind == Expr::Kind::CompoundLiteral)
				{
					if (expected.kind == Type::Kind::Struct)
					{
						const auto struct_it = m_semantics.structs.find(expected.name);
						if (struct_it == m_semantics.structs.end())
							return nullptr;
						const StructSymbol&       structure = struct_it->second;
						std::vector<LLVMValueRef> fields(structure.fields.size(), nullptr);
						for (std::size_t index = 0; index < expression.initializers.size(); ++index)
						{
							const Expr::InitializerItem& item = expression.initializers[index];
							if (!item.value)
								return nullptr;
							std::size_t field_index = index;
							if (!item.field_name.empty())
							{
								const auto it = structure.field_indices.find(item.field_name);
								if (it == structure.field_indices.end())
									return nullptr;
								field_index = it->second;
							}
							if (field_index >= fields.size())
								return nullptr;
							fields[field_index] =
								EmitConstant(*item.value, structure.fields[field_index].type);
							if (!fields[field_index])
								return nullptr;
						}
						bool exact_types = true;
						for (std::size_t index = 0; index < fields.size(); ++index)
							if (LLVM().LLVMTypeOf(fields[index])
							    != LowerType(structure.fields[index].type))
								exact_types = false;
						if (exact_types)
							return LLVM().LLVMConstNamedStruct(
								LowerType(expected),
								fields.data(),
								static_cast<unsigned>(fields.size())
							);
						return LLVM().LLVMConstStructInContext(
							m_context.get(),
							fields.data(),
							static_cast<unsigned>(fields.size()),
							0
						);
					}
					if ((expected.kind == Type::Kind::Vector && expected.element)
					    || expected.kind == Type::Kind::VectorMask)
					{
						const Type lane_type =
							expected.kind == Type::Kind::VectorMask ? Type::Bool() : *expected.element;
						std::vector<LLVMValueRef> lanes;
						lanes.reserve(expression.initializers.size());
						for (const Expr::InitializerItem& item: expression.initializers)
						{
							if (!item.value)
								return nullptr;
							LLVMValueRef lane = EmitConstant(*item.value, lane_type);
							if (!lane)
								return nullptr;
							lanes.push_back(lane);
						}
						if (lanes.size() != expected.array_length)
							return nullptr;
						return LLVM().LLVMConstVector(
							lanes.data(),
							static_cast<unsigned>(lanes.size())
						);
					}
					if (expected.kind == Type::Kind::Array && expected.element)
					{
						std::vector<LLVMValueRef> values;
						values.reserve(expression.initializers.size());
						LLVMTypeRef expected_elem = LowerType(*expected.element);
						bool        uniform       = true;
						for (const Expr::InitializerItem& item: expression.initializers)
						{
							if (!item.value)
								return nullptr;
							LLVMValueRef element = EmitConstant(*item.value, *expected.element);
							if (!element)
								return nullptr;
							if (LLVM().LLVMTypeOf(element) != expected_elem)
								uniform = false;
							values.push_back(element);
						}
						if (uniform)
							return LLVM().LLVMConstArray2(
								expected_elem,
								values.data(),
								values.size()
							);
						return LLVM().LLVMConstStructInContext(
							m_context.get(),
							values.data(),
							static_cast<unsigned>(values.size()),
							1
						);
					}
				}
				if (expression.kind == Expr::Kind::Lut && expected.kind == Type::Kind::Array
				    && expected.element && expression.first)
				{
					LLVMValueRef default_value = EmitConstant(*expression.first, *expected.element);
					if (!default_value)
						return nullptr;
					std::vector<LLVMValueRef> values(
						static_cast<std::size_t>(expected.array_length),
						default_value
					);
					for (std::size_t index = 0; index + 1 < expression.arguments.size(); index += 2)
					{
						const Expr& key          = *expression.arguments[index];
						const Expr& value        = *expression.arguments[index + 1];
						auto        key_bounds   = ConstantBounds(key);
						auto        value_bounds = ConstantBounds(value);
						if (!key_bounds || !value_bounds || key_bounds->second >= values.size())
							return nullptr;
						for (std::uint64_t destination = key_bounds->first;
						     destination <= key_bounds->second;
						     ++destination)
						{
							const std::uint64_t source =
								value.kind == Expr::Kind::Range
									? value_bounds->first + destination - key_bounds->first
									: value_bounds->first;
							values[static_cast<std::size_t>(destination)] =
								LLVM().LLVMConstInt(LowerType(*expected.element), source, false);
						}
					}
					return LLVM().LLVMConstArray2(
						LowerType(*expected.element),
						values.data(),
						values.size()
					);
				}
				return nullptr;
			}

			std::optional<std::pair<std::uint64_t, std::uint64_t>> ConstantBounds(
				const Expr& expression
			) const
			{
				auto exact = [&](const Expr& value) -> std::optional<std::uint64_t>
				{
					const ExpressionInfo* info = m_semantics.Get(&value);
					if (!info)
						return std::nullopt;
					if (info->signed_constant.known)
						return static_cast<std::uint64_t>(info->signed_constant.value);
					if (!info->interval.known || info->interval.lower != info->interval.upper)
						return std::nullopt;
					return info->interval.lower;
				};
				if (expression.kind != Expr::Kind::Range)
				{
					auto value = exact(expression);
					return value ? std::optional(std::pair{*value, *value}) : std::nullopt;
				}
				if (!expression.first || !expression.second)
					return std::nullopt;
				auto first = exact(*expression.first);
				auto last  = exact(*expression.second);
				if (!first || !last)
					return std::nullopt;
				return std::pair{*first, expression.text == ".." ? *last - 1 : *last};
			}

			bool TypeContainsVectorOrMask(const Type& type) const
			{
				std::unordered_set<std::string> visited;
				auto walk = [&](const auto& self, const Type& cur) -> bool
				{
					if (cur.IsVector() || cur.IsVectorMask())
						return true;
					if ((cur.kind == Type::Kind::Array || cur.kind == Type::Kind::DynamicArray)
					    && cur.element)
						return self(self, *cur.element);
					if (cur.kind == Type::Kind::Struct)
					{
						if (!visited.insert("S:" + cur.name).second)
							return false;
						const auto it = m_semantics.structs.find(cur.name);
						if (it != m_semantics.structs.end())
							for (const StructFieldSymbol& f: it->second.fields)
								if (self(self, f.type))
									return true;
					}
					if (cur.kind == Type::Kind::Union)
					{
						if (!visited.insert("U:" + cur.name).second)
							return false;
						const auto it = m_semantics.unions.find(cur.name);
						if (it != m_semantics.unions.end())
							for (const UnionVariantSymbol& v: it->second.variants)
								if (self(self, v.type))
									return true;
					}
					return false;
				};
				return walk(walk, type);
			}

			bool PassStructByConstPointer(
				const FunctionSymbol&  symbol,
				const ParameterSymbol& parameter
			) const
			{
				return !parameter.out && parameter.is_const
				    && parameter.type.kind == Type::Kind::Struct && !symbol.is_extern;
			}

			bool PassParamByPointer(
				const FunctionSymbol&  symbol,
				const ParameterSymbol& parameter
			) const
			{
				if (PassStructByConstPointer(symbol, parameter))
					return true;
				return !parameter.out && symbol.export_linkage == ExportLinkage::None
				    && !symbol.is_extern && TypeContainsVectorOrMask(parameter.type);
			}

			bool ReturnBySretPointer(const FunctionSymbol& symbol) const
			{
				return symbol.export_linkage == ExportLinkage::None && !symbol.is_extern
				    && symbol.return_type.kind != Type::Kind::Void
				    && TypeContainsVectorOrMask(symbol.return_type);
			}

			const void* CallArgRootSymbol(const Expr* expr) const
			{
				const Expr* cur = expr;
				while (cur)
				{
					if (cur->kind == Expr::Kind::Member && cur->first)
						cur = cur->first.get();
					else if (cur->kind == Expr::Kind::Index && cur->first)
						cur = cur->first.get();
					else if (cur->kind == Expr::Kind::Unary && cur->text == "&" && cur->first)
						cur = cur->first.get();
					else
						break;
				}
				if (!cur)
					return nullptr;
				const ExpressionInfo* info = m_semantics.Get(cur);
				return info ? info->symbol : nullptr;
			}

			void DeclareFunctions()
			{
				auto declare_one = [&](const std::string& key, const FunctionSymbol& symbol)
				{
					if (!symbol.declaration || symbol.is_spec || symbol.is_lemma)
						return;
					const FunctionDecl&      function = *symbol.declaration;
					const bool               use_sret = ReturnBySretPointer(symbol);
					std::vector<LLVMTypeRef> parameters;
					if (use_sret)
						parameters.push_back(LLVM().LLVMPointerTypeInContext(m_context.get(), 0));
					for (const ParameterSymbol& parameter: symbol.parameters)
					{
						if (parameter.out || PassParamByPointer(symbol, parameter))
						{
							parameters.push_back(
								LLVM().LLVMPointerTypeInContext(m_context.get(), 0)
							);
						}
						else if (parameter.type.kind == Type::Kind::Slice)
						{
							parameters.push_back(
								LLVM().LLVMPointerTypeInContext(m_context.get(), 0)
							);
							parameters.push_back(LLVM().LLVMInt64TypeInContext(m_context.get()));
						}
						else
						{
							parameters.push_back(LowerType(parameter.type));
						}
					}
					LLVMTypeRef function_type = LLVM().LLVMFunctionType(
						use_sret ? LLVM().LLVMVoidTypeInContext(m_context.get())
						         : LowerType(symbol.return_type),
						parameters.data(),
						parameters.size(),
						false
					);
					const std::string native_name = NativeFunctionSymbolName(symbol);
					LLVMValueRef       value       = nullptr;
					bool               reused      = false;
					if (LLVM().LLVMGetNamedGlobal(m_module.get(), native_name.c_str()) != nullptr)
					{
						AddError(
							function.span,
							"native symbol `" + native_name + "` collides with an existing global"
						);
						return;
					}
					if (LLVMValueRef existing =
					        LLVM().LLVMGetNamedFunction(m_module.get(), native_name.c_str()))
					{
						if (function.is_extern)
						{
							const auto prev_ty = m_declared_extern_types.find(native_name);
							if (prev_ty == m_declared_extern_types.end()
							    || prev_ty->second != function_type)
							{
								AddError(
									function.span,
									"conflicting extern declarations for native symbol `"
										+ native_name + "`"
								);
							}
							value  = existing;
							reused = true;
						}
						else if (symbol.is_imported)
						{
							// Same imported module referenced under multiple aliases shares one decl.
							value  = existing;
							reused = true;
						}
						else
						{
							AddError(
								function.span,
								"native symbol `" + native_name
									+ "` collides with an existing function"
							);
							return;
						}
					}
					if (!value)
					{
						value = LLVM().LLVMAddFunction(
							m_module.get(),
							native_name.c_str(),
							function_type
						);
						if (function.is_extern)
							m_declared_extern_types.emplace(native_name, function_type);
					}
					if (!reused && !symbol.is_imported && !symbol.is_pub
					    && function.export_linkage == ExportLinkage::None && !function.is_extern
					    && function.name != "main")
						LLVM().LLVMSetLinkage(value, LLVMInternalLinkage);
					if (!reused && !use_sret)
						if (const char* extension = ExtensionAttribute(symbol.return_type))
							AddAttribute(value, LLVMAttributeReturnIndex, extension);
					m_functions.emplace(key, value);
					m_function_types.emplace(key, function_type);
					if (reused)
						return;
					unsigned llvm_index = 0;
					if (use_sret)
					{
						LLVMValueRef sret_param = LLVM().LLVMGetParam(value, llvm_index);
						LLVM().LLVMSetValueName2(sret_param, "__sret", 6);
						AddAttribute(value, llvm_index + 1, "noalias");
						AddAttribute(value, llvm_index + 1, "nonnull");
						LLVMTypeRef         sret_ll_ty = LowerType(symbol.return_type);
						const std::uint64_t sret_sz =
							LLVM().LLVMABISizeOfType(m_target_data.get(), sret_ll_ty);
						const std::uint64_t sret_al =
							LLVM().LLVMABIAlignmentOfType(m_target_data.get(), sret_ll_ty);
						if (sret_sz > 0)
						{
							AddValueAttribute(value, llvm_index + 1, "dereferenceable", sret_sz);
							if (sret_al > 1)
								AddValueAttribute(value, llvm_index + 1, "align", sret_al);
							AddAttribute(value, llvm_index + 1, "writable");
						}
						++llvm_index;
					}
					for (std::size_t param_index = 0; param_index < symbol.parameters.size();
					     ++param_index)
					{
						const ParameterSymbol& parameter = symbol.parameters[param_index];
						LLVMValueRef           argument  = LLVM().LLVMGetParam(value, llvm_index);
						LLVM().LLVMSetValueName2(
							argument,
							parameter.name.c_str(),
							parameter.name.size()
						);
						if (parameter.noalias)
							AddAttribute(value, llvm_index + 1, "noalias");
						if (parameter.out && !function.is_extern)
						{
							LLVMTypeRef         out_ll_ty = LowerType(parameter.type);
							const std::uint64_t out_sz =
								LLVM().LLVMABISizeOfType(m_target_data.get(), out_ll_ty);
							const std::uint64_t out_al =
								LLVM().LLVMABIAlignmentOfType(m_target_data.get(), out_ll_ty);
							if (out_sz > 0)
							{
								AddAttribute(value, llvm_index + 1, "nonnull");
								if (!symbol.is_unsafe)
								{
									AddValueAttribute(
										value, llvm_index + 1, "dereferenceable", out_sz
									);
									if (out_al > 1)
										AddValueAttribute(value, llvm_index + 1, "align", out_al);
								}
							}
						}
						if (PassParamByPointer(symbol, parameter))
						{
							AddAttribute(value, llvm_index + 1, "readonly");
							AddAttribute(value, llvm_index + 1, "nonnull");
							LLVMTypeRef         p_ll_ty = LowerType(parameter.type);
							const std::uint64_t p_sz =
								LLVM().LLVMABISizeOfType(m_target_data.get(), p_ll_ty);
							const std::uint64_t p_al =
								LLVM().LLVMABIAlignmentOfType(m_target_data.get(), p_ll_ty);
							if (p_sz > 0 && !symbol.is_unsafe)
							{
								AddValueAttribute(value, llvm_index + 1, "dereferenceable", p_sz);
								if (p_al > 1)
									AddValueAttribute(value, llvm_index + 1, "align", p_al);
							}
						}
						else if (!parameter.out && parameter.type.kind != Type::Kind::Slice)
						{
							if (const char* extension = ExtensionAttribute(parameter.type))
								AddAttribute(value, llvm_index + 1, extension);
							// Safe non-extern Rhenium functions (including `export c` / `export c++`
							// entrypoints) follow the Clang-compatible by-value scalar argument ABI
							// contract: callers must pass defined scalar values (no `undef`/`poison`).
							if (!function.is_extern && !symbol.is_unsafe
							    && (parameter.type.IsInteger() || parameter.type.IsFloat()
							        || parameter.type.kind == Type::Kind::Bool
							        || parameter.type.kind == Type::Kind::Enum))
								AddAttribute(value, llvm_index + 1, "noundef");
						}
						if (!parameter.out && parameter.type.kind == Type::Kind::Slice
						    && parameter.type.is_const)
							AddAttribute(value, llvm_index + 1, "readonly");
						++llvm_index;
						if (parameter.type.kind == Type::Kind::Slice && !parameter.out)
						{
							LLVMValueRef      length      = LLVM().LLVMGetParam(value, llvm_index);
							const std::string length_name = parameter.name + ".len";
							LLVM()
								.LLVMSetValueName2(length, length_name.c_str(), length_name.size());
							++llvm_index;
						}
					}
					if (!symbol.is_imported && !function.is_extern)
					{
						const OptLevel fn_opt = m_options.EffectiveOptLevel();
						if (fn_opt == OptLevel::Os || fn_opt == OptLevel::Oz)
							AddAttribute(value, LLVMAttributeFunctionIndex, "optsize");
						if (fn_opt == OptLevel::Oz)
							AddAttribute(value, LLVMAttributeFunctionIndex, "minsize");
						if (IsX86Target() && IsBareMetalTarget())
							AddAttribute(value, LLVMAttributeFunctionIndex, "noredzone");
						// Prevent LLVM's LoopIdiomRecognize / MemCpyOpt from synthesizing
						// undeclared external libc `memcpy`/`memmove` PLT calls out of verified
						// copy loops (preserves freestanding / zero-dependency `check-symbols`
						// libraries like `libs/jpeg`, while LoopVectorize still emits inline
						// SIMD loops).
						LLVM().LLVMAddTargetDependentFunctionAttr(
							value,
							"no-builtin-memcpy",
							""
						);
						LLVM().LLVMAddTargetDependentFunctionAttr(
							value,
							"no-builtin-memmove",
							""
						);
					}
					if (!symbol.is_imported && !function.is_extern && !m_resolved_cpu.empty()
					    && m_resolved_cpu != "generic")
					{
						LLVM().LLVMAddTargetDependentFunctionAttr(
							value,
							"target-cpu",
							m_resolved_cpu.c_str()
						);
						// Abstract x86-64 psABI levels (`x86-64`, `x86-64-v2/3/4`) tune for
						// `"generic"` (matching Clang's `-march=x86-64 -mtune=generic`) rather
						// than legacy 2003 K8/P4 microarchitecture quirks like `SlowIncDec`.
						const bool is_abstract_x86_level =
							m_resolved_cpu == "x86-64" || m_resolved_cpu == "x86-64-v2"
							|| m_resolved_cpu == "x86-64-v3" || m_resolved_cpu == "x86-64-v4";
						LLVM().LLVMAddTargetDependentFunctionAttr(
							value,
							"tune-cpu",
							is_abstract_x86_level ? "generic" : m_resolved_cpu.c_str()
						);
					}
					if (!symbol.is_imported && !function.is_extern && IsX86Target())
					{
						// Match Clang's X86 legalization width policy (`min-legal-vector-width`),
						// raised to the widest explicit vector type present in signature or body.
						std::uint32_t max_vec_bits = 0;
						std::unordered_set<std::string> visited_vec_types;
						auto scan_type_vec = [&](const auto& self, const Type& t) -> void
						{
							if (t.IsVector() && t.element)
							{
								const std::uint64_t bits =
									t.array_length * static_cast<std::uint64_t>(t.element->bit_width);
								if (bits > max_vec_bits && bits <= 4096)
									max_vec_bits = static_cast<std::uint32_t>(bits);
								return;
							}
							if (t.IsVectorMask())
							{
								// On x86 AVX-512, <N x i1> masks legalize at N * 8 bits (e.g., mask64 -> 512 / zmm0).
								const std::uint64_t bits = t.array_length * 8;
								if (bits > max_vec_bits && bits <= 4096)
									max_vec_bits = static_cast<std::uint32_t>(bits);
								return;
							}
							if (t.element)
								self(self, *t.element);
							if (t.kind == Type::Kind::Struct && visited_vec_types.insert("S:" + t.name).second)
							{
								if (const auto sit = m_semantics.structs.find(t.name);
								    sit != m_semantics.structs.end())
									for (const StructFieldSymbol& f: sit->second.fields)
										self(self, f.type);
							}
							if (t.kind == Type::Kind::Union && visited_vec_types.insert("U:" + t.name).second)
							{
								if (const auto uit = m_semantics.unions.find(t.name);
								    uit != m_semantics.unions.end())
									for (const UnionVariantSymbol& v: uit->second.variants)
										self(self, v.type);
							}
						};
						scan_type_vec(scan_type_vec, symbol.return_type);
						for (const ParameterSymbol& p: symbol.parameters)
							scan_type_vec(scan_type_vec, p.type);
						auto scan_expr_vec = [&](const auto& self, const Expr* e) -> void
						{
							if (!e)
								return;
							if (const ExpressionInfo* ei = m_semantics.Get(e))
								scan_type_vec(scan_type_vec, ei->type);
							if (IsUnshadowedBuiltinCall(m_semantics, e, "simd_mismatch_u8x32")
							    && 256u > max_vec_bits)
								max_vec_bits = 256u;
							else if (IsUnshadowedBuiltinCall(m_semantics, e, "simd_mismatch_u8x16")
							         && 128u > max_vec_bits)
								max_vec_bits = 128u;
							self(self, e->first.get());
							self(self, e->second.get());
							self(self, e->third.get());
							for (const auto& a: e->arguments)
								self(self, a.get());
							for (const auto& item: e->initializers)
								self(self, item.value.get());
						};
						auto scan_stmt_vec = [&](const auto& self, const Stmt* s) -> void
						{
							if (!s)
								return;
							if (const auto sit = m_semantics.statement_types.find(s);
							    sit != m_semantics.statement_types.end())
								scan_type_vec(scan_type_vec, sit->second);
							scan_expr_vec(scan_expr_vec, s->condition.get());
							scan_expr_vec(scan_expr_vec, s->expression.get());
							scan_expr_vec(scan_expr_vec, s->array_extent.get());
							self(self, s->initializer.get());
							self(self, s->iteration.get());
							self(self, s->then_branch.get());
							self(self, s->else_branch.get());
							for (const auto& sub: s->statements)
								self(self, sub.get());
							for (const auto& arm: s->arms)
								self(self, arm.get());
						};
						scan_stmt_vec(scan_stmt_vec, function.body.get());
						const std::string min_width_str = std::to_string(max_vec_bits);
						LLVM().LLVMAddTargetDependentFunctionAttr(
							value,
							"min-legal-vector-width",
							min_width_str.c_str()
						);
					}
					if (!symbol.target_features.empty())
					{
						std::vector<std::string> closed = symbol.target_features;
						ExpandFeatureClosure(closed);
						std::string attr_feats              = m_resolved_features;
						bool        requires_extra_features = false;
						for (const std::string& f: closed)
						{
							if (!FeatureBelongsToTarget(f))
								continue;
							if (!BaselineTargetHasFeature(f))
								requires_extra_features = true;
							if (!attr_feats.empty())
								attr_feats += ',';
							attr_feats += '+';
							attr_feats += FeatureToLLVMName(f);
						}
						// Guard against a per-function `target_feature(...)` silently flipping
						// the floating-point/vector calling convention relative to a soft-float
						// or no-FP baseline (e.g. `target_feature("avx2")` on `-sse,-x87`, or
						// `target_feature("neon")` on `-fp-armv8`), in BOTH directions: either
						// the function's own signature touches float/vector types, OR its body
						// performs calls or float/vector operations under a changed ABI.
						if (requires_extra_features)
						{
							const TargetProbeResult base_probe =
								ProbeTargetConfig(m_triple, m_options.cpu, m_resolved_features);
							const TargetProbeResult fn_probe =
								ProbeTargetConfig(m_triple, m_options.cpu, attr_feats);
							const bool abi_flipped =
								!base_probe.target_abi.empty() && !fn_probe.target_abi.empty()
								&& base_probe.target_abi != fn_probe.target_abi;
							if (!fn_probe.error.empty() || abi_flipped)
							{
								std::unordered_set<std::string> visited_types;
								auto type_touches_fp_or_vec =
									[&](auto&& self, const Type& ty) -> bool
								{
									if (ty.kind == Type::Kind::Float
									    || ty.kind == Type::Kind::UntypedFloat
									    || ty.kind == Type::Kind::Vector
									    || ty.kind == Type::Kind::VectorMask)
										return true;
									if (ty.kind == Type::Kind::Array && ty.element)
										return self(self, *ty.element);
									if (ty.kind == Type::Kind::Struct)
									{
										if (!visited_types.insert("S:" + ty.name).second)
											return false;
										const auto it = m_semantics.structs.find(ty.name);
										if (it != m_semantics.structs.end())
											for (const StructFieldSymbol& f: it->second.fields)
												if (self(self, f.type))
													return true;
									}
									if (ty.kind == Type::Kind::Union)
									{
										if (!visited_types.insert("U:" + ty.name).second)
											return false;
										const auto it = m_semantics.unions.find(ty.name);
										if (it != m_semantics.unions.end())
											for (const UnionVariantSymbol& v: it->second.variants)
												if (self(self, v.type))
													return true;
									}
									return false;
								};
								bool touches_abi_sensitive = type_touches_fp_or_vec(
									type_touches_fp_or_vec, symbol.return_type
								);
								for (const ParameterSymbol& ps: symbol.parameters)
									if (!touches_abi_sensitive
									    && type_touches_fp_or_vec(
											type_touches_fp_or_vec, ps.type
										))
										touches_abi_sensitive = true;
								if (!touches_abi_sensitive && !symbol.is_imported && function.body)
								{
									auto scan_expr_abi = [&](const auto& self,
									                         const Expr* e) -> bool
									{
										if (!e)
											return false;
										if (e->kind == Expr::Kind::Call)
											return true;
										if (const ExpressionInfo* ei = m_semantics.Get(e))
											if (type_touches_fp_or_vec(
													type_touches_fp_or_vec, ei->type
												))
												return true;
										if (self(self, e->first.get())
										    || self(self, e->second.get())
										    || self(self, e->third.get()))
											return true;
										for (const auto& a: e->arguments)
											if (self(self, a.get()))
												return true;
										for (const auto& item: e->initializers)
											if (self(self, item.value.get()))
												return true;
										return false;
									};
									auto scan_stmt_abi = [&](const auto& self,
									                         const Stmt* s) -> bool
									{
										if (!s)
											return false;
										if (const auto sit = m_semantics.statement_types.find(s);
										    sit != m_semantics.statement_types.end())
											if (type_touches_fp_or_vec(
													type_touches_fp_or_vec, sit->second
												))
												return true;
										if (scan_expr_abi(scan_expr_abi, s->condition.get())
										    || scan_expr_abi(scan_expr_abi, s->expression.get())
										    || scan_expr_abi(scan_expr_abi, s->array_extent.get()))
											return true;
										if (self(self, s->initializer.get())
										    || self(self, s->iteration.get())
										    || self(self, s->then_branch.get())
										    || self(self, s->else_branch.get()))
											return true;
										for (const auto& sub: s->statements)
											if (self(self, sub.get()))
												return true;
										for (const auto& arm: s->arms)
											if (self(self, arm.get()))
												return true;
										return false;
									};
									touches_abi_sensitive =
										scan_stmt_abi(scan_stmt_abi, function.body.get());
								}
								if (!fn_probe.error.empty())
								{
									AddError(
										function.span,
										"target_feature function `" + symbol.name
											+ "` selects an invalid subtarget configuration",
										fn_probe.error
									);
								}
								else if (touches_abi_sensitive)
								{
									AddError(
										function.span,
										"target_feature function `" + symbol.name
											+ "` alters the calling convention from baseline ABI `"
											+ base_probe.target_abi + "` to `"
											+ fn_probe.target_abi + "`",
										"functions whose `target_feature` overrides change the "
										"baseline FP calling convention cannot use float/vector "
										"types or call other functions"
									);
								}
							}
						}
						if (!attr_feats.empty())
							LLVM().LLVMAddTargetDependentFunctionAttr(
								value,
								"target-features",
								attr_feats.c_str()
							);
						if (!symbol.is_imported)
						{
							if (function.is_cold || function.is_noinline)
							{
								AddAttribute(value, LLVMAttributeFunctionIndex, "noinline");
							}
							else if (requires_extra_features)
							{
								// Preserve `noinline` whenever the function requires ISA
								// features not enabled in the baseline target so LLVM never
								// hoists unsupported instructions across a `cpu_has(...)` guard.
								if (function.is_inline)
									AddAttribute(value, LLVMAttributeFunctionIndex, "inlinehint");
								else
									AddAttribute(value, LLVMAttributeFunctionIndex, "noinline");
							}
							else if (function.is_inline)
							{
								AddAttribute(value, LLVMAttributeFunctionIndex, "alwaysinline");
							}
						}
					}
					else if (!symbol.is_imported)
					{
						if (function.is_cold || function.is_noinline)
							AddAttribute(value, LLVMAttributeFunctionIndex, "noinline");
						else if (function.is_inline)
							AddAttribute(value, LLVMAttributeFunctionIndex, "alwaysinline");
					}
					if (function.is_cold)
						AddAttribute(value, LLVMAttributeFunctionIndex, "cold");
				};
				for (const auto& iface: m_semantics.imported_modules)
					if (iface && iface->module)
						for (const auto& declaration: iface->module->declarations)
							if (declaration->kind == Decl::Kind::Function && declaration->function)
							{
								const std::string key =
									iface->alias + "." + declaration->function->name;
								const auto symbol_it = m_semantics.functions.find(key);
								if (symbol_it != m_semantics.functions.end())
									declare_one(key, symbol_it->second);
							}
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function)
						continue;
					const auto symbol_it = m_semantics.functions.find(declaration->function->name);
					if (symbol_it != m_semantics.functions.end())
						declare_one(declaration->function->name, symbol_it->second);
				}
				ApplyVerifiedFunctionAttributes();
			}

			static bool IsLiteralUnitInt(const Expr* expr)
			{
				return expr && expr->kind == Expr::Kind::Integer && expr->integer_literal_valid
				    && expr->integer_value == 1;
			}

			bool InvolvesRawPointerDereference(const Expr* expr) const
			{
				while (expr)
				{
					if (expr->kind == Expr::Kind::Unary && expr->text == "*")
						return true;
					if (expr->kind == Expr::Kind::Index)
					{
						const ExpressionInfo* bi = m_semantics.Get(expr->first.get());
						if (bi && bi->type.kind == Type::Kind::Pointer)
							return true;
						expr = expr->first.get();
						continue;
					}
					if (expr->kind == Expr::Kind::Member)
					{
						expr = expr->first.get();
						continue;
					}
					if (expr->kind == Expr::Kind::Conditional)
						return InvolvesRawPointerDereference(expr->second.get())
						    || InvolvesRawPointerDereference(expr->third.get());
					break;
				}
				return false;
			}

			void CollectEscapedSymbolsInBody(
				const Stmt*                      body,
				std::unordered_set<const void*>& local_vars,
				std::unordered_set<const void*>& escaped
			) const
			{
				if (!body)
					return;
				auto mark_escaped_expr = [&](const Expr* e)
				{
					if (const void* root = CallArgRootSymbol(e))
						escaped.insert(root);
				};
				auto scan_expr = [&](auto&& self, const Expr* e) -> void
				{
					if (!e)
						return;
					if (e->kind == Expr::Kind::Unary && e->text == "&" && e->first)
						mark_escaped_expr(e->first.get());
					else if (e->kind == Expr::Kind::Index && e->second
					         && e->second->kind == Expr::Kind::Range && e->first)
						mark_escaped_expr(e->first.get());
					else if (e->kind == Expr::Kind::Call)
					{
						for (const auto& arg: e->arguments)
						{
							const ExpressionInfo* ai = m_semantics.Get(arg.get());
							if (ai && (ai->type.kind == Type::Kind::Array
							           || ai->type.kind == Type::Kind::DynamicArray))
								mark_escaped_expr(arg.get());
						}
					}
					self(self, e->first.get());
					self(self, e->second.get());
					self(self, e->third.get());
					for (const auto& a: e->arguments)
						self(self, a.get());
					for (const auto& it: e->initializers)
						self(self, it.value.get());
				};
				auto scan_stmt = [&](auto&& self, const Stmt* s) -> void
				{
					if (!s)
						return;
					if (s->kind == Stmt::Kind::Variable)
					{
						local_vars.insert(static_cast<const void*>(s));
						if (s->expression)
						{
							const ExpressionInfo* ii = m_semantics.Get(s->expression.get());
							if (ii && (ii->type.kind == Type::Kind::Array
							           || ii->type.kind == Type::Kind::DynamicArray))
								mark_escaped_expr(s->expression.get());
						}
					}
					scan_expr(scan_expr, s->array_extent.get());
					scan_expr(scan_expr, s->expression.get());
					scan_expr(scan_expr, s->condition.get());
					scan_expr(scan_expr, s->decreases.get());
					for (const auto& inv: s->invariants)
						scan_expr(scan_expr, inv.get());
					for (const auto& pat: s->patterns)
						scan_expr(scan_expr, pat.get());
					self(self, s->initializer.get());
					self(self, s->iteration.get());
					self(self, s->then_branch.get());
					self(self, s->else_branch.get());
					for (const auto& c: s->statements)
						self(self, c.get());
					for (const auto& a: s->arms)
						self(self, a.get());
				};
				scan_stmt(scan_stmt, body);
			}

			static bool StatementContainsLabel(const Stmt* stmt)
			{
				if (!stmt)
					return false;
				if (stmt->kind == Stmt::Kind::Label)
					return true;
				if (StatementContainsLabel(stmt->initializer.get())
				    || StatementContainsLabel(stmt->iteration.get())
				    || StatementContainsLabel(stmt->then_branch.get())
				    || StatementContainsLabel(stmt->else_branch.get()))
					return true;
				for (const auto& child: stmt->statements)
					if (StatementContainsLabel(child.get()))
						return true;
				for (const auto& arm: stmt->arms)
					if (StatementContainsLabel(arm.get()))
						return true;
				return false;
			}

			bool IsTailSliceSelfAssign(const Stmt& stmt, const void* sym) const
			{
				if (stmt.kind != Stmt::Kind::Assignment || stmt.operation != "="
				    || !stmt.condition || !stmt.expression)
					return false;
				if (stmt.condition->kind != Expr::Kind::Name)
					return false;
				const ExpressionInfo* lhs_info = m_semantics.Get(stmt.condition.get());
				if (!lhs_info || lhs_info->symbol != sym)
					return false;
				const Expr& rhs = *stmt.expression;
				if (rhs.kind != Expr::Kind::Index || !rhs.first
				    || rhs.first->kind != Expr::Kind::Name || !rhs.second
				    || rhs.second->kind != Expr::Kind::Range || rhs.second->text != ".."
				    || !rhs.second->first || !rhs.second->second)
					return false;
				const ExpressionInfo* base_info = m_semantics.Get(rhs.first.get());
				if (!base_info || base_info->symbol != sym)
					return false;
				const Expr& hi = *rhs.second->second;
				if (hi.kind != Expr::Kind::Member || hi.text != "len" || !hi.first
				    || hi.first->kind != Expr::Kind::Name)
					return false;
				const ExpressionInfo* hi_base_info = m_semantics.Get(hi.first.get());
				return hi_base_info && hi_base_info->symbol == sym;
			}

			void AnalyzeTailSliceCursors(
				const Stmt*                      body,
				std::unordered_set<const void*>& out_tail_vars
			) const
			{
				out_tail_vars.clear();
				if (!body || m_di_builder || m_current_function_has_unsafe)
					return;
				LLVMTypeRef ptr_ty = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
				if (LLVM().LLVMABISizeOfType(m_target_data.get(), ptr_ty) != 8)
					return;

				bool                                          has_goto_or_label = false;
				std::unordered_set<const void*>               candidates;
				std::unordered_set<const void*>               disqualified;
				std::unordered_map<const void*, std::size_t>  tail_updates;

				auto scan_expr = [&](auto&& self, const Expr* e) -> void
				{
					if (!e)
						return;
					if (e->kind == Expr::Kind::Unary && e->text == "&" && e->first)
					{
						if (const void* root = CallArgRootSymbol(e->first.get()))
							disqualified.insert(root);
					}
					else if (e->kind == Expr::Kind::Call)
					{
						const auto rc = m_semantics.resolved_calls.find(e);
						if (rc != m_semantics.resolved_calls.end())
						{
							const auto fit = m_semantics.functions.find(rc->second);
							if (fit != m_semantics.functions.end())
							{
								const std::size_t n = std::min(
									e->arguments.size(),
									fit->second.parameters.size()
								);
								for (std::size_t i = 0; i < n; ++i)
								{
									if (fit->second.parameters[i].out)
									{
										if (const void* root =
										        CallArgRootSymbol(e->arguments[i].get()))
											disqualified.insert(root);
									}
								}
							}
							else
							{
								for (const auto& arg: e->arguments)
									if (const void* root = CallArgRootSymbol(arg.get()))
										disqualified.insert(root);
							}
						}
						else
						{
							const ExpressionInfo* ci = m_semantics.Get(e);
							if (!ci || (!ci->is_builtin_call && !ci->is_type_conversion))
							{
								// Conservatively allow known read-only builtins (vload/vstore/
								// load_le*/store_le*/prefetch_*/raw_ptr/declassify/ct_select/
								// simd_mismatch_*); disqualify any other unresolved call.
								const bool known_non_out_builtin =
									e->first && e->first->kind == Expr::Kind::Name
									&& (IsHostedIOFunction(e->first->text)
									    || e->first->text == "vload"
									    || e->first->text == "vload_bytes"
									    || e->first->text == "vload_partial"
									    || e->first->text == "vstore"
									    || e->first->text == "vstore_bytes"
									    || e->first->text == "vstore_partial"
									    || e->first->text == "load_le16"
									    || e->first->text == "load_le32"
									    || e->first->text == "load_le64"
									    || e->first->text == "load_be16"
									    || e->first->text == "load_be32"
									    || e->first->text == "load_be64"
									    || e->first->text == "store_le16"
									    || e->first->text == "store_le32"
									    || e->first->text == "store_le64"
									    || e->first->text == "store_be16"
									    || e->first->text == "store_be32"
									    || e->first->text == "store_be64"
									    || e->first->text == "prefetch_read"
									    || e->first->text == "prefetch_write"
									    || e->first->text == "raw_ptr"
									    || e->first->text == "declassify"
									    || e->first->text == "ct_select");
								if (!known_non_out_builtin)
									for (const auto& arg: e->arguments)
										if (const void* root = CallArgRootSymbol(arg.get()))
											disqualified.insert(root);
							}
						}
					}
					self(self, e->first.get());
					self(self, e->second.get());
					self(self, e->third.get());
					for (const auto& a: e->arguments)
						self(self, a.get());
					for (const auto& it: e->initializers)
						self(self, it.value.get());
				};

				auto scan_stmt = [&](auto&& self, const Stmt* s) -> void
				{
					if (!s)
						return;
					if (s->kind == Stmt::Kind::Goto || s->kind == Stmt::Kind::Label
					    || s->kind == Stmt::Kind::Defer)
					{
						has_goto_or_label = true;
						return;
					}
					if (s->kind == Stmt::Kind::Assert)
						return;  // Proof-only statement; erased at codegen.
					if (s->kind == Stmt::Kind::Variable && !s->is_const && s->expression
					    && !s->array_extent)
					{
						const Type ty = ResolveStatementType(*s);
						if (ty.kind == Type::Kind::Slice && ty.element
						    && ty.element->kind == Type::Kind::Integer
						    && ty.element->bit_width == 8 && !ty.is_secret
						    && !ty.element->is_secret)
							candidates.insert(static_cast<const void*>(s));
					}
					if (s->kind == Stmt::Kind::Assignment && s->condition)
					{
						if (s->condition->kind != Expr::Kind::Index)
						{
							if (const void* root = CallArgRootSymbol(s->condition.get()))
							{
								if (IsTailSliceSelfAssign(*s, root))
									++tail_updates[root];
								else
									disqualified.insert(root);
							}
						}
					}
					scan_expr(scan_expr, s->array_extent.get());
					scan_expr(scan_expr, s->expression.get());
					scan_expr(scan_expr, s->condition.get());
					scan_expr(scan_expr, s->decreases.get());
					for (const auto& inv: s->invariants)
						scan_expr(scan_expr, inv.get());
					for (const auto& pat: s->patterns)
						scan_expr(scan_expr, pat.get());
					self(self, s->initializer.get());
					self(self, s->iteration.get());
					self(self, s->then_branch.get());
					self(self, s->else_branch.get());
					for (const auto& c: s->statements)
						self(self, c.get());
					for (const auto& a: s->arms)
						self(self, a.get());
				};

				scan_stmt(scan_stmt, body);
				if (has_goto_or_label)
					return;
				for (const void* sym: candidates)
				{
					if (disqualified.count(sym) == 0 && tail_updates[sym] >= 1)
						out_tail_vars.insert(sym);
				}
			}

			// Proof-backed slice-index pointer-cursor lowering.
			// Promotes a non-escaped `usize` cursor `cur` (and immutable `const usize`
			// derived locals `op = cur + d`, `out0 = op + k`, etc.) that exclusively
			// indexes a single mutable `u8[]` slice parameter `S` into a direct `ptr`
			// cursor `%dp = gep i8, %S.ptr, cur`, eliminating `%S.ptr` and `%S.len`
			// register pressure inside hot loops.
			//
			// Soundness invariants:
			//   - All cursor initialization and updates use plain `gep i8` (no `inbounds`,
			//     no `nuw`), giving exact 64-bit modular arithmetic for all 2^64 bit patterns.
			//   - Fallback integer reads emit `sub i64 (ptrtoint %dp), (ptrtoint %S.ptr)`
			//     (no `nuw`/`nsw`), recovering the exact original `u64` unconditionally.
			//   - Element addressing `S[cur + k]` uses `inbounds nuw` only outside `wrapping`
			//     blocks (where verifier proved `cur + k` non-overflowing & in-bounds, so
			//     `0 <= cur <= cur + k <= S.len`); `S[cur - d]` always uses plain `gep i8`
			//     (no `inbounds`) so out-of-range intermediate `cur` can never produce poison.
			//   - Pointer comparison `cur <= lim` / `cur < lim` (`icmp ule/ult ptr`) is
			//     emitted only inside `while` loop conditions whose kernel-verified
			//     `invariant` explicitly proves `cur <= S.len` and whose `lim` is syntactically
			//     proved `0 <= lim <= S.len` and invariant across the loop.
			//   - C-style `for` loop initializer variables are excluded so counted-loop
			//     integer induction lowering never reads a pointer cursor slot as `i64`.
			void AnalyzeSliceIndexCursors(const FunctionDecl& function)
			{
				m_index_cursor_vars.clear();
				m_index_cursor_ptr_cmps.clear();
				const Stmt* body = function.body.get();
				if (!body || !m_current_symbol || m_di_builder || m_current_function_has_unsafe
				    || !m_semantics.proof_complete)
					return;
				LLVMTypeRef ptr_ty = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
				if (LLVM().LLVMABISizeOfType(m_target_data.get(), ptr_ty) != 8)
					return;

				// Restrict pointer-cursor promotion to mutable `u8[]` output slice
				// parameters (`!p.type.is_const`): read-only `const u8[]` streaming
				// readers already have `AnalyzeTailSliceCursors` (`sp = sp[step..sp.len]`),
				// while short `const u8[]` byte-scanning loops (`while (p < win.len)`)
				// rely on integer SCEV trip counts for LLVM loop unrolling. Mutable
				// `u8[]` output buffers (e.g. LZ77/DEFLATE decoders needing backward
				// lookback `dst[out0 - dist]`) cannot use tail-slices and benefit directly
				// from eliminating `dst.ptr` + `dst.len` register pressure.
				std::unordered_set<const void*> mutable_u8_slice_params;
				std::unordered_set<const void*> immutable_usize_params;
				std::unordered_set<const void*> out_param_syms;
				for (const ParameterSymbol& p: m_current_symbol->parameters)
				{
					if (p.out && p.symbol)
						out_param_syms.insert(p.symbol);
					if (!p.out && !p.type.is_const && p.symbol
					    && p.type.kind == Type::Kind::Slice && p.type.element
					    && p.type.element->kind == Type::Kind::Integer
					    && p.type.element->bit_width == 8 && !p.type.is_secret
					    && !p.type.element->is_secret)
						mutable_u8_slice_params.insert(p.symbol);
					else if (!p.out && p.symbol && p.type.kind == Type::Kind::Integer
					         && !p.type.is_signed && p.type.bit_width == 64 && !p.type.is_secret)
						immutable_usize_params.insert(p.symbol);
				}
				if (mutable_u8_slice_params.empty())
					return;

				bool                            has_goto_or_label = false;
				std::unordered_set<const void*> disqualified;
				std::unordered_set<const void*> disqualified_slices;
				std::unordered_set<const void*> mutable_usize_vars;
				std::unordered_map<const void*, const Stmt*> var_decls;
				std::unordered_map<const void*, std::vector<const Stmt*>> var_assigns;
				std::unordered_set<const void*> updated_in_loop;
				std::unordered_set<const void*> has_non_cursor_assign;
				std::unordered_set<const void*> cast_to_narrow_int;
				std::unordered_set<const Expr*> allowed_cursor_sub_exprs;
				std::unordered_set<const void*> used_in_loop_int_arith;

				// Track which `const usize d = base (+|-) delta` locals derive from which base.
				struct DerivedCandidate
				{
					const void* sym      = nullptr;
					const void* base_sym = nullptr;
				};
				std::vector<DerivedCandidate> derived_candidates;

				// Track `S[idx]` / `load_le*(S, idx)` / `vload*(..., S, idx)` accesses:
				// maps index root symbol -> set of slice/array symbols indexed by it.
				struct SliceAccessSite
				{
					const void* slice_sym = nullptr;
					const Expr* idx_expr  = nullptr;
					bool        in_loop   = false;
				};
				std::vector<SliceAccessSite> slice_accesses;
				std::vector<const Stmt*>     while_stmts;

				auto is_usize_type = [](const Type& t) -> bool
				{
					return t.kind == Type::Kind::Integer && !t.is_signed && t.bit_width == 64
					    && !t.is_secret;
				};

				auto is_builtin_hint = [&](const Expr* e) -> bool
				{
					return e && e->kind == Expr::Kind::Call && e->first
					    && e->first->kind == Expr::Kind::Name
					    && m_semantics.resolved_calls.count(e) == 0
					    && m_semantics.Get(e->first.get()) == nullptr
					    && (e->first->text == "likely" || e->first->text == "unlikely")
					    && e->arguments.size() == 1;
				};

				auto unwrap_likely = [&](const Expr* e) -> const Expr*
				{
					while (is_builtin_hint(e))
						e = e->arguments[0].get();
					return e;
				};

				auto expr_symbol = [&](const Expr* e) -> const void*
				{
					if (!e || e->kind != Expr::Kind::Name)
						return nullptr;
					const ExpressionInfo* ei = m_semantics.Get(e);
					return ei ? ei->symbol : nullptr;
				};

				// Extracts root cursor symbol from `cur`, `cur + k`, `k + cur`, or `cur - d`.
				auto extract_cursor_base = [&](const Expr* e,
				                               const std::unordered_set<const void*>& pool)
					-> const void*
				{
					if (!e)
						return nullptr;
					if (const void* s = expr_symbol(e); s && pool.count(s) != 0)
						return s;
					if (e->kind == Expr::Kind::Binary
					    && (e->text == "+" || e->text == "-") && e->first && e->second)
					{
						if (const void* ls = expr_symbol(e->first.get());
						    ls && pool.count(ls) != 0)
							return ls;
						if (e->text == "+")
							if (const void* rs = expr_symbol(e->second.get());
							    rs && pool.count(rs) != 0)
								return rs;
					}
					return nullptr;
				};

				auto record_slice_access = [&](const Expr* seq_e,
				                               const Expr* idx_e,
				                               bool        in_loop)
				{
					if (!seq_e || !idx_e)
						return;
					if (idx_e->kind == Expr::Kind::Binary && idx_e->text == "-")
						allowed_cursor_sub_exprs.insert(idx_e);
					const void* ssym = nullptr;
					if (seq_e->kind == Expr::Kind::Name)
						ssym = expr_symbol(seq_e);
					slice_accesses.push_back(SliceAccessSite{ssym, idx_e, in_loop});
				};

				auto scan_expr = [&](auto&& self, const Expr* e, bool in_loop) -> void
				{
					if (!e)
						return;
					if (e->kind == Expr::Kind::Unary && e->text == "&" && e->first)
					{
						if (const void* root = CallArgRootSymbol(e->first.get()))
						{
							disqualified.insert(root);
							disqualified_slices.insert(root);
						}
					}
					else if (e->kind == Expr::Kind::Index && e->first && e->second
					         && e->second->kind != Expr::Kind::Range)
					{
						record_slice_access(e->first.get(), e->second.get(), in_loop);
					}
					else if (e->kind == Expr::Kind::Binary && in_loop)
					{
						if (e->text == "*" || e->text == "/" || e->text == "%" || e->text == "&"
						    || e->text == "|" || e->text == "^" || e->text == "<<"
						    || e->text == ">>")
						{
							if (const void* ls = expr_symbol(e->first.get()))
								used_in_loop_int_arith.insert(ls);
							if (const void* rs = expr_symbol(e->second.get()))
								used_in_loop_int_arith.insert(rs);
						}
						else if (e->text == "-" && allowed_cursor_sub_exprs.count(e) == 0)
						{
							if (const void* ls = expr_symbol(e->first.get()))
								used_in_loop_int_arith.insert(ls);
							if (const void* rs = expr_symbol(e->second.get()))
								used_in_loop_int_arith.insert(rs);
						}
					}
					else if (e->kind == Expr::Kind::Call)
					{
						const ExpressionInfo* ci = m_semantics.Get(e);
						if (ci && ci->is_type_conversion && ci->type.IsConcreteInteger()
						    && ci->type.bit_width < 64 && e->arguments.size() == 1)
						{
							if (const void* rs = CallArgRootSymbol(e->arguments[0].get()))
								cast_to_narrow_int.insert(rs);
						}
						const auto rc = m_semantics.resolved_calls.find(e);
						if (rc != m_semantics.resolved_calls.end())
						{
							const auto fit = m_semantics.functions.find(rc->second);
							if (fit != m_semantics.functions.end())
							{
								const bool callee_is_inline =
									fit->second.declaration
									&& fit->second.declaration->is_inline;
								const std::size_t n = std::min(
									e->arguments.size(),
									fit->second.parameters.size()
								);
								for (std::size_t i = 0; i < n; ++i)
								{
									if (fit->second.parameters[i].out)
									{
										if (const void* root =
										        CallArgRootSymbol(e->arguments[i].get()))
										{
											disqualified.insert(root);
											disqualified_slices.insert(root);
										}
									}
									else if (in_loop && !callee_is_inline)
									{
										if (const void* root =
										        CallArgRootSymbol(e->arguments[i].get()))
											disqualified.insert(root);
									}
								}
							}
							else
							{
								for (const auto& arg: e->arguments)
									if (const void* root = CallArgRootSymbol(arg.get()))
									{
										disqualified.insert(root);
										disqualified_slices.insert(root);
									}
							}
						}
						else if (e->first && e->first->kind == Expr::Kind::Name)
						{
							const std::string& nm = e->first->text;
							const bool is_direct_builtin =
								(m_semantics.Get(e->first.get()) == nullptr);
							if (is_direct_builtin
							    && (nm == "load_le16" || nm == "load_le32" || nm == "load_le64"
							        || nm == "load_be16" || nm == "load_be32" || nm == "load_be64"
							        || nm == "store_le16" || nm == "store_le32"
							        || nm == "store_le64" || nm == "store_be16"
							        || nm == "store_be32" || nm == "store_be64"
							        || nm == "prefetch_read" || nm == "prefetch_write"
							        || nm == "vstore" || nm == "vstore_bytes"
							        || nm == "vstore_stream" || nm == "vstore_partial")
							    && e->arguments.size() >= 2)
								record_slice_access(
									e->arguments[0].get(), e->arguments[1].get(), in_loop
								);
							else if (is_direct_builtin
							         && (nm == "vload" || nm == "vload_bytes"
							             || nm == "vload_partial")
							         && e->arguments.size() >= 3)
								record_slice_access(
									e->arguments[1].get(), e->arguments[2].get(), in_loop
								);
							else if (is_direct_builtin
							         && (nm == "simd_mismatch_u8x16"
							             || nm == "simd_mismatch_u8x32")
							         && e->arguments.size() == 4)
							{
								record_slice_access(
									e->arguments[0].get(), e->arguments[1].get(), in_loop
								);
								record_slice_access(
									e->arguments[2].get(), e->arguments[3].get(), in_loop
								);
							}
							else if (!ci || !ci->is_type_conversion)
							{
								const bool known_non_out =
									is_direct_builtin && IsKnownNonMutatingBuiltin(nm);
								if (!known_non_out)
									for (const auto& arg: e->arguments)
										if (const void* root = CallArgRootSymbol(arg.get()))
										{
											disqualified.insert(root);
											disqualified_slices.insert(root);
										}
							}
						}
						else if (!ci || !ci->is_type_conversion)
						{
							for (const auto& arg: e->arguments)
								if (const void* root = CallArgRootSymbol(arg.get()))
								{
									disqualified.insert(root);
									disqualified_slices.insert(root);
								}
						}
					}
					self(self, e->first.get(), in_loop);
					self(self, e->second.get(), in_loop);
					self(self, e->third.get(), in_loop);
					for (const auto& a: e->arguments)
						self(self, a.get(), in_loop);
					for (const auto& it: e->initializers)
						self(self, it.value.get(), in_loop);
				};

				auto scan_stmt = [&](auto&& self, const Stmt* s, bool in_loop) -> void
				{
					if (!s)
						return;
					if (s->kind == Stmt::Kind::Goto || s->kind == Stmt::Kind::Label
					    || s->kind == Stmt::Kind::Defer)
					{
						has_goto_or_label = true;
						return;
					}
					if (s->kind == Stmt::Kind::Assert)
						return;  // Proof-only statement; erased at codegen.
					if (s->kind == Stmt::Kind::While)
						while_stmts.push_back(s);
					if (s->kind == Stmt::Kind::CFor && s->initializer
					    && s->initializer->kind == Stmt::Kind::Variable)
					{
						// Never promote a `for` loop initializer variable into a pointer cursor
						// because counted-loop integer induction lowering reads its slot as `i64`.
						disqualified.insert(static_cast<const void*>(s->initializer.get()));
					}
					if (s->kind == Stmt::Kind::Variable && !s->array_extent && s->expression)
					{
						const void* sym = static_cast<const void*>(s);
						var_decls[sym]  = s;
						const Type ty   = ResolveStatementType(*s);
						if (is_usize_type(ty))
						{
							if (!s->is_const)
								mutable_usize_vars.insert(sym);
							else
							{
								// Record potential derived const cursor (`const usize op = base + d`).
								const Expr* init = s->expression.get();
								const void* bsym = expr_symbol(init);
								if (!bsym && init->kind == Expr::Kind::Binary
								    && (init->text == "+" || init->text == "-") && init->first
								    && init->second)
								{
									bsym = expr_symbol(init->first.get());
									if (!bsym && init->text == "+")
										bsym = expr_symbol(init->second.get());
									if (bsym && init->text == "-")
										allowed_cursor_sub_exprs.insert(init);
								}
								if (bsym)
									derived_candidates.push_back(DerivedCandidate{sym, bsym});
							}
						}
					}
					if (s->kind == Stmt::Kind::Return && s->expression
					    && (in_loop || function.is_inline))
					{
						if (const void* root = CallArgRootSymbol(s->expression.get()))
							disqualified.insert(root);
					}
					if (s->kind == Stmt::Kind::Assignment && s->condition)
					{
						if (s->condition->kind == Expr::Kind::Name)
						{
							if (const void* lhs = expr_symbol(s->condition.get()))
							{
								if (in_loop && out_param_syms.count(lhs) != 0 && s->expression)
									if (const void* rhs_r = CallArgRootSymbol(s->expression.get()))
										disqualified.insert(rhs_r);
								if (mutable_u8_slice_params.count(lhs) != 0)
									mutable_u8_slice_params.erase(lhs);
								var_assigns[lhs].push_back(s);
								if (in_loop)
									updated_in_loop.insert(lhs);
								if (s->operation != "=" && s->operation != "+="
								    && s->operation != "-=" && s->operation != "++"
								    && s->operation != "--")
									has_non_cursor_assign.insert(lhs);
							}
						}
						else if (s->condition->kind != Expr::Kind::Index)
						{
							if (const void* root = CallArgRootSymbol(s->condition.get()))
								disqualified.insert(root);
						}
					}
					const bool child_in_loop =
						in_loop || s->kind == Stmt::Kind::While || s->kind == Stmt::Kind::CFor
						|| s->kind == Stmt::Kind::RangeFor;
					scan_expr(scan_expr, s->array_extent.get(), in_loop);
					scan_expr(scan_expr, s->expression.get(), in_loop);
					scan_expr(scan_expr, s->condition.get(), in_loop);
					scan_expr(scan_expr, s->decreases.get(), in_loop);
					for (const auto& pat: s->patterns)
						scan_expr(scan_expr, pat.get(), in_loop);
					self(self, s->initializer.get(), in_loop);
					self(self, s->iteration.get(), child_in_loop);
					self(self, s->then_branch.get(), child_in_loop);
					self(self, s->else_branch.get(), in_loop);
					for (const auto& c: s->statements)
						self(self, c.get(), in_loop);
					for (const auto& a: s->arms)
						self(self, a.get(), in_loop);
				};

				scan_stmt(scan_stmt, body, false);
				for (const void* dq: disqualified_slices)
					mutable_u8_slice_params.erase(dq);
				if (has_goto_or_label || mutable_u8_slice_params.empty()
				    || (mutable_usize_vars.empty() && immutable_usize_params.empty()))
					return;

				// Build transitive closure of derived const locals rooted at each mutable
				// local or immutable `usize` parameter cursor candidate.
				std::unordered_map<const void*, const void*> derived_root;
				std::unordered_set<const void*>              param_roots;
				for (const void* m: mutable_usize_vars)
					if (disqualified.count(m) == 0 && has_non_cursor_assign.count(m) == 0
					    && updated_in_loop.count(m) != 0 && cast_to_narrow_int.count(m) == 0
					    && used_in_loop_int_arith.count(m) == 0)
						derived_root[m] = m;
				for (const void* p: immutable_usize_params)
					if (disqualified.count(p) == 0 && var_assigns.count(p) == 0
					    && cast_to_narrow_int.count(p) == 0
					    && used_in_loop_int_arith.count(p) == 0)
					{
						derived_root[p] = p;
						param_roots.insert(p);
					}

				bool d_changed = true;
				while (d_changed)
				{
					d_changed = false;
					for (const DerivedCandidate& dc: derived_candidates)
					{
						if (derived_root.count(dc.sym) != 0)
							continue;
						if (const auto it = derived_root.find(dc.base_sym);
						    it != derived_root.end())
						{
							// If a derived `const` local (e.g. `const usize iter_ip = ip`) is
							// passed to a non-inline call inside a loop or used in loop integer
							// arithmetic, propagate disqualification up to its root cursor so
							// we don't force `ptrtoint - ptrtoint` inside the hot loop!
							if (disqualified.count(dc.sym) != 0
							    || cast_to_narrow_int.count(dc.sym) != 0
							    || used_in_loop_int_arith.count(dc.sym) != 0)
							{
								disqualified.insert(it->second);
								continue;
							}
							derived_root[dc.sym] = it->second;
							d_changed            = true;
						}
					}
				}
				// Drop any root (and its derived locals) disqualified by propagation above.
				for (auto it = derived_root.begin(); it != derived_root.end();)
				{
					if (disqualified.count(it->second) != 0)
						it = derived_root.erase(it);
					else
						++it;
				}

				std::unordered_set<const void*> cursor_pool;
				for (const auto& [sym, root]: derived_root)
					cursor_pool.insert(sym);

				// Map each root cursor -> set of slices/arrays it (or its derived locals)
				// indexes, AND track whether any immutable slice param is indexed by an unrelated
				// non-cursor expression.
				std::unordered_map<const void*, std::unordered_set<const void*>> root_indexed_slices;
				std::unordered_map<const void*, std::size_t> root_access_count;
				std::unordered_set<const void*> root_indexed_non_param;
				std::unordered_set<const void*> slice_has_non_cursor_loop_idx;
				std::unordered_set<const void*> slice_has_any_non_cursor_idx;
				for (const SliceAccessSite& acc: slice_accesses)
				{
					const void* base = extract_cursor_base(acc.idx_expr, cursor_pool);
					if (base)
					{
						const void* root = derived_root.at(base);
						if (acc.slice_sym && mutable_u8_slice_params.count(acc.slice_sym) != 0)
						{
							root_indexed_slices[root].insert(acc.slice_sym);
							++root_access_count[root];
						}
						else
							root_indexed_non_param.insert(root);
					}
					else if (acc.slice_sym
					         && mutable_u8_slice_params.count(acc.slice_sym) != 0)
					{
						slice_has_any_non_cursor_idx.insert(acc.slice_sym);
						if (acc.in_loop)
							slice_has_non_cursor_loop_idx.insert(acc.slice_sym);
					}
				}

				// Helper: checks if `e` is `S.len` for `slice_sym`.
				auto is_slice_len = [&](const Expr* e, const void* slice_sym) -> bool
				{
					if (!e || e->kind != Expr::Kind::Member || e->text != "len" || !e->first)
						return false;
					return expr_symbol(e->first.get()) == slice_sym;
				};

				// Helper: checks if `e` is a verified invariant conjunct proving `cur <= S.len`
				// (either `cur <= S.len`, `cur < S.len`, `cur + K <= S.len`, or reversed).
				auto invariant_proves_cur_le_len = [&](const Stmt& w,
				                                       const void* cur_sym,
				                                       const void* slice_sym) -> bool
				{
					auto check_conj = [&](auto&& self, const Expr* e) -> bool
					{
						e = unwrap_likely(e);
						if (!e)
							return false;
						if (e->kind == Expr::Kind::Binary && e->text == "&&")
							return self(self, e->first.get()) || self(self, e->second.get());
						if (e->kind != Expr::Kind::Binary || !e->first || !e->second)
							return false;
						auto match_le = [&](const Expr* lo, const Expr* hi) -> bool
						{
							if (!is_slice_len(hi, slice_sym))
								return false;
							if (expr_symbol(lo) == cur_sym)
								return true;
							// Checked unsigned `cur + K <= S.len` (outside wrapping).
							if (lo->kind == Expr::Kind::Binary && lo->text == "+" && lo->first
							    && lo->second)
							{
								const ExpressionInfo* loi = m_semantics.Get(lo);
								if (loi && is_usize_type(loi->type))
									return expr_symbol(lo->first.get()) == cur_sym
									    || expr_symbol(lo->second.get()) == cur_sym;
							}
							return false;
						};
						if (e->text == "<=" || e->text == "<")
							return match_le(e->first.get(), e->second.get());
						if (e->text == ">=" || e->text == ">")
							return match_le(e->second.get(), e->first.get());
						return false;
					};
					for (const auto& inv: w.invariants)
						if (check_conj(check_conj, inv.get()))
							return true;
					return false;
				};

				// Select cursors that exclusively index a single immutable `u8[]` slice
				// parameter `S`:
				//   - Mutable local cursors require at least one `while` loop with a
				//     kernel-verified invariant `cur <= S.len` (and no unrelated loop idx).
				//   - Immutable `usize` parameter cursors (e.g. `copy_match_fast48_v2(dst, out0)`)
				//     require >= 2 accesses to `S` and NO non-cursor accesses to `S`, so
				//     `S.ptr` becomes 100% dead after the single entry `gep i8` (and cancels
				//     cleanly with caller pointer cursors after inlining!).
				std::unordered_map<const void*, const void*> selected_root_slice;
				for (const auto& [root, slices]: root_indexed_slices)
				{
					if (slices.size() != 1 || root_indexed_non_param.count(root) != 0)
						continue;
					const void* ssym = *slices.begin();
					if (param_roots.count(root) != 0)
					{
						if (slice_has_any_non_cursor_idx.count(ssym) != 0
						    || root_access_count[root] < 2)
							continue;
						selected_root_slice[root] = ssym;
						continue;
					}
					if (slice_has_non_cursor_loop_idx.count(ssym) != 0)
						continue;
					bool has_verified_while = false;
					for (const Stmt* w: while_stmts)
						if (invariant_proves_cur_le_len(*w, root, ssym))
						{
							has_verified_while = true;
							break;
						}
					if (!has_verified_while)
						continue;
					selected_root_slice[root] = ssym;
				}
				if (selected_root_slice.empty())
					return;

				for (const auto& [root, ssym]: selected_root_slice)
					m_index_cursor_vars[root] =
						IndexCursorInfo{ssym, param_roots.count(root) != 0};
				for (const auto& [sym, root]: derived_root)
				{
					if (sym == root)
						continue;
					if (const auto it = selected_root_slice.find(root);
					    it != selected_root_slice.end())
						m_index_cursor_vars[sym] = IndexCursorInfo{it->second, true};
				}

				// Now identify `while` condition comparisons `cur <= lim` / `cur < lim` that are
				// 100% mathematically proved safe for `icmp ule/ult ptr %dp, %dp_lim`.
				auto expr_is_pure = [&](auto&& self, const Expr* e) -> bool
				{
					if (!e)
						return true;
					if (e->kind == Expr::Kind::Call)
					{
						const ExpressionInfo* ci = m_semantics.Get(e);
						if (!is_builtin_hint(e) && (!ci || !ci->is_type_conversion))
							return false;
					}
					if (!self(self, e->first.get()) || !self(self, e->second.get())
					    || !self(self, e->third.get()))
						return false;
					for (const auto& a: e->arguments)
						if (!self(self, a.get()))
							return false;
					for (const auto& it: e->initializers)
						if (!self(self, it.value.get()))
							return false;
					return true;
				};

				auto stmt_modifies_sym = [&](const Stmt* root_stmt, const void* target_sym) -> bool
				{
					bool modified = false;
					auto walk     = [&](auto&& self, const Stmt* s) -> void
					{
						if (!s || modified)
							return;
						if (s->kind == Stmt::Kind::Assignment && s->condition
						    && expr_symbol(s->condition.get()) == target_sym)
						{
							modified = true;
							return;
						}
						self(self, s->initializer.get());
						self(self, s->iteration.get());
						self(self, s->then_branch.get());
						self(self, s->else_branch.get());
						for (const auto& c: s->statements)
							self(self, c.get());
						for (const auto& a: s->arms)
							self(self, a.get());
					};
					walk(walk, root_stmt);
					return modified;
				};

				// Syntactically prove that two atoms denote the exact same immutable scalar
				// value (integer literal, unmutated non-escaped local/param, or `const`
				// global — never a mutable global or mutated/escaped binding).
				auto expr_same_pure_atom = [&](const Expr* a, const Expr* b) -> bool
				{
					if (!a || !b)
						return false;
					if (a->kind == Expr::Kind::Integer && b->kind == Expr::Kind::Integer)
						return a->integer_value == b->integer_value;
					const void* sa = expr_symbol(a);
					const void* sb = expr_symbol(b);
					if (!sa || !sb || sa != sb || disqualified.count(sa) != 0
					    || var_assigns.count(sa) != 0
					    || m_mutated_local_symbols.count(sa) != 0)
						return false;
					// Must be a local variable, non-out parameter, or immutable const global.
					if (m_local_var_symbols.count(sa) != 0)
						return true;
					if (m_current_symbol)
						for (const ParameterSymbol& p: m_current_symbol->parameters)
							if (p.symbol == sa)
								return !p.out;
					if (const auto rg = m_semantics.resolved_globals.find(a);
					    rg != m_semantics.resolved_globals.end())
						return m_const_globals.count(rg->second) != 0;
					return m_const_globals.count(a->text) != 0;
				};

				// Collect all guarded downward-clamp assignments `if (... && L > C) { L = C; }`
				// whose entire condition is pure (no calls that could mutate `L` or `C`).
				std::unordered_set<const Stmt*> downward_clamp_assigns;
				auto collect_clamps = [&](auto&& self, const Stmt* s, bool in_wrapping) -> void
				{
					if (!s)
						return;
					if (s->kind == Stmt::Kind::Wrapping)
					{
						self(self, s->then_branch.get(), true);
						for (const auto& c: s->statements)
							self(self, c.get(), true);
						return;
					}
					if (!in_wrapping && s->kind == Stmt::Kind::If && s->condition && s->then_branch
					    && !s->else_branch && expr_is_pure(expr_is_pure, s->condition.get()))
					{
						const Stmt* assign = s->then_branch.get();
						if (assign->kind == Stmt::Kind::Block && assign->statements.size() == 1)
							assign = assign->statements[0].get();
						if (assign && assign->kind == Stmt::Kind::Assignment
						    && assign->operation == "=" && assign->condition
						    && assign->expression)
						{
							const void* lsym = expr_symbol(assign->condition.get());
							const Expr* c_rhs = assign->expression.get();
							auto cond_proves_l_ge_c = [&](auto&& rec, const Expr* ce) -> bool
							{
								ce = unwrap_likely(ce);
								if (!ce)
									return false;
								if (ce->kind == Expr::Kind::Binary && ce->text == "&&")
									return rec(rec, ce->first.get())
									    || rec(rec, ce->second.get());
								if (ce->kind != Expr::Kind::Binary || !ce->first || !ce->second)
									return false;
								if (ce->text == ">" || ce->text == ">=")
									return expr_symbol(ce->first.get()) == lsym
									    && expr_same_pure_atom(ce->second.get(), c_rhs);
								if (ce->text == "<" || ce->text == "<=")
									return expr_symbol(ce->second.get()) == lsym
									    && expr_same_pure_atom(ce->first.get(), c_rhs);
								return false;
							};
							if (lsym && cond_proves_l_ge_c(cond_proves_l_ge_c, s->condition.get()))
								downward_clamp_assigns.insert(assign);
						}
					}
					self(self, s->initializer.get(), in_wrapping);
					self(self, s->iteration.get(), in_wrapping);
					self(self, s->then_branch.get(), in_wrapping);
					self(self, s->else_branch.get(), in_wrapping);
					for (const auto& c: s->statements)
						self(self, c.get(), in_wrapping);
					for (const auto& a: s->arms)
						self(self, a.get(), in_wrapping);
				};
				collect_clamps(collect_clamps, body, false);

				// Track which variable declarations and while loops are inside `wrapping`.
				std::unordered_set<const Stmt*> stmts_in_wrapping;
				auto mark_wrapping = [&](auto&& self, const Stmt* s, bool in_w) -> void
				{
					if (!s)
						return;
					if (in_w)
						stmts_in_wrapping.insert(s);
					const bool next_w = in_w || s->kind == Stmt::Kind::Wrapping;
					self(self, s->initializer.get(), next_w);
					self(self, s->iteration.get(), next_w);
					self(self, s->then_branch.get(), next_w);
					self(self, s->else_branch.get(), next_w);
					for (const auto& c: s->statements)
						self(self, c.get(), next_w);
					for (const auto& a: s->arms)
						self(self, a.get(), next_w);
				};
				mark_wrapping(mark_wrapping, body, false);

				auto expr_bounded_by_slice_len =
					[&](auto&& self, const Expr* e, const void* slice_sym, int depth) -> bool
				{
					if (!e || depth > 4)
						return false;
					if (is_slice_len(e, slice_sym))
						return true;
					// Checked unsigned subtraction `S.len - X` (outside wrapping): `0 <= S.len - X <= S.len`.
					if (e->kind == Expr::Kind::Binary && e->text == "-" && e->first && e->second)
					{
						const ExpressionInfo* ei = m_semantics.Get(e);
						if (ei && is_usize_type(ei->type)
						    && is_slice_len(e->first.get(), slice_sym))
							return true;
					}
					// Ternary minimum: `a < b ? a : b` / `a <= b ? a : b` / `a > b ? b : a` / `a >= b ? b : a`
					// where `a` (or `b`) is bounded by `S.len` -> `min(a, b) <= a <= S.len`!
					if (e->kind == Expr::Kind::Conditional && e->first && e->second && e->third
					    && e->first->kind == Expr::Kind::Binary && e->first->first
					    && e->first->second)
					{
						const Expr* c  = e->first.get();
						const Expr* t  = e->second.get();
						const Expr* f  = e->third.get();
						const bool  is_min =
							((c->text == "<" || c->text == "<=")
							 && expr_same_pure_atom(c->first.get(), t)
							 && expr_same_pure_atom(c->second.get(), f))
							|| ((c->text == ">" || c->text == ">=")
							    && expr_same_pure_atom(c->first.get(), f)
							    && expr_same_pure_atom(c->second.get(), t));
						if (is_min
						    && (self(self, t, slice_sym, depth + 1)
						        || self(self, f, slice_sym, depth + 1)))
							return true;
					}
					// Non-address-taken local `usize` variable initialized `<= S.len` and only
					// ever assigned downward clamps (`if (... && L > C) L = C;`).
					if (const void* lsym = expr_symbol(e))
					{
						if (disqualified.count(lsym) != 0)
							return false;
						const auto dit = var_decls.find(lsym);
						if (dit == var_decls.end() || !dit->second->expression
						    || stmts_in_wrapping.count(dit->second) != 0)
							return false;
						const Type ty = ResolveStatementType(*dit->second);
						if (!is_usize_type(ty))
							return false;
						if (!self(self, dit->second->expression.get(), slice_sym, depth + 1))
							return false;
						if (const auto ait = var_assigns.find(lsym); ait != var_assigns.end())
						{
							for (const Stmt* as: ait->second)
							{
								if (stmts_in_wrapping.count(as) != 0)
									return false;
								if (downward_clamp_assigns.count(as) != 0)
									continue;
								if (as->operation == "=" && as->expression
								    && self(self, as->expression.get(), slice_sym, depth + 1))
									continue;
								return false;
							}
						}
						return true;
					}
					return false;
				};

				std::unordered_set<const void*> roots_with_ptr_cmp;
				std::unordered_set<const void*> roots_with_unconverted_loop_cmp;
				for (const Stmt* w: while_stmts)
				{
					if (!w->condition)
						continue;
					// Track every root cursor mentioned inside this `while` condition.
					std::unordered_set<const void*> cond_roots;
					auto find_cond_roots = [&](auto&& self, const Expr* e) -> void
					{
						if (!e)
							return;
						if (const void* s = expr_symbol(e);
						    s && selected_root_slice.count(s) != 0 && param_roots.count(s) == 0)
							cond_roots.insert(s);
						self(self, e->first.get());
						self(self, e->second.get());
						self(self, e->third.get());
						for (const auto& a: e->arguments)
							self(self, a.get());
					};
					find_cond_roots(find_cond_roots, w->condition.get());

					std::unordered_set<const Expr*> converted_in_this_while;
					if (stmts_in_wrapping.count(w) == 0
					    && expr_is_pure(expr_is_pure, w->condition.get()))
					{
						auto scan_while_cond = [&](auto&& self, const Expr* ce) -> void
						{
							ce = unwrap_likely(ce);
							if (!ce)
								return;
							if (ce->kind == Expr::Kind::Binary && ce->text == "&&")
							{
								self(self, ce->first.get());
								self(self, ce->second.get());
								return;
							}
							if (ce->kind != Expr::Kind::Binary || !ce->first || !ce->second)
								return;
							if (ce->text != "<" && ce->text != "<=" && ce->text != ">"
							    && ce->text != ">=")
								return;
							const Expr* cur_side = nullptr;
							const Expr* lim_side = nullptr;
							if (const void* ls = expr_symbol(ce->first.get());
							    ls && selected_root_slice.count(ls) != 0)
							{
								cur_side = ce->first.get();
								lim_side = ce->second.get();
							}
							else if (const void* rs = expr_symbol(ce->second.get());
							         rs && selected_root_slice.count(rs) != 0)
							{
								cur_side = ce->second.get();
								lim_side = ce->first.get();
							}
							if (!cur_side || !lim_side)
								return;
							const void* cur_sym = expr_symbol(cur_side);
							const void* ssym    = selected_root_slice.at(cur_sym);
							if (!invariant_proves_cur_le_len(*w, cur_sym, ssym))
								return;
							if (!expr_bounded_by_slice_len(
									expr_bounded_by_slice_len, lim_side, ssym, 0
								))
								return;
							// Require `lim_side` not mutated inside the loop so LICM hoists `%dp_lim`.
							if (const void* lim_sym = expr_symbol(lim_side);
							    lim_sym && stmt_modifies_sym(w->then_branch.get(), lim_sym))
								return;
							m_index_cursor_ptr_cmps[ce] = ssym;
							converted_in_this_while.insert(ce);
							roots_with_ptr_cmp.insert(cur_sym);
						};
						scan_while_cond(scan_while_cond, w->condition.get());
					}

					// If a mutable cursor appears in a `while` condition outside any converted
					// pointer comparison (e.g. `while (p < win.len && p < start + 18)`), the loop
					// header would force `ptrtoint - ptrtoint` every iteration and break SCEV
					// unrolling; reject that cursor.
					auto check_unconverted = [&](auto&& self, const Expr* e) -> void
					{
						if (!e || converted_in_this_while.count(e) != 0)
							return;
						if (const void* s = expr_symbol(e);
						    s && cond_roots.count(s) != 0)
						{
							roots_with_unconverted_loop_cmp.insert(s);
							return;
						}
						self(self, e->first.get());
						self(self, e->second.get());
						self(self, e->third.get());
						for (const auto& a: e->arguments)
							self(self, a.get());
					};
					check_unconverted(check_unconverted, w->condition.get());
				}

				// Prune any mutable cursor whose loop condition did not cleanly convert to
				// pointer comparisons (eliminates `ptrtoint - ptrtoint` inside hot loops).
				std::unordered_set<const void*> pruned_roots;
				for (const auto& [root, ssym]: selected_root_slice)
				{
					if (param_roots.count(root) != 0)
						continue;
					if (roots_with_ptr_cmp.count(root) == 0
					    || roots_with_unconverted_loop_cmp.count(root) != 0)
						pruned_roots.insert(root);
				}
				if (!pruned_roots.empty())
				{
					for (const void* pr: pruned_roots)
						m_index_cursor_vars.erase(pr);
					for (const auto& [sym, root]: derived_root)
						if (pruned_roots.count(root) != 0)
							m_index_cursor_vars.erase(sym);
					for (auto it = m_index_cursor_ptr_cmps.begin();
					     it != m_index_cursor_ptr_cmps.end();)
					{
						const Expr* ce = it->first;
						const void* ls = expr_symbol(ce->first.get());
						const void* rs = expr_symbol(ce->second.get());
						if ((ls && pruned_roots.count(ls) != 0)
						    || (rs && pruned_roots.count(rs) != 0))
							it = m_index_cursor_ptr_cmps.erase(it);
						else
							++it;
					}
				}
			}

			struct CountedAscendingCForInfo
			{
				const void* iv_symbol  = nullptr;
				const Expr* limit_expr = nullptr;
				Type        iv_type;
			};

			std::optional<CountedAscendingCForInfo> AnalyzeCountedAscendingCFor(
				const Stmt&                            statement,
				const std::unordered_set<const void*>& escaped_symbols,
				const FunctionSymbol*                  enclosing_function
			) const
			{
				if (statement.kind != Stmt::Kind::CFor || !statement.initializer
				    || !statement.condition || !statement.iteration)
					return std::nullopt;
				if (statement.initializer->kind != Stmt::Kind::Variable
				    || statement.initializer->is_const || !statement.initializer->expression)
					return std::nullopt;
				const void* iv_symbol = static_cast<const void*>(statement.initializer.get());
				if (escaped_symbols.count(iv_symbol) != 0)
					return std::nullopt;
				const auto type_it = m_semantics.statement_types.find(statement.initializer.get());
				if (type_it == m_semantics.statement_types.end()
				    || type_it->second.kind != Type::Kind::Integer)
					return std::nullopt;
				const Type& iv_type = type_it->second;

				// Condition must be `i < limit` or `limit > i` on the same concrete integer type.
				const Expr* cond_ptr = UnwrapBranchHints(statement.condition.get());
				if (!cond_ptr || cond_ptr->kind != Expr::Kind::Binary || !cond_ptr->first
				    || !cond_ptr->second)
					return std::nullopt;
				const Expr& cond = *cond_ptr;
				const Expr* iv_cond_expr = nullptr;
				const Expr* limit_expr   = nullptr;
				if (cond.text == "<")
				{
					iv_cond_expr = cond.first.get();
					limit_expr   = cond.second.get();
				}
				else if (cond.text == ">")
				{
					limit_expr   = cond.first.get();
					iv_cond_expr = cond.second.get();
				}
				else
					return std::nullopt;
				const ExpressionInfo* iv_cond_info = m_semantics.Get(iv_cond_expr);
				const ExpressionInfo* limit_info   = m_semantics.Get(limit_expr);
				if (!iv_cond_info || iv_cond_expr->kind != Expr::Kind::Name
				    || iv_cond_info->symbol != iv_symbol || !limit_info
				    || limit_info->type.WithoutRefinement().WithoutSecret()
				           != iv_type.WithoutRefinement().WithoutSecret())
					return std::nullopt;

				// Iteration must be a pure literal unit ascending step (`i++`, `i += 1`,
				// `i = i + 1`, or `i = 1 + i`) with no calls, casts, or constant-folder reliance.
				const Stmt& iter = *statement.iteration;
				if (iter.kind != Stmt::Kind::Assignment || !iter.condition
				    || iter.condition->kind != Expr::Kind::Name)
					return std::nullopt;
				const ExpressionInfo* iter_lhs_info = m_semantics.Get(iter.condition.get());
				if (!iter_lhs_info || iter_lhs_info->symbol != iv_symbol)
					return std::nullopt;
				bool is_unit_step = false;
				if (iter.operation == "++" && !iter.expression)
					is_unit_step = true;
				else if (iter.operation == "+=" && IsLiteralUnitInt(iter.expression.get()))
					is_unit_step = true;
				else if (iter.operation == "=" && iter.expression
				         && iter.expression->kind == Expr::Kind::Binary
				         && iter.expression->text == "+" && iter.expression->first
				         && iter.expression->second)
				{
					const ExpressionInfo* lhs_i = m_semantics.Get(iter.expression->first.get());
					const ExpressionInfo* rhs_i = m_semantics.Get(iter.expression->second.get());
					if (lhs_i && iter.expression->first->kind == Expr::Kind::Name
					    && lhs_i->symbol == iv_symbol
					    && IsLiteralUnitInt(iter.expression->second.get()))
						is_unit_step = true;
					else if (rhs_i && iter.expression->second->kind == Expr::Kind::Name
					         && rhs_i->symbol == iv_symbol
					         && IsLiteralUnitInt(iter.expression->first.get()))
						is_unit_step = true;
				}
				if (!is_unit_step)
					return std::nullopt;

				// Reject if body contains any label (goto could bypass entry check) or mutates `i`
				// or any symbol referenced by `limit_expr`.
				if (StatementContainsLabel(statement.then_branch.get()))
					return std::nullopt;
				std::unordered_set<const void*> out_param_symbols;
				if (enclosing_function)
					for (const ParameterSymbol& param: enclosing_function->parameters)
						if (param.out && param.symbol)
							out_param_symbols.insert(param.symbol);
				std::unordered_set<const void*> mutated_symbols;
				auto record_call_mutations = [&](auto&& self, const Expr* e) -> void
				{
					if (!e)
						return;
					if (e->kind == Expr::Kind::Call)
					{
						const auto  rc     = m_semantics.resolved_calls.find(e);
						const auto* callee = [&]() -> const FunctionSymbol*
						{
							if (rc != m_semantics.resolved_calls.end())
							{
								const auto it = m_semantics.functions.find(rc->second);
								return it == m_semantics.functions.end() ? nullptr : &it->second;
							}
							if (e->first && e->first->kind == Expr::Kind::Name)
							{
								const auto it = m_semantics.functions.find(e->first->text);
								return it == m_semantics.functions.end() ? nullptr : &it->second;
							}
							return nullptr;
						}();
						for (std::size_t ai = 0; ai < e->arguments.size(); ++ai)
						{
							const bool may_mutate =
								!callee
								|| (ai < callee->parameters.size() && callee->parameters[ai].out);
							if (may_mutate)
								if (const void* root = CallArgRootSymbol(e->arguments[ai].get()))
									mutated_symbols.insert(root);
						}
					}
					self(self, e->first.get());
					self(self, e->second.get());
					self(self, e->third.get());
					for (const auto& arg: e->arguments)
						self(self, arg.get());
					for (const auto& init: e->initializers)
						self(self, init.value.get());
				};
				auto collect_mutations = [&](auto&& self, const Stmt* s) -> void
				{
					if (!s)
						return;
					if (s->kind == Stmt::Kind::Assignment && s->condition)
					{
						// Direct variable mutation (`x = ...`, `x += ...`, `x++`).
						// Indexing (`dst[i] = ...`) mutates elements, not `dst.len`,
						// while direct root symbol is still conservatively tracked for scalar vars.
						if (s->condition->kind == Expr::Kind::Name)
						{
							if (const ExpressionInfo* lhs = m_semantics.Get(s->condition.get());
							    lhs && lhs->symbol)
								mutated_symbols.insert(lhs->symbol);
						}
						else if (s->condition->kind == Expr::Kind::Member)
						{
							if (const void* root = CallArgRootSymbol(s->condition.get()))
								mutated_symbols.insert(root);
						}
					}
					record_call_mutations(record_call_mutations, s->array_extent.get());
					record_call_mutations(record_call_mutations, s->expression.get());
					record_call_mutations(record_call_mutations, s->condition.get());
					self(self, s->initializer.get());
					self(self, s->iteration.get());
					self(self, s->then_branch.get());
					self(self, s->else_branch.get());
					for (const auto& child: s->statements)
						self(self, child.get());
					for (const auto& arm: s->arms)
						self(self, arm.get());
				};
				collect_mutations(collect_mutations, statement.then_branch.get());
				if (mutated_symbols.count(iv_symbol) != 0)
					return std::nullopt;

				// Verify `limit_expr` is pure and loop-invariant (constant, const global,
				// non-escaped unmodified scalar local/param, or `.len` of a non-escaped unmodified
				// sequence local/param).
				auto is_loop_invariant_limit = [&](const Expr* lim) -> bool
				{
					if (!lim)
						return false;
					if (lim->kind == Expr::Kind::Integer)
						return true;
					if (lim->kind == Expr::Kind::Name)
					{
						if (const auto rg = m_semantics.resolved_globals.find(lim);
						    rg != m_semantics.resolved_globals.end())
						{
							const auto git = m_semantics.globals.find(rg->second);
							return git != m_semantics.globals.end()
							    && git->second.declaration != nullptr;
						}
						if (const auto git = m_semantics.globals.find(lim->text);
						    git != m_semantics.globals.end() && git->second.declaration != nullptr
						    && (!limit_info || limit_info->symbol == git->second.symbol))
							return true;
						if (!limit_info || !limit_info->symbol || limit_info->symbol == iv_symbol)
							return false;
						return out_param_symbols.count(limit_info->symbol) == 0
						    && escaped_symbols.count(limit_info->symbol) == 0
						    && mutated_symbols.count(limit_info->symbol) == 0;
					}
					if (lim->kind == Expr::Kind::Member && lim->text == "len" && lim->first
					    && lim->first->kind == Expr::Kind::Name)
					{
						const ExpressionInfo* seq_info = m_semantics.Get(lim->first.get());
						if (!seq_info || !seq_info->type.IsSequence())
							return false;
						if (seq_info->type.kind == Type::Kind::Array)
							return true;
						if (!seq_info->symbol || seq_info->symbol == iv_symbol)
							return false;
						return out_param_symbols.count(seq_info->symbol) == 0
						    && escaped_symbols.count(seq_info->symbol) == 0
						    && mutated_symbols.count(seq_info->symbol) == 0;
					}
					return false;
				};
				if (!is_loop_invariant_limit(limit_expr))
					return std::nullopt;

				return CountedAscendingCForInfo{iv_symbol, limit_expr, iv_type};
			}

			bool TypeContainsPointerOrSlice(const Type& type) const
			{
				std::unordered_set<std::string> visited;
				auto walk = [&](const auto& self, const Type& t) -> bool
				{
					if (t.kind == Type::Kind::Slice || t.kind == Type::Kind::Pointer
					    || t.kind == Type::Kind::DynamicArray || t.kind == Type::Kind::Error)
						return true;
					if (t.element && self(self, *t.element))
						return true;
					if (t.kind == Type::Kind::Struct && visited.insert("S:" + t.name).second)
					{
						const auto it = m_semantics.structs.find(t.name);
						if (it == m_semantics.structs.end())
							return true;
						for (const StructFieldSymbol& f: it->second.fields)
							if (self(self, f.type))
								return true;
					}
					if (t.kind == Type::Kind::Union && visited.insert("U:" + t.name).second)
					{
						const auto it = m_semantics.unions.find(t.name);
						if (it == m_semantics.unions.end())
							return true;
						for (const UnionVariantSymbol& v: it->second.variants)
							if (self(self, v.type))
								return true;
					}
					return false;
				};
				return walk(walk, type);
			}

			bool TargetSupportsPreserveMost() const
			{
				// Explicit allowlist verified on LLVM 21: x86_64 and aarch64 on Linux/Darwin.
				// Never enable on Win64/UEFI/i686/RISC-V/Wasm/bare-metal.
				if (IsBareMetalTarget())
					return false;
				const CanonicalTargetTriple parsed = ParseCanonicalTargetTriple(m_triple, true);
				if (!parsed.valid)
					return false;
				const bool arch_ok =
					(parsed.arch == "x86_64" || parsed.arch == "aarch64" || parsed.arch == "arm64");
				const bool os_ok = (parsed.os == "linux" || IsDarwinOs(parsed.os));
				return arch_ok && os_ok;
			}

			bool FunctionEligibleForPreserveMost(const FunctionSymbol& symbol) const
			{
				if (!symbol.declaration || symbol.is_imported || symbol.is_pub
				    || symbol.export_linkage != ExportLinkage::None
				    || symbol.declaration->is_extern || symbol.declaration->name == "main"
				    || !symbol.declaration->is_cold || ReturnBySretPointer(symbol))
					return false;
				// Return type: void, bool, or scalar integer <= 64 bits (single GPR).
				const Type& rt = symbol.return_type;
				if (rt.kind != Type::Kind::Void && rt.WithoutSecret() != Type::Bool()
				    && !(rt.IsConcreteInteger() && rt.bit_width <= 64))
					return false;
				// Count ABI argument registers conservatively (i128 = 2 regs, slice = 2 regs).
				// Both x86-64 and AArch64 `preserve_mostcc` support register + stack scalar/ptr
				// args cleanly while still preserving caller-saved GPRs across cold calls.
				constexpr unsigned max_regs = 24u;
				unsigned           reg_cnt  = 0;
				for (const ParameterSymbol& p: symbol.parameters)
				{
					if (p.out || PassParamByPointer(symbol, p))
						reg_cnt += 1;
					else if (p.type.kind == Type::Kind::Slice)
						reg_cnt += 2;
					else if (p.type.kind == Type::Kind::Pointer
					         || p.type.WithoutSecret() == Type::Bool()
					         || p.type.kind == Type::Kind::Enum)
						reg_cnt += 1;
					else if (p.type.IsConcreteInteger())
						reg_cnt += (p.type.bit_width > 64) ? 2u : 1u;
					else
						return false;  // Exclude by-value structs/arrays/floats/vectors.
				}
				return reg_cnt <= max_regs;
			}

			static std::vector<std::string> CanonicalTargetFeatures(const FunctionDecl& fn)
			{
				std::vector<std::string> out = fn.target_features;
				std::sort(out.begin(), out.end());
				out.erase(std::unique(out.begin(), out.end()), out.end());
				return out;
			}

			static bool IsKnownTerminatingBuiltin(std::string_view name)
			{
				static const std::unordered_set<std::string_view> kBuiltins = {
					"addc_u32",       "addc_u64",       "bitreverse32",   "bitreverse64",
					"bswap16",        "bswap32",        "bswap64",        "bzhi32",
					"bzhi64",         "ceil",           "cfg",            "clmul_u64",
					"clmul_u64x2",    "clz32",          "clz64",          "copysign",
					"cpu_has",        "ct_select",      "ctz32",          "ctz64",
					"declassify",     "fabs",           "finite",         "floor",
					"fma",            "is_finite",      "is_inf",         "is_nan",
					"likely",         "load_be16",      "load_be32",      "load_be64",
					"load_le16",      "load_le32",      "load_le64",      "maxnum",
					"minnum",         "mul_wide_i64",   "mul_wide_u32",   "mul_wide_u64",
					"pdep32",         "pdep64",         "pext32",         "pext64",
					"popcnt32",       "popcnt64",       "prefetch_read",  "prefetch_write",
					"raw_ptr",        "rotl32",         "rotl64",         "rotr32",
					"rotr64",         "round",          "simd_mismatch_u8x16",
					"simd_mismatch_u8x32", "smulh_i64", "sqrt",           "store_be16",
					"store_be32",     "store_be64",     "store_le16",     "store_le32",
					"store_le64",     "subb_u32",       "subb_u64",       "target_has",
					"trunc",          "umulh_u64",      "unlikely",       "vabs",
					"vabs_diff",      "vadd_sat",       "vaes_dec",       "vaes_dec_last",
					"vaes_enc",       "vaes_enc_last",  "vaes_imc",       "vall",
					"vany",           "vavg",           "vavg_round",     "vbitcast",
					"vcast",          "vdot_i16",       "vdot_u8_i8",     "vdot_u8_u8",
					"vfma",           "vhmax",          "vhmin",          "vhsum",
					"vhsum_wide",     "vload",          "vload_bytes",    "vload_partial",
					"vmask_first",    "vmask_from_bits","vmax",           "vmin",
					"vmovemask",      "vnarrow_sat",    "vnarrow_trunc",  "vpmull_u64",
					"vpshufb",        "vsad",           "vselect",        "vsha256_msg1",
					"vsha256_msg2",   "vsha256_rnds2",  "vshift_lanes_left",
					"vshift_lanes_right", "vshuffle",   "vstore",         "vstore_bytes",
					"vstore_partial", "vstore_stream",  "vsub_sat",       "vunzip_hi",
					"vunzip_lo",      "vwiden_hi",      "vwiden_lo",      "vzip_hi",
					"vzip_lo",
				};
				return kBuiltins.count(name) != 0;
			}

			// Direct builtins proven never to write through an argument lvalue via `EmitAddress`
			// (excludes the 8 lvalue-output builtins `addc_*`, `subb_*`, `mul_wide_*`, `clmul_u64`
			// and fails closed for any unknown/future builtin).
			static bool IsKnownNonMutatingBuiltin(std::string_view name)
			{
				if (name == "addc_u32" || name == "addc_u64" || name == "subb_u32"
				    || name == "subb_u64" || name == "mul_wide_u32" || name == "mul_wide_u64"
				    || name == "mul_wide_i64" || name == "clmul_u64")
					return false;
				return IsKnownTerminatingBuiltin(name) || IsHostedIOFunction(name)
				    || Type::ParseBuiltinVectorTypeName(name).has_value();
			}

			void ApplyVerifiedFunctionAttributes()
			{
				m_fn_writes_mutable_global.clear();
				struct InternalCallSite
				{
					std::string caller;
					std::string callee;
					const Expr* call_expr = nullptr;
				};
				struct FnInfo
				{
					const FunctionDecl*             decl   = nullptr;
					const FunctionSymbol*           symbol = nullptr;
					LLVMValueRef                    fn     = nullptr;
					std::vector<std::string>        local_callees;
					std::unordered_set<const void*> local_vars;
					std::unordered_set<const void*> escaped;
					std::unordered_set<const void*> mutated_params;
					bool                            direct_nounwind          = true;
					bool                            direct_willreturn        = true;
					bool                            direct_no_escape         = true;
					bool                            direct_writes_mut_global = false;
					bool                            direct_reads_mut_global  = false;
					bool                            has_unsafe               = false;
					std::vector<std::string>        canonical_features;
				};
				std::unordered_map<std::string, FnInfo> infos;
				std::unordered_set<std::string>         address_taken_fns;
				std::unordered_set<std::string>         tail_called_fns;
				std::vector<InternalCallSite>           internal_call_sites;
				std::unordered_map<std::string, std::vector<std::vector<std::string>>>
					caller_feature_sets;

				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function
					    || declaration->function->is_extern || declaration->function->is_spec
					    || declaration->function->is_lemma)
						continue;
					const FunctionDecl& fn_decl = *declaration->function;
					const auto          sym_it  = m_semantics.functions.find(fn_decl.name);
					const auto          val_it  = m_functions.find(fn_decl.name);
					if (sym_it == m_semantics.functions.end() || val_it == m_functions.end())
						continue;
					FnInfo fi;
					fi.decl               = &fn_decl;
					fi.symbol             = &sym_it->second;
					fi.fn                 = val_it->second;
					fi.canonical_features = CanonicalTargetFeatures(fn_decl);
					if (fi.symbol->is_unsafe || !fn_decl.body)
					{
						fi.direct_willreturn        = false;
						fi.direct_no_escape         = false;
						fi.direct_writes_mut_global = true;
						fi.direct_reads_mut_global  = true;
						fi.has_unsafe               = true;
					}
					// `captures(none)` soundness gate: return type and writable parameters must
					// not transitively contain any slice, pointer, or dynamic array that could
					// receive a pointer derived from another parameter.
					if (TypeContainsPointerOrSlice(fi.symbol->return_type))
						fi.direct_no_escape = false;
					for (const ParameterSymbol& p: fi.symbol->parameters)
					{
						if (p.out && TypeContainsPointerOrSlice(p.type))
							fi.direct_no_escape = false;
						else if (!p.out && (p.type.kind == Type::Kind::Slice
						                    || p.type.kind == Type::Kind::Pointer)
						         && !p.type.is_const && p.type.element
						         && TypeContainsPointerOrSlice(*p.type.element))
							fi.direct_no_escape = false;
					}

					CollectEscapedSymbolsInBody(fn_decl.body.get(), fi.local_vars, fi.escaped);
					const auto& local_vars = fi.local_vars;
					const auto& escaped    = fi.escaped;

					auto is_mutable_global_root = [&](const Expr* target) -> bool
					{
						const Expr* cur = target;
						while (cur)
						{
							if (cur->kind == Expr::Kind::Member && cur->first)
								cur = cur->first.get();
							else if (cur->kind == Expr::Kind::Index && cur->first)
								cur = cur->first.get();
							else if (cur->kind == Expr::Kind::Unary && cur->text == "*" && cur->first)
								return true;  // Dereference may write a mutable global.
							else
								break;
						}
						if (!cur)
							return false;
						if (const auto rg = m_semantics.resolved_globals.find(cur);
						    rg != m_semantics.resolved_globals.end())
						{
							return m_const_globals.count(rg->second) == 0;
						}
						if (cur->kind == Expr::Kind::Name)
						{
							const ExpressionInfo* ei = m_semantics.Get(cur);
							if (ei && ei->symbol && local_vars.count(ei->symbol) == 0)
							{
								const auto git = m_semantics.globals.find(cur->text);
								if (git != m_semantics.globals.end()
								    && git->second.symbol == ei->symbol
								    && m_const_globals.count(cur->text) == 0)
									return true;
							}
						}
						return false;
					};

					auto scan_expr = [&](auto&& self, const Expr* e, bool is_call_callee) -> void
					{
						if (!e)
							return;
						if (!is_call_callee && e->kind == Expr::Kind::Name)
						{
							const ExpressionInfo* ei = m_semantics.Get(e);
							if (ei && ei->symbol && m_semantics.functions.count(e->text) != 0
							    && local_vars.count(ei->symbol) == 0)
								address_taken_fns.insert(e->text);
							if (is_mutable_global_root(e))
								fi.direct_reads_mut_global = true;
						}
						if (e->kind == Expr::Kind::Member && is_mutable_global_root(e))
							fi.direct_reads_mut_global = true;
						if (e->kind == Expr::Kind::Call)
						{
							const auto            rc   = m_semantics.resolved_calls.find(e);
							const ExpressionInfo* ci   = m_semantics.Get(e);
							const std::string callee_name =
								rc != m_semantics.resolved_calls.end()
									? rc->second
									: (e->first ? e->first->text : std::string{});
							bool is_union_ctor = false;
							if (ci && ci->type.kind == Type::Kind::Union && ci->interval.known
							    && e->arguments.size() == 1
							    && rc == m_semantics.resolved_calls.end() && e->first
							    && m_semantics.Get(e->first.get()) == nullptr)
							{
								const auto uit = m_semantics.unions.find(ci->type.name);
								if (uit != m_semantics.unions.end()
								    && ci->interval.lower < uit->second.variants.size())
								{
									const std::string& vname =
										uit->second
											.variants[static_cast<std::size_t>(ci->interval.lower)]
											.name;
									if (e->first->kind == Expr::Kind::EnumShorthand
									    && e->first->text == vname)
									{
										is_union_ctor = true;
									}
									else if (e->first->kind == Expr::Kind::Member
									         && e->first->first
									         && m_semantics.Get(e->first->first.get()) == nullptr
									         && e->first->first->kind == Expr::Kind::Name
									         && e->first->first->text == ci->type.name
									         && e->first->text == vname)
									{
										is_union_ctor = true;
									}
								}
							}
							const bool is_direct_hosted_io =
								rc == m_semantics.resolved_calls.end() && ci != nullptr
								&& e->first && e->first->kind == Expr::Kind::Name
								&& m_semantics.Get(e->first.get()) == nullptr
								&& IsHostedIOFunction(callee_name);
							if (is_direct_hosted_io)
							{
								fi.direct_nounwind   = false;
								fi.direct_willreturn = false;
								fi.direct_no_escape  = false;
							}
							else if (const auto cit = m_semantics.functions.find(callee_name);
							         cit != m_semantics.functions.end()
							         && rc != m_semantics.resolved_calls.end())
							{
								// Track any parameter passed as `out` (to extern, imported, or
								// local callees) so mutated params never keep incoming origin.
								const std::size_t na = std::min(
									e->arguments.size(), cit->second.parameters.size()
								);
								for (std::size_t ai = 0; ai < na; ++ai)
									if (cit->second.parameters[ai].out)
										if (const void* r =
										        CallArgRootSymbol(e->arguments[ai].get()))
											fi.mutated_params.insert(r);
								if (cit->second.is_extern || cit->second.is_imported)
								{
									fi.direct_nounwind          = false;
									fi.direct_willreturn        = false;
									fi.direct_no_escape         = false;
									fi.direct_writes_mut_global = true;
									fi.direct_reads_mut_global  = true;
								}
								else if (!cit->second.is_spec && !cit->second.is_lemma)
								{
									fi.local_callees.push_back(callee_name);
									caller_feature_sets[callee_name].push_back(
										fi.canonical_features
									);
									if (!cit->second.is_pub
									    && cit->second.export_linkage == ExportLinkage::None
									    && callee_name != "main")
									{
										internal_call_sites.push_back(InternalCallSite{
											fn_decl.name,
											callee_name,
											e,
										});
									}
								}
							}
							else if (!is_union_ctor)
							{
								// Fail closed on unknown/indirect calls; require positive semantic
								// confirmation (`ci != nullptr` and callee `Name` not bound to a
								// value symbol) alongside explicit allowlist membership.
								const bool is_semantic_direct_builtin =
									ci != nullptr && e->first
									&& e->first->kind == Expr::Kind::Name
									&& m_semantics.Get(e->first.get()) == nullptr;
								const bool known_safe_builtin =
									((ci && ci->is_type_conversion)
									 || (is_semantic_direct_builtin
									     && IsKnownTerminatingBuiltin(callee_name))
									 || (is_semantic_direct_builtin
									     && Type::ParseBuiltinVectorTypeName(callee_name)
									            .has_value()))
									&& callee_name != "abort" && callee_name != "trap"
									&& callee_name != "exit";
								if (!known_safe_builtin)
								{
									fi.direct_nounwind          = false;
									fi.direct_willreturn        = false;
									fi.direct_no_escape         = false;
									fi.direct_writes_mut_global = true;
									fi.direct_reads_mut_global  = true;
								}
								if (callee_name == "raw_ptr")
									fi.direct_no_escape = false;
							}
							self(self, e->first.get(), rc != m_semantics.resolved_calls.end());
							self(self, e->second.get(), false);
							self(self, e->third.get(), false);
							for (const auto& a: e->arguments)
								self(self, a.get(), false);
							for (const auto& it: e->initializers)
								self(self, it.value.get(), false);
							return;
						}
						self(self, e->first.get(), false);
						self(self, e->second.get(), false);
						self(self, e->third.get(), false);
						for (const auto& a: e->arguments)
							self(self, a.get(), false);
						for (const auto& it: e->initializers)
							self(self, it.value.get(), false);
					};
					auto scan_stmt = [&](auto&& self, const Stmt* s) -> void
					{
						if (!s)
							return;
						if (s->kind == Stmt::Kind::Unsafe)
						{
							fi.has_unsafe               = true;
							fi.direct_willreturn        = false;
							fi.direct_no_escape         = false;
							fi.direct_writes_mut_global = true;
							fi.direct_reads_mut_global  = true;
						}
						// Detect tail-call position (`return callee(...)`) in non-inline callers:
						// never convert a tail-called cold helper to `preserve_mostcc` because
						// LLVM cannot tail-call `preserve_mostcc` from a `ccc` caller.
						if (!fn_decl.is_inline && s->kind == Stmt::Kind::Return && s->expression
						    && s->expression->kind == Expr::Kind::Call)
						{
							if (const auto rc = m_semantics.resolved_calls.find(s->expression.get());
							    rc != m_semantics.resolved_calls.end())
								tail_called_fns.insert(rc->second);
						}
						if (s->kind == Stmt::Kind::Goto || s->kind == Stmt::Kind::Label)
							fi.direct_willreturn = false;
						if (s->kind == Stmt::Kind::Variable && s->array_extent && !s->else_branch)
							fi.direct_willreturn = false;  // Aborting allocation may call @abort.
						if (s->kind == Stmt::Kind::Assignment && s->condition)
						{
							if (const void* lhs_root = CallArgRootSymbol(s->condition.get()))
								fi.mutated_params.insert(lhs_root);
							if (is_mutable_global_root(s->condition.get()))
							{
								fi.direct_writes_mut_global = true;
								fi.direct_no_escape         = false;
							}
						}
						// Kernel-proved termination: `While` and `CFor` with a verified
						// `decreases` measure terminate on every backedge (including `continue`).
						const bool has_proved_decreases =
							s->decreases != nullptr && m_semantics.proof_complete;
						if (s->kind == Stmt::Kind::While && !has_proved_decreases)
							fi.direct_willreturn = false;
						if (s->kind == Stmt::Kind::CFor && !has_proved_decreases
						    && !AnalyzeCountedAscendingCFor(*s, escaped, fi.symbol).has_value())
							fi.direct_willreturn = false;
						scan_expr(scan_expr, s->array_extent.get(), false);
						scan_expr(scan_expr, s->expression.get(), false);
						scan_expr(scan_expr, s->condition.get(), false);
						self(self, s->initializer.get());
						self(self, s->iteration.get());
						self(self, s->then_branch.get());
						self(self, s->else_branch.get());
						for (const auto& c: s->statements)
							self(self, c.get());
						for (const auto& a: s->arms)
							self(self, a.get());
					};
					scan_stmt(scan_stmt, fn_decl.body.get());
					// Also detect trailing tail-call statements in non-inline `void` functions so
					// `preserve_mostcc` never blocks tail-call lowering at real function exits
					// (skip `inline` functions, whose bodies are inlined mid-loop into callers).
					if (!fn_decl.is_inline && fi.symbol->return_type.kind == Type::Kind::Void
					    && fn_decl.body)
					{
						auto mark_void_tail = [&](auto&& self, const Stmt* s) -> void
						{
							if (!s)
								return;
							if (s->kind == Stmt::Kind::Block)
							{
								for (auto it = s->statements.rbegin();
								     it != s->statements.rend();
								     ++it)
								{
									const Stmt* st = it->get();
									if (!st || st->kind == Stmt::Kind::Assert)
										continue;
									self(self, st);
									break;
								}
								return;
							}
							if (s->kind == Stmt::Kind::If)
							{
								self(self, s->then_branch.get());
								self(self, s->else_branch.get());
								return;
							}
							if (s->kind == Stmt::Kind::Expression && s->expression
							    && s->expression->kind == Expr::Kind::Call)
							{
								if (const auto rc =
								        m_semantics.resolved_calls.find(s->expression.get());
								    rc != m_semantics.resolved_calls.end())
									tail_called_fns.insert(rc->second);
							}
						};
						mark_void_tail(mark_void_tail, fn_decl.body.get());
					}
					infos.emplace(fn_decl.name, std::move(fi));
				}

				// Conservatively withhold `willreturn` + `mustprogress` on any call-graph cycle.
				for (auto& [name, fi]: infos)
				{
					if (!fi.direct_willreturn)
						continue;
					std::unordered_set<std::string> visited;
					std::queue<std::string>         work;
					for (const std::string& callee: fi.local_callees)
						if (visited.insert(callee).second)
							work.push(callee);
					bool in_cycle = false;
					while (!work.empty())
					{
						const std::string cur = std::move(work.front());
						work.pop();
						if (cur == name)
						{
							in_cycle = true;
							break;
						}
						const auto it = infos.find(cur);
						if (it == infos.end())
							continue;
						for (const std::string& next: it->second.local_callees)
							if (visited.insert(next).second)
								work.push(next);
					}
					if (in_cycle)
						fi.direct_willreturn = false;
				}

				// Monotone fixed-point propagation over local callees.
				std::unordered_map<std::string, bool> is_nounwind;
				std::unordered_map<std::string, bool> is_willreturn;
				std::unordered_map<std::string, bool> is_no_escape;
				std::unordered_map<std::string, bool> writes_mut_global;
				std::unordered_map<std::string, bool> touches_mut_global;
				std::unordered_map<std::string, bool> reaches_unsafe;
				for (const auto& [name, fi]: infos)
				{
					is_nounwind[name]        = fi.direct_nounwind;
					is_willreturn[name]      = fi.direct_willreturn;
					is_no_escape[name]       = fi.direct_no_escape;
					writes_mut_global[name]  = fi.direct_writes_mut_global;
					touches_mut_global[name] =
						fi.direct_writes_mut_global || fi.direct_reads_mut_global;
					reaches_unsafe[name]     = fi.has_unsafe;
				}
				bool changed = true;
				while (changed)
				{
					changed = false;
					for (const auto& [name, fi]: infos)
					{
						for (const std::string& callee: fi.local_callees)
						{
							const auto cit = infos.find(callee);
							if (cit == infos.end())
							{
								if (is_nounwind[name])
								{
									is_nounwind[name] = false;
									changed           = true;
								}
								if (is_willreturn[name])
								{
									is_willreturn[name] = false;
									changed             = true;
								}
								if (is_no_escape[name])
								{
									is_no_escape[name] = false;
									changed            = true;
								}
								if (!writes_mut_global[name])
								{
									writes_mut_global[name] = true;
									changed                 = true;
								}
								if (!touches_mut_global[name])
								{
									touches_mut_global[name] = true;
									changed                  = true;
								}
								if (!reaches_unsafe[name])
								{
									reaches_unsafe[name] = true;
									changed              = true;
								}
								continue;
							}
							if (is_nounwind[name] && !is_nounwind[callee])
							{
								is_nounwind[name] = false;
								changed           = true;
							}
							if (is_willreturn[name] && !is_willreturn[callee])
							{
								is_willreturn[name] = false;
								changed             = true;
							}
							if (is_no_escape[name] && !is_no_escape[callee])
							{
								is_no_escape[name] = false;
								changed            = true;
							}
							if (!writes_mut_global[name] && writes_mut_global[callee])
							{
								writes_mut_global[name] = true;
								changed                 = true;
							}
							if (!touches_mut_global[name] && touches_mut_global[callee])
							{
								touches_mut_global[name] = true;
								changed                  = true;
							}
							if (!reaches_unsafe[name] && reaches_unsafe[callee])
							{
								reaches_unsafe[name] = true;
								changed              = true;
							}
						}
					}
				}

				// Full-signature pointee-reachability check for sound `out` `noalias`,
				// whole-module internal `noalias` propagation, and `captures(none)`.
				auto param_pointee_has_nested_view = [&](const ParameterSymbol& p) -> bool
				{
					if (!p.out && p.type.kind == Type::Kind::Slice)
						return !p.type.element || TypeContainsPointerOrSlice(*p.type.element);
					return TypeContainsPointerOrSlice(p.type);
				};
				auto fn_has_nested_view_param = [&](const FnInfo& fi) -> bool
				{
					for (const ParameterSymbol& p: fi.symbol->parameters)
						if (param_pointee_has_nested_view(p))
							return true;
					return false;
				};
				auto fn_allows_out_noalias = [&](const std::string& name, const FnInfo& fi) -> bool
				{
					if (fi.symbol->is_unsafe || reaches_unsafe[name] || touches_mut_global[name])
						return false;
					if (fn_has_nested_view_param(fi))
						return false;
					// On unchecked `export c`/`export c++` functions, `EmitFunction` explicitly
					// permits foreign callers to alias `const Struct*` with mutable params (and
					// copies `const Struct*` on entry), so skip `out` `noalias` there if any
					// `const Struct*` param exists.
					for (const ParameterSymbol& p: fi.symbol->parameters)
					{
						if (fi.symbol->export_linkage != ExportLinkage::None
						    && PassStructByConstPointer(*fi.symbol, p))
							return false;
					}
					return true;
				};

				// Track proved `noalias` parameter sets per function (`param_index` in `symbol.parameters`).
				std::unordered_map<std::string, std::vector<bool>> param_noalias;
				for (const auto& [name, fi]: infos)
				{
					const std::size_t n = fi.symbol->parameters.size();
					std::vector<bool> na(n, false);
					const bool        out_ok = fn_allows_out_noalias(name, fi);
					// Every parameter (including non-const by-value structs/unions) must
					// have flat pointee types; otherwise a by-value struct carrying a slice
					// or pointer view could alias another memory parameter.
					const bool        is_internal_safe =
						!fi.symbol->is_imported && !fi.symbol->is_pub
						&& fi.symbol->export_linkage == ExportLinkage::None
						&& !fi.decl->is_extern && name != "main"
						&& address_taken_fns.count(name) == 0 && !fi.symbol->is_unsafe
						&& !reaches_unsafe[name] && !touches_mut_global[name]
						&& !fn_has_nested_view_param(fi);
					for (std::size_t i = 0; i < n; ++i)
					{
						const ParameterSymbol& p = fi.symbol->parameters[i];
						const bool             is_mem =
							p.out || PassParamByPointer(*fi.symbol, p)
							|| p.type.kind == Type::Kind::Slice;
						if (!is_mem)
							continue;
						if (p.noalias)
							na[i] = true;
						else if (p.out && out_ok)
							na[i] = true;
						else if (is_internal_safe)
							na[i] = true;  // Optimistic start for greatest fixed point.
					}
					param_noalias.emplace(name, std::move(na));
				}

				// Count call sites per internal function; functions with 0 call sites stay false.
				std::unordered_map<std::string, std::size_t> internal_call_count;
				for (const InternalCallSite& cs: internal_call_sites)
					++internal_call_count[cs.callee];

				// Greatest fixed point: strip propagated `noalias` on any internal param if
				// any call site fails to prove disjointness against any conflicting memory arg.
				struct ArgOrigin
				{
					enum class Kind
					{
						Unknown,
						UnescapedLocal,
						CallerParam,
						ConstGlobal,
					};
					Kind        kind        = Kind::Unknown;
					const void* local_sym   = nullptr;
					std::size_t param_index = 0;
					std::string global_name;
				};
				auto classify_arg_origin = [&](const FnInfo&          caller_fi,
				                               const Expr*            arg_expr,
				                               const ParameterSymbol& callee_param) -> ArgOrigin
				{
					if (!arg_expr || param_pointee_has_nested_view(callee_param))
						return {};
					// Unwrap subslice (`s[a..b]`) / member / array index if no pointer deref.
					const Expr* cur = arg_expr;
					while (cur)
					{
						if (cur->kind == Expr::Kind::Unary && cur->text == "*")
							return {};
						if (cur->kind == Expr::Kind::Index && cur->first)
						{
							const ExpressionInfo* bi = m_semantics.Get(cur->first.get());
							if (!bi
							    || (bi->type.kind != Type::Kind::Array
							        && bi->type.kind != Type::Kind::Slice))
								return {};
							cur = cur->first.get();
							continue;
						}
						if (cur->kind == Expr::Kind::Member && cur->first)
						{
							const ExpressionInfo* bi = m_semantics.Get(cur->first.get());
							if (!bi || bi->type.kind != Type::Kind::Struct)
								return {};
							cur = cur->first.get();
							continue;
						}
						break;
					}
					if (!cur || cur->kind != Expr::Kind::Name)
						return {};
					const ExpressionInfo* ei = m_semantics.Get(cur);
					if (!ei || !ei->symbol)
						return {};
					// Check caller formal parameters first (must not have been rebound/mutated/escaped).
					for (std::size_t pi = 0; pi < caller_fi.symbol->parameters.size(); ++pi)
					{
						const ParameterSymbol& cp = caller_fi.symbol->parameters[pi];
						if (cp.symbol == ei->symbol)
						{
							if (param_pointee_has_nested_view(cp)
							    || (cp.type.kind == Type::Kind::Slice
							        && (caller_fi.mutated_params.count(cp.symbol) != 0
							            || caller_fi.escaped.count(cp.symbol) != 0)))
								return {};
							return ArgOrigin{ArgOrigin::Kind::CallerParam, nullptr, pi, {}};
						}
					}
					// Unescaped local stack object in caller (must own its backing storage —
					// never a local `Slice`/`Pointer` view whose pointee aliases another buffer).
					if (caller_fi.local_vars.count(ei->symbol) != 0
					    && caller_fi.escaped.count(ei->symbol) == 0
					    && !TypeContainsPointerOrSlice(ei->type))
						return ArgOrigin{ArgOrigin::Kind::UnescapedLocal, ei->symbol, 0, {}};
					// Immutable `const` global with flat storage.
					if (const auto rg = m_semantics.resolved_globals.find(cur);
					    rg != m_semantics.resolved_globals.end())
					{
						const auto git = m_semantics.globals.find(rg->second);
						if (git != m_semantics.globals.end()
						    && m_const_globals.count(rg->second) != 0
						    && !TypeContainsPointerOrSlice(git->second.type))
							return ArgOrigin{ArgOrigin::Kind::ConstGlobal, nullptr, 0, rg->second};
					}
					if (const auto git = m_semantics.globals.find(cur->text);
					    git != m_semantics.globals.end() && git->second.symbol == ei->symbol
					    && m_const_globals.count(cur->text) != 0
					    && !TypeContainsPointerOrSlice(git->second.type))
						return ArgOrigin{ArgOrigin::Kind::ConstGlobal, nullptr, 0, cur->text};
					return {};
				};

				auto origins_disjoint = [&](const ArgOrigin& a,
				                            const ArgOrigin& b,
				                            const std::string& caller_name) -> bool
				{
					if (a.kind == ArgOrigin::Kind::Unknown || b.kind == ArgOrigin::Kind::Unknown)
						return false;
					if (a.kind == ArgOrigin::Kind::UnescapedLocal
					    && b.kind == ArgOrigin::Kind::UnescapedLocal)
						return a.local_sym != b.local_sym;
					if (a.kind == ArgOrigin::Kind::UnescapedLocal
					    || b.kind == ArgOrigin::Kind::UnescapedLocal)
						return true;  // Unescaped local cannot alias caller param or global.
					if (a.kind == ArgOrigin::Kind::ConstGlobal
					    && b.kind == ArgOrigin::Kind::ConstGlobal)
						return a.global_name != b.global_name;
					if (a.kind == ArgOrigin::Kind::ConstGlobal
					    || b.kind == ArgOrigin::Kind::ConstGlobal)
						return true;  // Immutable global cannot overlap any mutable param.
					// Both CallerParam: disjoint iff different params AND at least one is noalias.
					if (a.param_index == b.param_index)
						return false;
					const auto it = param_noalias.find(caller_name);
					if (it == param_noalias.end())
						return false;
					return (a.param_index < it->second.size() && it->second[a.param_index])
					    || (b.param_index < it->second.size() && it->second[b.param_index]);
				};

				// Strip internal functions that have 0 call sites (except explicit `p.noalias`/`out_ok`).
				for (const auto& [name, fi]: infos)
				{
					const bool is_internal_cand =
						!fi.symbol->is_imported && !fi.symbol->is_pub
						&& fi.symbol->export_linkage == ExportLinkage::None
						&& !fi.decl->is_extern && name != "main";
					if (!is_internal_cand || internal_call_count[name] > 0)
						continue;
					const bool out_ok = fn_allows_out_noalias(name, fi);
					auto&      na     = param_noalias[name];
					for (std::size_t i = 0; i < fi.symbol->parameters.size(); ++i)
					{
						const ParameterSymbol& p = fi.symbol->parameters[i];
						if (!p.noalias && !(p.out && out_ok))
							na[i] = false;
					}
				}

				bool na_changed = true;
				while (na_changed)
				{
					na_changed = false;
					for (const InternalCallSite& cs: internal_call_sites)
					{
						const auto callee_it = infos.find(cs.callee);
						if (callee_it == infos.end())
							continue;
						const FnInfo&     callee_fi = callee_it->second;
						auto&             callee_na = param_noalias[cs.callee];
						const std::size_t n         = callee_fi.symbol->parameters.size();
						const bool        out_ok    = fn_allows_out_noalias(cs.callee, callee_fi);
						const auto        caller_it = infos.find(cs.caller);
						// Fail-closed: strip all propagated `noalias` if a call site cannot be analyzed.
						if (caller_it == infos.end() || !cs.call_expr
						    || cs.call_expr->arguments.size() != n)
						{
							for (std::size_t i = 0; i < n; ++i)
							{
								const ParameterSymbol& pi = callee_fi.symbol->parameters[i];
								if (callee_na[i] && !pi.noalias && !(pi.out && out_ok))
								{
									callee_na[i] = false;
									na_changed   = true;
								}
							}
							continue;
						}
						const FnInfo&          caller_fi = caller_it->second;
						std::vector<ArgOrigin> origins(n);
						std::vector<bool>      is_mem(n, false);
						std::vector<bool>      is_mut(n, false);
						for (std::size_t i = 0; i < n; ++i)
						{
							const ParameterSymbol& p = callee_fi.symbol->parameters[i];
							is_mem[i] = p.out || PassParamByPointer(*callee_fi.symbol, p)
							         || p.type.kind == Type::Kind::Slice;
							if (!is_mem[i])
								continue;
							is_mut[i] = p.out
							         || (p.type.kind == Type::Kind::Slice && !p.type.is_const);
							origins[i] = classify_arg_origin(
								caller_fi, cs.call_expr->arguments[i].get(), p
							);
						}
						for (std::size_t i = 0; i < n; ++i)
						{
							if (!callee_na[i])
								continue;
							const ParameterSymbol& pi = callee_fi.symbol->parameters[i];
							if (pi.noalias || (pi.out && out_ok))
								continue;  // Statically guaranteed by language rules.
							bool ok = true;
							for (std::size_t j = 0; j < n; ++j)
							{
								if (i == j || !is_mem[j])
									continue;
								// LLVM LangRef `noalias`: conflict exists only when at least one
								// side can modify memory during the call.
								if (!is_mut[i] && !is_mut[j])
									continue;
								if (!origins_disjoint(origins[i], origins[j], cs.caller))
								{
									ok = false;
									break;
								}
							}
							if (!ok)
							{
								callee_na[i] = false;
								na_changed   = true;
							}
						}
					}
				}

				const bool allow_preserve_most =
					!m_options.has_max_stack_budget && TargetSupportsPreserveMost();
				constexpr unsigned kPreserveMostCallConv = 14;  // LLVMPreserveMostCallConv

				for (const auto& [name, fi]: infos)
				{
					// Conservatively treat any transitive reference to a mutable global
					// (including `out g.f`, mutable slice `g.buf`, and store builtins) as a
					// potential mutable-global write for call-site `const Struct` snapshots.
					if (touches_mut_global[name])
						m_fn_writes_mutable_global.insert(name);
					if (is_nounwind[name])
						AddAttribute(fi.fn, LLVMAttributeFunctionIndex, "nounwind");
					if (is_willreturn[name])
					{
						AddAttribute(fi.fn, LLVMAttributeFunctionIndex, "willreturn");
						AddAttribute(fi.fn, LLVMAttributeFunctionIndex, "mustprogress");
					}
					{
						const auto& na             = param_noalias[name];
						const bool  flat_no_escape = is_no_escape[name] && !fn_has_nested_view_param(fi);
						unsigned    llvm_index     = ReturnBySretPointer(*fi.symbol) ? 1u : 0u;
						for (std::size_t i = 0; i < fi.symbol->parameters.size(); ++i)
						{
							const ParameterSymbol& p = fi.symbol->parameters[i];
							if (i < na.size() && na[i])
								AddAttribute(fi.fn, llvm_index + 1, "noalias");
							if (flat_no_escape
							    && (p.out || PassParamByPointer(*fi.symbol, p)
							        || p.type.kind == Type::Kind::Slice))
								AddCapturesNoneAttribute(fi.fn, llvm_index + 1);
							llvm_index +=
								(p.type.kind == Type::Kind::Slice && !p.out) ? 2u : 1u;
						}
					}
					if (allow_preserve_most && address_taken_fns.count(name) == 0
					    && tail_called_fns.count(name) == 0
					    && FunctionEligibleForPreserveMost(*fi.symbol))
					{
						bool features_match = true;
						if (const auto cf_it = caller_feature_sets.find(name);
						    cf_it != caller_feature_sets.end())
						{
							for (const auto& cf: cf_it->second)
								if (cf != fi.canonical_features)
								{
									features_match = false;
									break;
								}
						}
						if (features_match)
							LLVM().LLVMSetFunctionCallConv(fi.fn, kPreserveMostCallConv);
					}
				}
				// Mark extern/imported functions conservatively as writing mutable globals.
				for (const auto& [name, sym]: m_semantics.functions)
					if (sym.is_extern || sym.is_imported)
						m_fn_writes_mutable_global.insert(name);
			}

			// Unsinks constant-step loop induction updates that SimplifyCFG's common-instruction
			// sinking merged into a latch `add %iv, phi(C_1, C_2, ...)` across >=3 arms (such as
			// multi-branch decoders and state machines). Moving the constant adds back into the
			// predecessors restores dedicated immediate increments (e.g. `incq` on unit-step hot
			// paths) and preserves loop-top alignment in MachineBlockPlacement.
			void UnsinkConstantStepLoopUpdates()
			{
				for (LLVMValueRef fn = LLVM().LLVMGetFirstFunction(m_module.get()); fn != nullptr;
				     fn              = LLVM().LLVMGetNextFunction(fn))
				{
					LLVMBasicBlockRef entry = LLVM().LLVMGetFirstBasicBlock(fn);
					if (!entry)
						continue;

					// Precompute reachable blocks from entry once per function.
					std::unordered_set<LLVMBasicBlockRef> reachable;
					{
						std::queue<LLVMBasicBlockRef> q;
						reachable.insert(entry);
						q.push(entry);
						while (!q.empty())
						{
							LLVMBasicBlockRef cur  = q.front();
							q.pop();
							LLVMValueRef      term = LLVM().LLVMGetBasicBlockTerminator(cur);
							if (!term)
								continue;
							const unsigned ns = LLVM().LLVMGetNumSuccessors(term);
							for (unsigned si = 0; si < ns; ++si)
							{
								LLVMBasicBlockRef succ = LLVM().LLVMGetSuccessor(term, si);
								if (succ && reachable.insert(succ).second)
									q.push(succ);
							}
						}
					}

					auto dominates = [&](LLVMBasicBlockRef dom, LLVMBasicBlockRef target) -> bool
					{
						if (dom == target)
							return true;
						if (reachable.count(target) == 0)
							return false;
						if (dom == entry)
							return true;
						std::unordered_set<LLVMBasicBlockRef> visited;
						std::queue<LLVMBasicBlockRef>         q;
						visited.insert(entry);
						q.push(entry);
						while (!q.empty())
						{
							LLVMBasicBlockRef cur = q.front();
							q.pop();
							if (cur == target)
								return false;  // Reached target without passing through dom.
							LLVMValueRef term = LLVM().LLVMGetBasicBlockTerminator(cur);
							if (!term)
								continue;
							const unsigned ns = LLVM().LLVMGetNumSuccessors(term);
							for (unsigned si = 0; si < ns; ++si)
							{
								LLVMBasicBlockRef succ = LLVM().LLVMGetSuccessor(term, si);
								if (!succ || succ == dom)
									continue;
								if (visited.insert(succ).second)
									q.push(succ);
							}
						}
						return true;
					};

					struct Candidate
					{
						LLVMValueRef      step_phi = nullptr;
						LLVMValueRef      add_inst = nullptr;
						LLVMValueRef      base_phi = nullptr;
						LLVMBasicBlockRef latch_bb = nullptr;
					};
					std::vector<Candidate> candidates;

					for (LLVMBasicBlockRef bb = entry; bb != nullptr;
					     bb                   = LLVM().LLVMGetNextBasicBlock(bb))
					{
						for (LLVMValueRef inst = LLVM().LLVMGetFirstInstruction(bb);
						     inst != nullptr && LLVM().LLVMIsAPHINode(inst) != nullptr;
						     inst              = LLVM().LLVMGetNextInstruction(inst))
						{
							LLVMTypeRef ty = LLVM().LLVMTypeOf(inst);
							if (!ty || LLVM().LLVMGetTypeKind(ty) != LLVMIntegerTypeKind)
								continue;
							const unsigned n_in = LLVM().LLVMCountIncoming(inst);
							if (n_in < 3)
								continue;
							// Must have exactly one user, an `add` in the same basic block.
							LLVMUseRef first_use = LLVM().LLVMGetFirstUse(inst);
							if (!first_use || LLVM().LLVMGetNextUse(first_use) != nullptr)
								continue;
							LLVMValueRef user = LLVM().LLVMGetUser(first_use);
							if (!user || LLVM().LLVMIsAInstruction(user) == nullptr
							    || LLVM().LLVMGetInstructionOpcode(user) != LLVMAdd
							    || LLVM().LLVMGetInstructionParent(user) != bb
							    || LLVM().LLVMGetNumOperands(user) != 2)
								continue;
							LLVMValueRef op0 = LLVM().LLVMGetOperand(user, 0);
							LLVMValueRef op1 = LLVM().LLVMGetOperand(user, 1);
							if ((op0 == inst) == (op1 == inst))
								continue;
							LLVMValueRef base = (op0 == inst) ? op1 : op0;
							if (!base || LLVM().LLVMIsAPHINode(base) == nullptr)
								continue;
							LLVMBasicBlockRef header_bb = LLVM().LLVMGetInstructionParent(base);
							if (!header_bb || header_bb == bb)
								continue;

							// Verify `base` is a loop induction PHI receiving `user` from `bb`.
							bool is_iv_backedge = false;
							const unsigned base_in = LLVM().LLVMCountIncoming(base);
							for (unsigned bi = 0; bi < base_in; ++bi)
							{
								if (LLVM().LLVMGetIncomingBlock(base, bi) == bb
								    && LLVM().LLVMGetIncomingValue(base, bi) == user)
								{
									is_iv_backedge = true;
									break;
								}
							}
							if (!is_iv_backedge)
								continue;

							// All incoming values must be ConstantInt, with >=2 distinct values,
							// and every predecessor must be dominated by `header_bb` and end in
							// a plain `br` or `switch` terminator.
							bool                                               ok = true;
							LLVMValueRef                                       first_val = nullptr;
							bool                                               has_diff  = false;
							std::unordered_map<LLVMBasicBlockRef, LLVMValueRef> pred_vals;
							for (unsigned i = 0; i < n_in; ++i)
							{
								LLVMValueRef      val  = LLVM().LLVMGetIncomingValue(inst, i);
								LLVMBasicBlockRef pred = LLVM().LLVMGetIncomingBlock(inst, i);
								if (!val || !pred || LLVM().LLVMIsAConstantInt(val) == nullptr)
								{
									ok = false;
									break;
								}
								if (!first_val)
									first_val = val;
								else if (val != first_val)
									has_diff = true;
								if (const auto pit = pred_vals.find(pred); pit != pred_vals.end())
								{
									if (pit->second != val)
									{
										ok = false;
										break;
									}
									continue;
								}
								if (!dominates(header_bb, pred))
								{
									ok = false;
									break;
								}
								LLVMValueRef term = LLVM().LLVMGetBasicBlockTerminator(pred);
								if (!term)
								{
									ok = false;
									break;
								}
								const LLVMOpcode top = LLVM().LLVMGetInstructionOpcode(term);
#if defined(LLVM_VERSION_MAJOR) && LLVM_VERSION_MAJOR >= 23
								if (top != LLVMUncondBr && top != LLVMCondBr && top != LLVMSwitch)
#else
								if (top != LLVMBr && top != LLVMSwitch)
#endif
								{
									ok = false;
									break;
								}
								pred_vals.emplace(pred, val);
							}
							if (ok && has_diff)
								candidates.push_back(Candidate{inst, user, base, bb});
						}
					}

					for (const Candidate& cand: candidates)
					{
						const unsigned n_in = LLVM().LLVMCountIncoming(cand.step_phi);
						LLVMTypeRef    ty   = LLVM().LLVMTypeOf(cand.add_inst);
						const LLVMBool nuw  = LLVM().LLVMGetNUW(cand.add_inst);
						const LLVMBool nsw  = LLVM().LLVMGetNSW(cand.add_inst);

						std::unordered_map<LLVMBasicBlockRef, LLVMValueRef> pred_incs;
						std::vector<LLVMValueRef>                           new_vals;
						std::vector<LLVMBasicBlockRef>                      new_bbs;
						new_vals.reserve(n_in);
						new_bbs.reserve(n_in);

						for (unsigned i = 0; i < n_in; ++i)
						{
							LLVMValueRef      cval = LLVM().LLVMGetIncomingValue(cand.step_phi, i);
							LLVMBasicBlockRef pred = LLVM().LLVMGetIncomingBlock(cand.step_phi, i);
							LLVMValueRef      inc  = nullptr;
							if (const auto it = pred_incs.find(pred); it != pred_incs.end())
							{
								inc = it->second;
							}
							else
							{
								if (LLVM().LLVMIsNull(cval))
								{
									inc = cand.base_phi;
								}
								else
								{
									LLVMValueRef term = LLVM().LLVMGetBasicBlockTerminator(pred);
									LLVM().LLVMPositionBuilderBefore(m_builder.get(), term);
									inc = LLVM().LLVMBuildAdd(
										m_builder.get(),
										cand.base_phi,
										cval,
										"step.inc"
									);
									if (LLVM().LLVMIsAInstruction(inc))
									{
										if (nuw)
											LLVM().LLVMSetNUW(inc, 1);
										if (nsw)
											LLVM().LLVMSetNSW(inc, 1);
									}
								}
								pred_incs.emplace(pred, inc);
							}
							new_vals.push_back(inc);
							new_bbs.push_back(pred);
						}

						LLVM().LLVMPositionBuilderBefore(m_builder.get(), cand.step_phi);
						LLVMValueRef new_phi =
							LLVM().LLVMBuildPhi(m_builder.get(), ty, "iv.next");
						LLVM().LLVMAddIncoming(
							new_phi,
							new_vals.data(),
							new_bbs.data(),
							n_in
						);
						LLVM().LLVMReplaceAllUsesWith(cand.add_inst, new_phi);
						LLVM().LLVMInstructionEraseFromParent(cand.add_inst);
						LLVM().LLVMInstructionEraseFromParent(cand.step_phi);
					}
				}
			}

			void EmitFunctions()
			{
				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function
					    || declaration->function->is_extern || declaration->function->is_spec
					    || declaration->function->is_lemma)
						continue;
					EmitFunction(*declaration->function);
				}
			}

			void EmitCheckedExportWrappers()
			{
				// Status codes matching `rhenium_checked_status_t` in `ForeignABI.cpp`.
				constexpr std::uint64_t kStatusOk           = 0;
				constexpr std::uint64_t kStatusNullPointer  = 1;
				constexpr std::uint64_t kStatusOverlap      = 2;
				constexpr std::uint64_t kStatusPrecondition = 3;
				constexpr std::uint64_t kStatusRefinement   = 4;
				constexpr std::uint64_t kStatusSizeOverflow = 5;
				constexpr std::uint64_t kStatusMisaligned   = 6;

				LLVMTypeRef i1_ty  = LLVM().LLVMInt1TypeInContext(m_context.get());
				LLVMTypeRef i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
				LLVMTypeRef i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVMTypeRef i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef ptr_ty = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
				const unsigned ptr_bits =
					LLVM().LLVMPointerSize(m_target_data.get()) * 8u;
				LLVMTypeRef ptr_int_ty =
					LLVM().LLVMIntTypeInContext(m_context.get(), ptr_bits > 0 ? ptr_bits : 64u);

				for (const auto& declaration: m_ast.declarations)
				{
					if (declaration->kind != Decl::Kind::Function || !declaration->function
					    || declaration->function->is_extern || declaration->function->is_spec
					    || declaration->function->is_lemma
					    || declaration->function->export_linkage != ExportLinkage::C)
						continue;
					const FunctionDecl& function = *declaration->function;
					const auto          sym_it   = m_semantics.functions.find(function.name);
					if (sym_it == m_semantics.functions.end())
						continue;
					const FunctionSymbol& symbol = sym_it->second;
					const auto            fn_it  = m_functions.find(function.name);
					const auto            ft_it  = m_function_types.find(function.name);
					if (fn_it == m_functions.end() || ft_it == m_function_types.end())
						continue;

					// Fail closed if `export c` requires target features not enabled in baseline.
					for (const std::string& feat: function.target_features)
					{
						if (!BaselineTargetHasFeature(feat))
						{
							AddError(
								function.span,
								"cannot emit `--checked-exports` wrapper for `" + function.name
									+ "` requiring non-baseline target_feature `" + feat + "`",
								"compile with matching `--mcpu`/`--mattr` or dispatch internally via `cpu_has`"
							);
							break;
						}
					}
					if (HasErrors(m_diagnostics))
						continue;

					const std::string wrapper_name = symbol.link_name + "_checked";
					if (LLVM().LLVMGetNamedGlobal(m_module.get(), wrapper_name.c_str()) != nullptr
					    || LLVM().LLVMGetNamedFunction(m_module.get(), wrapper_name.c_str())
					           != nullptr)
					{
						AddError(
							function.span,
							"checked export wrapper symbol `" + wrapper_name
								+ "` collides with an existing declaration"
						);
						continue;
					}

					const bool has_ret = symbol.return_type.kind != Type::Kind::Void;
					std::vector<LLVMTypeRef> wrapper_param_tys;
					for (const ParameterSymbol& parameter: symbol.parameters)
					{
						if (parameter.out || PassStructByConstPointer(symbol, parameter))
							wrapper_param_tys.push_back(ptr_ty);
						else if (parameter.type.kind == Type::Kind::Slice)
						{
							wrapper_param_tys.push_back(ptr_ty);
							wrapper_param_tys.push_back(i64_ty);
						}
						else
							wrapper_param_tys.push_back(LowerType(parameter.type));
					}
					if (has_ret)
						wrapper_param_tys.push_back(ptr_ty);

					LLVMTypeRef wrapper_fn_ty = LLVM().LLVMFunctionType(
						i32_ty,
						wrapper_param_tys.data(),
						static_cast<unsigned>(wrapper_param_tys.size()),
						false
					);
					LLVMValueRef wrapper_fn = LLVM().LLVMAddFunction(
						m_module.get(), wrapper_name.c_str(), wrapper_fn_ty
					);
					if (const char* ret_ext = ExtensionAttribute(Type::Integer(32, true, "i32")))
						AddAttribute(wrapper_fn, LLVMAttributeReturnIndex, ret_ext);
					if (IsX86Target() && IsBareMetalTarget())
						AddAttribute(wrapper_fn, LLVMAttributeFunctionIndex, "noredzone");
					// CRITICAL SOUNDNESS INVARIANT: NEVER add `noalias`, `nonnull`, `readonly`,
					// or `dereferenceable` attributes to `<sym>_checked` parameters! Hostile C
					// callers may pass NULL or overlapping buffers and MUST be rejected safely.
					// Preserve only C-ABI scalar signext/zeroext attributes.
					{
						unsigned idx = 0;
						for (const ParameterSymbol& parameter: symbol.parameters)
						{
							LLVMValueRef arg = LLVM().LLVMGetParam(wrapper_fn, idx);
							LLVM().LLVMSetValueName2(
								arg, parameter.name.c_str(), parameter.name.size()
							);
							if (!parameter.out && !PassStructByConstPointer(symbol, parameter)
							    && parameter.type.kind != Type::Kind::Slice)
								if (const char* ext = ExtensionAttribute(parameter.type))
									AddAttribute(wrapper_fn, idx + 1, ext);
							++idx;
							if (!parameter.out && parameter.type.kind == Type::Kind::Slice)
							{
								LLVMValueRef      len_arg  = LLVM().LLVMGetParam(wrapper_fn, idx);
								const std::string len_name = parameter.name + ".len";
								LLVM().LLVMSetValueName2(
									len_arg, len_name.c_str(), len_name.size()
								);
								++idx;
							}
						}
						if (has_ret)
						{
							LLVMValueRef out_arg = LLVM().LLVMGetParam(wrapper_fn, idx);
							LLVM().LLVMSetValueName2(out_arg, "out_result", 10);
						}
					}
					if (!m_resolved_cpu.empty() && m_resolved_cpu != "generic")
					{
						LLVM().LLVMAddTargetDependentFunctionAttr(
							wrapper_fn, "target-cpu", m_resolved_cpu.c_str()
						);
						const bool is_abstract_x86_level =
							m_resolved_cpu == "x86-64" || m_resolved_cpu == "x86-64-v2"
							|| m_resolved_cpu == "x86-64-v3" || m_resolved_cpu == "x86-64-v4";
						LLVM().LLVMAddTargetDependentFunctionAttr(
							wrapper_fn,
							"tune-cpu",
							is_abstract_x86_level ? "generic" : m_resolved_cpu.c_str()
						);
					}
					if (!m_resolved_features.empty())
						LLVM().LLVMAddTargetDependentFunctionAttr(
							wrapper_fn, "target-features", m_resolved_features.c_str()
						);

					LLVM().LLVMSetCurrentDebugLocation2(m_builder.get(), nullptr);

					LLVMBasicBlockRef entry_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "entry"
					);
					LLVMBasicBlockRef fail_null_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "fail.null"
					);
					LLVMBasicBlockRef fail_overlap_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "fail.overlap"
					);
					LLVMBasicBlockRef fail_precond_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "fail.precond"
					);
					LLVMBasicBlockRef fail_refine_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "fail.refine"
					);
					LLVMBasicBlockRef fail_overflow_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "fail.overflow"
					);
					LLVMBasicBlockRef fail_misaligned_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "fail.misaligned"
					);

					auto populate_fail = [&](LLVMBasicBlockRef bb, std::uint64_t code)
					{
						LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), bb);
						LLVM().LLVMBuildRet(
							m_builder.get(), LLVM().LLVMConstInt(i32_ty, code, false)
						);
					};
					populate_fail(fail_null_bb, kStatusNullPointer);
					populate_fail(fail_overlap_bb, kStatusOverlap);
					populate_fail(fail_precond_bb, kStatusPrecondition);
					populate_fail(fail_refine_bb, kStatusRefinement);
					populate_fail(fail_overflow_bb, kStatusSizeOverflow);
					populate_fail(fail_misaligned_bb, kStatusMisaligned);

					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), entry_bb);

					auto create_wrapper_entry_alloca = [&](LLVMTypeRef ll_ty, const char* name)
						-> LLVMValueRef
					{
						BuilderPtr ab(LLVM().LLVMCreateBuilderInContext(m_context.get()));
						if (LLVMValueRef first = LLVM().LLVMGetFirstInstruction(entry_bb))
							LLVM().LLVMPositionBuilderBefore(ab.get(), first);
						else
							LLVM().LLVMPositionBuilderAtEnd(ab.get(), entry_bb);
						return LLVM().LLVMBuildAlloca(ab.get(), ll_ty, name);
					};

					auto checked_type_align = [&](const Type& ty) -> std::uint64_t
					{
						if (ty.kind == Type::Kind::Void)
							return 1;
						const std::uint64_t llvm_al = LLVM().LLVMABIAlignmentOfType(
							m_target_data.get(), LowerType(ty)
						);
						const std::uint64_t sem_al =
							static_cast<std::uint64_t>(TypeABIAlignment(ty));
						return std::max<std::uint64_t>({1, llvm_al, sem_al});
					};

					auto guard_cond = [&](LLVMValueRef      ok_cond,
					                      LLVMBasicBlockRef fail_bb,
					                      const char*       next_name)
					{
						LLVMBasicBlockRef next_bb = LLVM().LLVMAppendBasicBlockInContext(
							m_context.get(), wrapper_fn, next_name
						);
						LLVMValueRef br =
							LLVM().LLVMBuildCondBr(m_builder.get(), ok_cond, next_bb, fail_bb);
						AttachBranchWeights(br, kBranchWeightHot, kBranchWeightCold);
						LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), next_bb);
					};

					struct CheckedParamVal
					{
						const ParameterSymbol* sym = nullptr;
						LLVMValueRef           val = nullptr;
						LLVMValueRef           ptr = nullptr;
						LLVMValueRef           len = nullptr;
					};
					std::vector<CheckedParamVal>                     checked_params;
					std::unordered_map<std::string, CheckedParamVal> param_by_name;
					std::vector<LLVMValueRef>                        kernel_args;
					{
						unsigned idx = 0;
						for (const ParameterSymbol& parameter: symbol.parameters)
						{
							CheckedParamVal cp;
							cp.sym = &parameter;
							if (parameter.out || PassStructByConstPointer(symbol, parameter))
							{
								cp.ptr = LLVM().LLVMGetParam(wrapper_fn, idx++);
								kernel_args.push_back(cp.ptr);
							}
							else if (parameter.type.kind == Type::Kind::Slice)
							{
								cp.ptr = LLVM().LLVMGetParam(wrapper_fn, idx++);
								cp.len = LLVM().LLVMGetParam(wrapper_fn, idx++);
								kernel_args.push_back(cp.ptr);
								kernel_args.push_back(cp.len);
							}
							else
							{
								cp.val = LLVM().LLVMGetParam(wrapper_fn, idx++);
								kernel_args.push_back(cp.val);
							}
							checked_params.push_back(cp);
							param_by_name.emplace(parameter.name, cp);
						}
					}
					LLVMValueRef out_result_ptr =
						has_ret ? LLVM().LLVMGetParam(
									  wrapper_fn, static_cast<unsigned>(kernel_args.size())
								  )
						        : nullptr;

					struct CheckedRegion
					{
						LLVMValueRef start      = nullptr;
						LLVMValueRef end        = nullptr;
						LLVMValueRef nonempty   = nullptr;
						bool         is_mutable = false;
						bool         is_noalias = false;
					};
					std::vector<CheckedRegion> regions;
					LLVMValueRef               null_ptr = LLVM().LLVMConstNull(ptr_ty);
					LLVMValueRef               zero_i64 = LLVM().LLVMConstInt(i64_ty, 0, false);
					LLVMValueRef               max_i63  = LLVM().LLVMConstInt(
                        i64_ty, static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()),
                        false
                    );

					auto emit_uadd_ov_i64 = [&](LLVMValueRef a, LLVMValueRef b,
					                            const char* name)
						-> std::pair<LLVMValueRef, LLVMValueRef>
					{
						LLVMTypeRef flds[2] = {ptr_int_ty, i1_ty};
						LLVMTypeRef ov_ty =
							LLVM().LLVMStructTypeInContext(m_context.get(), flds, 2, 0);
						const std::string iname =
							"llvm.uadd.with.overflow.i" + std::to_string(ptr_bits > 0 ? ptr_bits : 64u);
						LLVMValueRef res = EmitIntrinsicCall(
							iname, ov_ty, {ptr_int_ty, ptr_int_ty}, {a, b}, name
						);
						return {
							LLVM().LLVMBuildExtractValue(m_builder.get(), res, 0, "uadd.val"),
							LLVM().LLVMBuildExtractValue(m_builder.get(), res, 1, "uadd.ov"),
						};
					};
					auto emit_umul_ov_i64 = [&](LLVMValueRef a, LLVMValueRef b,
					                            const char* name)
						-> std::pair<LLVMValueRef, LLVMValueRef>
					{
						LLVMTypeRef flds[2] = {i64_ty, i1_ty};
						LLVMTypeRef ov_ty =
							LLVM().LLVMStructTypeInContext(m_context.get(), flds, 2, 0);
						LLVMValueRef res = EmitIntrinsicCall(
							"llvm.umul.with.overflow.i64", ov_ty, {i64_ty, i64_ty}, {a, b}, name
						);
						return {
							LLVM().LLVMBuildExtractValue(m_builder.get(), res, 0, "umul.val"),
							LLVM().LLVMBuildExtractValue(m_builder.get(), res, 1, "umul.ov"),
						};
					};
					auto cast_to_ptr_int = [&](LLVMValueRef v64) -> LLVMValueRef
					{
						if (ptr_int_ty == i64_ty)
							return v64;
						return LLVM().LLVMBuildIntCast2(
							m_builder.get(), v64, ptr_int_ty, false, "len.pi"
						);
					};

					auto guard_aligned = [&](LLVMValueRef  addr_int,
					                         LLVMValueRef  cond_needed,
					                         std::uint64_t align,
					                         const char*   next_name)
					{
						if (align <= 1 || (align & (align - 1)) != 0)
							return;
						LLVMValueRef mask = LLVM().LLVMConstInt(ptr_int_ty, align - 1, false);
						LLVMValueRef rem =
							LLVM().LLVMBuildAnd(m_builder.get(), addr_int, mask, "al.rem");
						LLVMValueRef is_al = LLVM().LLVMBuildICmp(
							m_builder.get(),
							LLVMIntEQ,
							rem,
							LLVM().LLVMConstInt(ptr_int_ty, 0, false),
							"al.ok"
						);
						LLVMValueRef ok =
							cond_needed
								? LLVM().LLVMBuildOr(
									  m_builder.get(),
									  LLVM().LLVMBuildNot(m_builder.get(), cond_needed, "al.skip"),
									  is_al,
									  "al.chk"
								  )
								: is_al;
						guard_cond(ok, fail_misaligned_bb, next_name);
					};

					// Step 1: Non-null `out_result` and `out` parameters + alignment + address-wrap checks.
					auto register_fixed_ptr_region = [&](LLVMValueRef  ptr_val,
					                                     std::uint64_t byte_size,
					                                     std::uint64_t align,
					                                     bool          is_mutable,
					                                     bool          is_noalias)
					{
						LLVMValueRef not_null = LLVM().LLVMBuildICmp(
							m_builder.get(), LLVMIntNE, ptr_val, null_ptr, "out.nn"
						);
						guard_cond(not_null, fail_null_bb, "out.ok");
						LLVMValueRef start_i = LLVM().LLVMBuildPtrToInt(
							m_builder.get(), ptr_val, ptr_int_ty, "out.addr"
						);
						guard_aligned(start_i, nullptr, align, "out.al.ok");
						LLVMValueRef sz_c =
							LLVM().LLVMConstInt(ptr_int_ty, byte_size, false);
						const auto [end_i, wrap_ov] =
							emit_uadd_ov_i64(start_i, sz_c, "out.end");
						LLVMValueRef no_wrap =
							LLVM().LLVMBuildNot(m_builder.get(), wrap_ov, "out.nowrap");
						guard_cond(no_wrap, fail_overflow_bb, "out.range.ok");
						regions.push_back(CheckedRegion{
							start_i,
							end_i,
							LLVM().LLVMConstInt(i1_ty, byte_size > 0 ? 1 : 0, false),
							is_mutable,
							is_noalias,
						});
					};

					if (has_ret)
					{
						const std::uint64_t ret_sz = LLVM().LLVMABISizeOfType(
							m_target_data.get(), LowerType(symbol.return_type)
						);
						const std::uint64_t ret_al = checked_type_align(symbol.return_type);
						register_fixed_ptr_region(out_result_ptr, ret_sz, ret_al, true, true);
					}
					for (const CheckedParamVal& cp: checked_params)
					{
						if (cp.sym->out)
						{
							const std::uint64_t out_sz = LLVM().LLVMABISizeOfType(
								m_target_data.get(), LowerType(cp.sym->type)
							);
							const std::uint64_t out_al = checked_type_align(cp.sym->type);
							register_fixed_ptr_region(cp.ptr, out_sz, out_al, true, true);
						}
						else if (PassStructByConstPointer(symbol, *cp.sym))
						{
							const std::uint64_t cfg_sz = LLVM().LLVMABISizeOfType(
								m_target_data.get(), LowerType(cp.sym->type)
							);
							const std::uint64_t cfg_al = checked_type_align(cp.sym->type);
							register_fixed_ptr_region(
								cp.ptr, cfg_sz, cfg_al, false, cp.sym->noalias
							);
						}
					}

					// Step 2: Slice non-null (when len > 0), alignment (when len > 0),
					//         element-size multiplication overflow, signed GEP limit (`<= INT64_MAX`),
					//         and pointer address-wrap checks.
					for (const CheckedParamVal& cp: checked_params)
					{
						if (cp.sym->out || cp.sym->type.kind != Type::Kind::Slice
						    || !cp.sym->type.element)
							continue;
						LLVMValueRef nonempty = LLVM().LLVMBuildICmp(
							m_builder.get(), LLVMIntNE, cp.len, zero_i64, "sl.ne"
						);
						LLVMValueRef ptr_nn = LLVM().LLVMBuildICmp(
							m_builder.get(), LLVMIntNE, cp.ptr, null_ptr, "sl.ptr.nn"
						);
						LLVMValueRef empty_or_nn = LLVM().LLVMBuildOr(
							m_builder.get(),
							LLVM().LLVMBuildNot(m_builder.get(), nonempty, "sl.empty"),
							ptr_nn,
							"sl.null.ok"
						);
						guard_cond(empty_or_nn, fail_null_bb, "sl.nn.ok");

						const std::uint64_t elem_sz = LLVM().LLVMABISizeOfType(
							m_target_data.get(), LowerType(*cp.sym->type.element)
						);
						const std::uint64_t elem_al =
							checked_type_align(*cp.sym->type.element);
						LLVMValueRef start_i = LLVM().LLVMBuildPtrToInt(
							m_builder.get(), cp.ptr, ptr_int_ty, "sl.addr"
						);
						guard_aligned(start_i, nonempty, elem_al, "sl.al.ok");
						LLVMValueRef byte_len = zero_i64;
						if (elem_sz > 0)
						{
							const auto [bl, mul_ov] = emit_umul_ov_i64(
								cp.len,
								LLVM().LLVMConstInt(i64_ty, elem_sz, false),
								"sl.bytes"
							);
							byte_len = bl;
							LLVMValueRef fits_gep = LLVM().LLVMBuildICmp(
								m_builder.get(), LLVMIntULE, byte_len, max_i63, "sl.gep.ok"
							);
							LLVMValueRef mul_ok = LLVM().LLVMBuildAnd(
								m_builder.get(),
								LLVM().LLVMBuildNot(m_builder.get(), mul_ov, "sl.nomulov"),
								fits_gep,
								"sl.sz.ok"
							);
							guard_cond(mul_ok, fail_overflow_bb, "sl.sz.pass");
						}
						const auto [end_i, add_ov] = emit_uadd_ov_i64(
							start_i, cast_to_ptr_int(byte_len), "sl.end"
						);
						LLVMValueRef bytes_ne = LLVM().LLVMBuildICmp(
							m_builder.get(), LLVMIntNE, byte_len, zero_i64, "sl.bne"
						);
						LLVMValueRef range_ok = LLVM().LLVMBuildOr(
							m_builder.get(),
							LLVM().LLVMBuildNot(m_builder.get(), bytes_ne, "sl.bempty"),
							LLVM().LLVMBuildNot(m_builder.get(), add_ov, "sl.nowrap"),
							"sl.range.ok"
						);
						guard_cond(range_ok, fail_overflow_bb, "sl.range.pass");

						regions.push_back(CheckedRegion{
							start_i,
							end_i,
							bytes_ne,
							!cp.sym->type.is_const,
							cp.sym->noalias,
						});
					}

					// Step 2b: Alignment checks on non-null raw pointer parameters (`T*`, T != void).
					for (const CheckedParamVal& cp: checked_params)
					{
						if (cp.sym->out || cp.sym->type.kind != Type::Kind::Pointer
						    || !cp.sym->type.element
						    || cp.sym->type.element->kind == Type::Kind::Void)
							continue;
						const std::uint64_t p_al =
							checked_type_align(*cp.sym->type.element);
						if (p_al > 1)
						{
							LLVMValueRef p_nn = LLVM().LLVMBuildICmp(
								m_builder.get(), LLVMIntNE, cp.val, null_ptr, "rp.nn"
							);
							LLVMValueRef p_addr = LLVM().LLVMBuildPtrToInt(
								m_builder.get(), cp.val, ptr_int_ty, "rp.addr"
							);
							guard_aligned(p_addr, p_nn, p_al, "rp.al.ok");
						}
					}

					// Step 3: Pairwise half-open byte-interval overlap checks for every pair
					//         involving a mutable slice, `out`, `out_result`, or `noalias` param.
					for (std::size_t i = 0; i < regions.size(); ++i)
					{
						for (std::size_t j = i + 1; j < regions.size(); ++j)
						{
							if (!regions[i].is_mutable && !regions[j].is_mutable
							    && !regions[i].is_noalias && !regions[j].is_noalias)
								continue;
							LLVMValueRef both_ne = LLVM().LLVMBuildAnd(
								m_builder.get(),
								regions[i].nonempty,
								regions[j].nonempty,
								"ov.both"
							);
							LLVMValueRef lt1 = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntULT,
								regions[i].start,
								regions[j].end,
								"ov.lt1"
							);
							LLVMValueRef lt2 = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntULT,
								regions[j].start,
								regions[i].end,
								"ov.lt2"
							);
							LLVMValueRef overlaps = LLVM().LLVMBuildAnd(
								m_builder.get(),
								both_ne,
								LLVM().LLVMBuildAnd(m_builder.get(), lt1, lt2, "ov.int"),
								"ov.hit"
							);
							LLVMValueRef disjoint =
								LLVM().LLVMBuildNot(m_builder.get(), overlaps, "ov.ok");
							guard_cond(disjoint, fail_overlap_bb, "ov.pass");
						}
					}

					// Overflow-safe, side-effect-free contract & refinement evaluator.
					// Fails closed at compile time on any unexpressible contract construct.
					struct EvalEnv
					{
						std::optional<std::pair<Type, LLVMValueRef>>                   self_val;
						std::optional<LLVMValueRef>                                    self_len;
						std::unordered_map<std::string, std::pair<Type, LLVMValueRef>> fields;
						LLVMBasicBlockRef                                              fail_bb = nullptr;
						bool                                                           allow_params = false;
					};
					bool contract_error = false;

					auto fail_unsupported = [&](SourceSpan span, const std::string& detail)
					{
						if (!contract_error)
						{
							AddError(
								span,
								"cannot generate `--checked-exports` check for `" + function.name
									+ "`",
								detail
							);
							contract_error = true;
						}
					};

					auto type_contains_raw_ptr = [&](const auto& self, const Type& t,
					                                 std::unordered_set<std::string>& seen) -> bool
					{
						if (t.kind == Type::Kind::Pointer)
							return true;
						if (t.kind == Type::Kind::Struct && seen.insert(t.name).second)
						{
							const auto sit = m_semantics.structs.find(t.name);
							if (sit != m_semantics.structs.end())
								for (const StructFieldSymbol& f: sit->second.fields)
									if (self(self, f.type, seen))
										return true;
						}
						if (t.element)
							return self(self, *t.element, seen);
						return false;
					};

					// Soundness invariant: if a function mixes ANY raw pointer (parameter or
					// nested struct field) with ANY mutable slice, `noalias` slice, or `out`
					// parameter, we cannot verify byte-interval disjointness against an
					// unbounded raw pointer; fail closed at compile time so LLVM `noalias`
					// can never be violated by an aliasing raw pointer!
					{
						bool has_raw_ptr       = false;
						bool has_exclusive_mem = false;
						for (const CheckedParamVal& cp: checked_params)
						{
							if (cp.sym->out || cp.sym->noalias
							    || PassStructByConstPointer(symbol, *cp.sym)
							    || (cp.sym->type.kind == Type::Kind::Slice
							        && !cp.sym->type.is_const))
								has_exclusive_mem = true;
							std::unordered_set<std::string> rpseen;
							if (type_contains_raw_ptr(type_contains_raw_ptr, cp.sym->type, rpseen))
								has_raw_ptr = true;
						}
						if (has_raw_ptr && has_exclusive_mem)
						{
							fail_unsupported(
								function.span,
								"cannot mix raw pointer parameter or field with mutable, "
								"`noalias`, `out`, or `const` struct parameters in "
								"`--checked-exports` because raw pointer extent cannot be "
								"overlap-checked"
							);
						}
					}

					auto type_contains_secret = [&](const auto& self, const Type& t,
					                                std::unordered_set<std::string>& seen) -> bool
					{
						if (t.is_secret)
							return true;
						if (t.kind == Type::Kind::Struct && seen.insert(t.name).second)
						{
							const auto sit = m_semantics.structs.find(t.name);
							if (sit != m_semantics.structs.end())
								for (const StructFieldSymbol& f: sit->second.fields)
									if (self(self, f.type, seen))
										return true;
						}
						if (t.element)
							return self(self, *t.element, seen);
						return false;
					};

					auto type_contains_value_bool =
						[&](const auto& self, const Type& t,
						    std::unordered_set<std::string>& seen) -> bool
					{
						if (t.kind == Type::Kind::Bool)
							return true;
						if (t.kind == Type::Kind::Array && t.element)
							return self(self, *t.element, seen);
						if (t.kind == Type::Kind::Struct && seen.insert(t.name).second)
						{
							const auto sit = m_semantics.structs.find(t.name);
							if (sit != m_semantics.structs.end())
								for (const StructFieldSymbol& f: sit->second.fields)
									if (self(self, f.type, seen))
										return true;
						}
						return false;
					};

					auto type_needs_value_refinement =
						[&](const auto& self, const Type& t,
						    std::unordered_set<std::string>& seen) -> bool
					{
						if (t.kind == Type::Kind::Bool || t.kind == Type::Kind::Enum
						    || !t.refinement.empty())
							return true;
						if (t.kind == Type::Kind::Struct && seen.insert(t.name).second)
						{
							const auto sit = m_semantics.structs.find(t.name);
							if (sit != m_semantics.structs.end())
							{
								if (sit->second.declaration
								    && !sit->second.declaration->invariants.empty())
									return true;
								for (const StructFieldSymbol& f: sit->second.fields)
									if (self(self, f.type, seen))
										return true;
							}
						}
						if (t.element)
							return self(self, *t.element, seen);
						return false;
					};

					// Includes both value refinements/invariants/enums/bools AND typed pointer
					// fields requiring ABI alignment validation inside slice/out elements.
					auto type_needs_elem_check = [&](const auto& self, const Type& t,
					                                 std::unordered_set<std::string>& seen) -> bool
					{
						if (t.kind == Type::Kind::Bool || t.kind == Type::Kind::Enum
						    || !t.refinement.empty())
							return true;
						if (t.kind == Type::Kind::Pointer && t.element)
						{
							if (t.element->kind != Type::Kind::Void
							    && checked_type_align(*t.element) > 1)
								return true;
							std::unordered_set<std::string> pseen;
							return type_needs_value_refinement(
								type_needs_value_refinement, *t.element, pseen
							);
						}
						if (t.kind == Type::Kind::Struct && seen.insert(t.name).second)
						{
							const auto sit = m_semantics.structs.find(t.name);
							if (sit != m_semantics.structs.end())
							{
								if (sit->second.declaration
								    && !sit->second.declaration->invariants.empty())
									return true;
								for (const StructFieldSymbol& f: sit->second.fields)
									if (self(self, f.type, seen))
										return true;
							}
						}
						if (t.element)
							return self(self, *t.element, seen);
						return false;
					};

					// Validate every memory-resident `bool` byte is strictly 0 or 1 (`i8 <= 1`)
					// before loading as LLVM `i1` (prevents non-canonical C `_Bool` bytes).
					std::function<void(LLVMValueRef, const Type&, LLVMBasicBlockRef)>
						validate_mem_bools;
					validate_mem_bools = [&](LLVMValueRef      base_ptr,
					                         const Type&       t,
					                         LLVMBasicBlockRef fail_bb)
					{
						std::unordered_set<std::string> bseen;
						if (!type_contains_value_bool(type_contains_value_bool, t, bseen))
							return;
						if (t.kind == Type::Kind::Bool)
						{
							LLVMValueRef raw =
								LLVM().LLVMBuildLoad2(m_builder.get(), i8_ty, base_ptr, "b.raw");
							LLVMValueRef valid = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntULE,
								raw,
								LLVM().LLVMConstInt(i8_ty, 1, false),
								"b.ok"
							);
							guard_cond(valid, fail_bb, "b.pass");
							return;
						}
						if (t.kind == Type::Kind::Struct)
						{
							const auto sit = m_semantics.structs.find(t.name);
							if (sit == m_semantics.structs.end())
								return;
							LLVMTypeRef st_ll = LowerType(t);
							for (std::size_t fi = 0; fi < sit->second.fields.size(); ++fi)
							{
								const StructFieldSymbol& f = sit->second.fields[fi];
								std::unordered_set<std::string> fseen;
								if (!type_contains_value_bool(
										type_contains_value_bool, f.type, fseen
									))
									continue;
								LLVMValueRef fp = LLVM().LLVMBuildStructGEP2(
									m_builder.get(),
									st_ll,
									base_ptr,
									static_cast<unsigned>(fi),
									"bf.p"
								);
								validate_mem_bools(fp, f.type, fail_bb);
							}
							return;
						}
						if (t.kind == Type::Kind::Array && t.element && t.array_length > 0)
						{
							LLVMBasicBlockRef pre_bb =
								LLVM().LLVMGetInsertBlock(m_builder.get());
							LLVMBasicBlockRef hdr_bb = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(), wrapper_fn, "ba.hdr"
							);
							LLVMBasicBlockRef body_bb = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(), wrapper_fn, "ba.body"
							);
							LLVMBasicBlockRef done_bb = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(), wrapper_fn, "ba.done"
							);
							LLVM().LLVMBuildBr(m_builder.get(), hdr_bb);
							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), hdr_bb);
							LLVMValueRef idx_phi =
								LLVM().LLVMBuildPhi(m_builder.get(), i64_ty, "ba.i");
							LLVMValueRef more = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntULT,
								idx_phi,
								LLVM().LLVMConstInt(i64_ty, t.array_length, false),
								"ba.more"
							);
							LLVM().LLVMBuildCondBr(m_builder.get(), more, body_bb, done_bb);
							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_bb);
							LLVMValueRef ep = LLVM().LLVMBuildGEP2(
								m_builder.get(),
								LowerType(*t.element),
								base_ptr,
								&idx_phi,
								1,
								"ba.p"
							);
							validate_mem_bools(ep, *t.element, fail_bb);
							LLVMValueRef next_i = LLVM().LLVMBuildAdd(
								m_builder.get(),
								idx_phi,
								LLVM().LLVMConstInt(i64_ty, 1, false),
								"ba.next"
							);
							LLVMBasicBlockRef latch_bb =
								LLVM().LLVMGetInsertBlock(m_builder.get());
							LLVM().LLVMBuildBr(m_builder.get(), hdr_bb);
							LLVMValueRef      ivs[2] = {zero_i64, next_i};
							LLVMBasicBlockRef ibs[2] = {pre_bb, latch_bb};
							LLVM().LLVMAddIncoming(idx_phi, ivs, ibs, 2);
							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), done_bb);
						}
					};

					auto emit_checked_mem_load = [&](LLVMValueRef      ptr,
					                                 const Type&       ty,
					                                 LLVMBasicBlockRef fail_bb) -> LLVMValueRef
					{
						if (ty.kind == Type::Kind::Bool)
						{
							LLVMValueRef raw =
								LLVM().LLVMBuildLoad2(m_builder.get(), i8_ty, ptr, "b.raw");
							LLVMValueRef valid = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntULE,
								raw,
								LLVM().LLVMConstInt(i8_ty, 1, false),
								"b.ok"
							);
							guard_cond(valid, fail_bb, "b.pass");
							return LLVM().LLVMBuildTrunc(m_builder.get(), raw, i1_ty, "b.v");
						}
						validate_mem_bools(ptr, ty, fail_bb);
						return LLVM().LLVMBuildLoad2(m_builder.get(), LowerType(ty), ptr, "el.v");
					};

					auto is_scalar_type_conversion = [&](const std::string& name) -> bool
					{
						if (name == "u8" || name == "u16" || name == "u32" || name == "u64"
						    || name == "usize" || name == "i8" || name == "i16" || name == "i32"
						    || name == "i64" || name == "isize" || name == "bool")
							return true;
						if (m_semantics.enums.count(name) != 0)
							return true;
						if (const auto ait = m_semantics.type_aliases.find(name);
						    ait != m_semantics.type_aliases.end())
						{
							const Type base = ait->second.resolved_type.WithoutSecret();
							return base.IsConcreteInteger() || base.kind == Type::Kind::Enum
							    || base == Type::Bool();
						}
						return false;
					};

					auto integer_bounds = [](const Type& ty)
						-> std::pair<Int128, Int128>
					{
						const std::uint32_t w = ty.bit_width;
						if (ty.is_signed)
						{
							const Int128 lo =
								w >= 64 ? static_cast<Int128>(std::numeric_limits<std::int64_t>::min())
								        : -(Int128{1} << (w - 1));
							const Int128 hi =
								w >= 64 ? static_cast<Int128>(std::numeric_limits<std::int64_t>::max())
								        : (Int128{1} << (w - 1)) - 1;
							return {lo, hi};
						}
						const Int128 hi =
							w >= 64 ? static_cast<Int128>(std::numeric_limits<std::uint64_t>::max())
							        : (Int128{1} << w) - 1;
						return {0, hi};
					};

					auto resolve_enum_underlying = [&](const Type& ty) -> Type
					{
						if (ty.kind != Type::Kind::Enum)
							return ty;
						if (const auto eit = m_semantics.enums.find(ty.name);
						    eit != m_semantics.enums.end() && eit->second.type.element)
							return *eit->second.type.element;
						return Type::Integer(32, false, "u32");
					};

					auto emit_enum_valid = [&](const Type&       enum_ty,
					                           LLVMValueRef      val,
					                           LLVMBasicBlockRef fail_bb)
					{
						const auto eit = m_semantics.enums.find(enum_ty.name);
						if (eit == m_semantics.enums.end() || eit->second.cases.empty())
						{
							fail_unsupported(
								function.span,
								"unknown or empty enum `" + enum_ty.name + "` in checked export"
							);
							return;
						}
						LLVMTypeRef  ity = LowerType(enum_ty);
						LLVMValueRef any = LLVM().LLVMConstInt(i1_ty, 0, false);
						for (const auto& [cname, cval]: eit->second.cases)
						{
							(void)cname;
							LLVMValueRef eq = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntEQ,
								val,
								LLVM().LLVMConstInt(ity, cval, false),
								"enum.eq"
							);
							any = LLVM().LLVMBuildOr(m_builder.get(), any, eq, "enum.any");
						}
						guard_cond(any, fail_bb, "enum.ok");
					};

					auto emit_checked_int_cast = [&](LLVMValueRef      src_val,
					                                 const Type&       src_raw,
					                                 const Type&       dst_raw,
					                                 LLVMBasicBlockRef fail_bb) -> LLVMValueRef
					{
						const Type src_ty = resolve_enum_underlying(src_raw);
						const Type dst_ty = resolve_enum_underlying(dst_raw);
						LLVMTypeRef dst_ll = LowerType(dst_ty);
						if (dst_ty == Type::Bool())
						{
							if (src_ty == Type::Bool())
								return src_val;
							LLVMTypeRef src_ll = LowerType(src_ty);
							return LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntNE,
								src_val,
								LLVM().LLVMConstInt(src_ll, 0, false),
								"to.bool"
							);
						}
						if (src_ty == Type::Bool())
							return LLVM().LLVMBuildZExt(m_builder.get(), src_val, dst_ll, "b2i");
						const auto [s_lo, s_hi] = integer_bounds(src_ty);
						const auto [d_lo, d_hi] = integer_bounds(dst_ty);
						LLVMTypeRef src_ll      = LowerType(src_ty);
						if (s_lo < d_lo)
						{
							LLVMValueRef ge_lo = LLVM().LLVMBuildICmp(
								m_builder.get(),
								src_ty.is_signed ? LLVMIntSGE : LLVMIntUGE,
								src_val,
								LLVM().LLVMConstInt(
									src_ll, static_cast<std::uint64_t>(d_lo), src_ty.is_signed
								),
								"cast.ge"
							);
							guard_cond(ge_lo, fail_bb, "cast.lo.ok");
						}
						if (s_hi > d_hi)
						{
							LLVMValueRef le_hi = LLVM().LLVMBuildICmp(
								m_builder.get(),
								src_ty.is_signed ? LLVMIntSLE : LLVMIntULE,
								src_val,
								LLVM().LLVMConstInt(
									src_ll, static_cast<std::uint64_t>(d_hi), src_ty.is_signed
								),
								"cast.le"
							);
							guard_cond(le_hi, fail_bb, "cast.hi.ok");
						}
						if (src_ty.bit_width == dst_ty.bit_width)
							return src_val;
						if (src_ty.bit_width < dst_ty.bit_width)
							return src_ty.is_signed
							         ? LLVM().LLVMBuildSExt(m_builder.get(), src_val, dst_ll, "cast.sx")
							         : LLVM().LLVMBuildZExt(m_builder.get(), src_val, dst_ll, "cast.zx");
						return LLVM().LLVMBuildTrunc(m_builder.get(), src_val, dst_ll, "cast.tr");
					};

					std::function<std::pair<Type, LLVMValueRef>(
						const Expr&, const Type*, const EvalEnv&
					)> eval_expr;
					std::function<void(const Type&, LLVMValueRef, LLVMValueRef, LLVMBasicBlockRef)>
						check_type_refinements;

					eval_expr = [&](const Expr&    expr,
					                const Type*    expected_ty,
					                const EvalEnv& env) -> std::pair<Type, LLVMValueRef>
					{
						if (contract_error)
							return {Type::Error(), nullptr};
						const ExpressionInfo* info = m_semantics.Get(&expr);
						Type                  ty   = info ? info->type.WithoutSecret() : Type::Error();
						if ((ty.IsError() || ty.kind == Type::Kind::UntypedInteger) && expected_ty
						    && !expected_ty->IsError())
							ty = expected_ty->WithoutSecret();

						switch (expr.kind)
						{
							case Expr::Kind::Bool:
								return {
									Type::Bool(),
									LLVM().LLVMConstInt(i1_ty, expr.bool_value ? 1 : 0, false),
								};
							case Expr::Kind::Null:
								return {ty, LLVM().LLVMConstNull(ptr_ty)};
							case Expr::Kind::ByteCharacter:
							case Expr::Kind::Integer:
								{
									const Type conc =
										(ty.IsConcreteInteger() || ty.kind == Type::Kind::Enum)
											? resolve_enum_underlying(ty)
											: Type::Integer(64, false, "usize");
									std::uint64_t bits = expr.integer_value;
									if (info && info->signed_constant.known)
										bits = static_cast<std::uint64_t>(
											info->signed_constant.value
										);
									else if (info && info->interval.known
									         && info->interval.lower == info->interval.upper)
										bits = info->interval.lower;
									return {
										conc,
										LLVM().LLVMConstInt(
											LowerType(conc), bits, conc.is_signed
										),
									};
								}
							case Expr::Kind::EnumShorthand:
								{
									if (info && info->interval.known)
									{
										const Type ety = ty.kind == Type::Kind::Enum
										                   ? ty
										                   : (expected_ty ? *expected_ty : ty);
										return {
											ety,
											LLVM().LLVMConstInt(
												LowerType(ety), info->interval.lower, false
											),
										};
									}
									fail_unsupported(
										expr.span, "unresolvable enum literal in checked contract"
									);
									return {Type::Error(), nullptr};
								}
							case Expr::Kind::Name:
								{
									if (expr.text == "self" && env.self_val.has_value())
									{
										std::unordered_set<std::string> sseen;
										if (type_contains_secret(
												type_contains_secret, env.self_val->first, sseen
											))
										{
											fail_unsupported(
												expr.span,
												"cannot branch on `secret` value `self` in "
												"`--checked-exports`"
											);
											return {Type::Error(), nullptr};
										}
										return *env.self_val;
									}
									if (expr.text == "len" && env.self_len.has_value())
										return {
											Type::Integer(64, false, "usize"), *env.self_len
										};
									if (const auto fit = env.fields.find(expr.text);
									    fit != env.fields.end())
									{
										std::unordered_set<std::string> sseen;
										if (type_contains_secret(
												type_contains_secret, fit->second.first, sseen
											))
										{
											fail_unsupported(
												expr.span,
												"cannot branch on `secret` field `" + expr.text
													+ "` in `--checked-exports`"
											);
											return {Type::Error(), nullptr};
										}
										return fit->second;
									}
									if (env.allow_params)
									{
										if (const auto pit = param_by_name.find(expr.text);
										    pit != param_by_name.end())
										{
											std::unordered_set<std::string> sseen;
											if (type_contains_secret(
													type_contains_secret, pit->second.sym->type,
													sseen
												))
											{
												fail_unsupported(
													expr.span,
													"cannot branch on `secret` parameter `"
														+ expr.text + "` in `--checked-exports`"
												);
												return {Type::Error(), nullptr};
											}
											if (pit->second.sym->out
											    || PassStructByConstPointer(symbol, *pit->second.sym))
											{
												LLVMValueRef loaded = emit_checked_mem_load(
													pit->second.ptr,
													pit->second.sym->type,
													env.fail_bb
												);
												return {pit->second.sym->type, loaded};
											}
											if (pit->second.sym->type.kind == Type::Kind::Slice)
											{
												fail_unsupported(
													expr.span,
													"bare slice `" + expr.text
														+ "` cannot be evaluated as a scalar"
												);
												return {Type::Error(), nullptr};
											}
											return {pit->second.sym->type, pit->second.val};
										}
									}
									// Constant scalar globals (`const usize kMax = ...`).
									if (info && info->signed_constant.known && ty.IsConcreteInteger())
										return {
											ty,
											LLVM().LLVMConstInt(
												LowerType(ty),
												static_cast<std::uint64_t>(
													info->signed_constant.value
												),
												ty.is_signed
											),
										};
									if (info && info->interval.known
									    && info->interval.lower == info->interval.upper
									    && (ty.IsConcreteInteger() || ty.kind == Type::Kind::Enum
									        || ty == Type::Bool()))
										return {
											ty,
											LLVM().LLVMConstInt(
												LowerType(ty), info->interval.lower, ty.is_signed
											),
										};
									fail_unsupported(
										expr.span,
										"unsupported identifier `" + expr.text
											+ "` in checked contract"
									);
									return {Type::Error(), nullptr};
								}
							case Expr::Kind::Sizeof:
							case Expr::Kind::Alignof:
								if (info && info->interval.known
								    && info->interval.lower == info->interval.upper)
									return {
										Type::Integer(64, false, "usize"),
										LLVM().LLVMConstInt(i64_ty, info->interval.lower, false),
									};
								fail_unsupported(expr.span, "unresolvable sizeof/alignof");
								return {Type::Error(), nullptr};
							case Expr::Kind::Member:
								{
									if (!expr.first)
									{
										fail_unsupported(expr.span, "invalid member expression");
										return {Type::Error(), nullptr};
									}
									if (expr.text == "len")
									{
										if (expr.first->kind == Expr::Kind::Name)
										{
											if (expr.first->text == "self" && env.self_len.has_value())
												return {
													Type::Integer(64, false, "usize"), *env.self_len
												};
											if (const auto fit = env.fields.find(expr.first->text);
											    fit != env.fields.end()
											    && fit->second.first.kind == Type::Kind::Array)
												return {
													Type::Integer(64, false, "usize"),
													LLVM().LLVMConstInt(
														i64_ty,
														fit->second.first.array_length,
														false
													),
												};
											if (env.allow_params)
											{
												if (const auto pit =
												        param_by_name.find(expr.first->text);
												    pit != param_by_name.end()
												    && !pit->second.sym->out
												    && pit->second.sym->type.kind
												           == Type::Kind::Slice)
													return {
														Type::Integer(64, false, "usize"),
														pit->second.len,
													};
											}
										}
										const ExpressionInfo* base_info =
											m_semantics.Get(expr.first.get());
										if (base_info
										    && base_info->type.kind == Type::Kind::Array)
											return {
												Type::Integer(64, false, "usize"),
												LLVM().LLVMConstInt(
													i64_ty, base_info->type.array_length, false
												),
											};
									}
									// Enum qualified literal (`Mode.on`) or constant expression.
									if (info && info->interval.known
									    && info->interval.lower == info->interval.upper
									    && (ty.kind == Type::Kind::Enum || ty.IsConcreteInteger()))
										return {
											ty,
											LLVM().LLVMConstInt(
												LowerType(ty), info->interval.lower, ty.is_signed
											),
										};
									const auto [base_ty, base_val] =
										eval_expr(*expr.first, nullptr, env);
									if (contract_error || !base_val)
										return {Type::Error(), nullptr};
									if (base_ty.kind == Type::Kind::Struct)
									{
										const auto sit = m_semantics.structs.find(base_ty.name);
										if (sit != m_semantics.structs.end())
										{
											for (std::size_t fi = 0;
											     fi < sit->second.fields.size(); ++fi)
											{
												if (sit->second.fields[fi].name == expr.text)
												{
													std::unordered_set<std::string> sseen;
													if (type_contains_secret(
															type_contains_secret,
															sit->second.fields[fi].type,
															sseen
														))
													{
														fail_unsupported(
															expr.span,
															"cannot branch on `secret` field `."
																+ expr.text
																+ "` in `--checked-exports`"
														);
														return {Type::Error(), nullptr};
													}
													LLVMValueRef fv = LLVM().LLVMBuildExtractValue(
														m_builder.get(),
														base_val,
														static_cast<unsigned>(fi),
														"fld"
													);
													return {sit->second.fields[fi].type, fv};
												}
											}
										}
									}
									fail_unsupported(
										expr.span,
										"unsupported member access `." + expr.text
											+ "` in checked contract"
									);
									return {Type::Error(), nullptr};
								}
							case Expr::Kind::Index:
								{
									if (!env.allow_params || !expr.first || !expr.second
									    || expr.first->kind != Expr::Kind::Name)
									{
										fail_unsupported(
											expr.span,
											"only direct slice parameter indexing in `requires` is "
											"supported in `--checked-exports`"
										);
										return {Type::Error(), nullptr};
									}
									const auto pit = param_by_name.find(expr.first->text);
									if (pit == param_by_name.end() || pit->second.sym->out
									    || pit->second.sym->type.kind != Type::Kind::Slice
									    || !pit->second.sym->type.element)
									{
										fail_unsupported(
											expr.span,
											"indexing non-slice `" + expr.first->text
												+ "` is not supported in `--checked-exports`"
										);
										return {Type::Error(), nullptr};
									}
									{
										std::unordered_set<std::string> sseen;
										if (type_contains_secret(
												type_contains_secret,
												*pit->second.sym->type.element,
												sseen
											))
										{
											fail_unsupported(
												expr.span,
												"cannot branch on `secret` slice element `"
													+ expr.first->text + "[...]` in "
													"`--checked-exports`"
											);
											return {Type::Error(), nullptr};
										}
									}
									const Type usize_ty = Type::Integer(64, false, "usize");
									const auto [idx_ty, idx_val] =
										eval_expr(*expr.second, &usize_ty, env);
									if (contract_error || !idx_val || !idx_ty.IsConcreteInteger())
									{
										fail_unsupported(
											expr.span, "invalid index in checked contract"
										);
										return {Type::Error(), nullptr};
									}
									LLVMValueRef idx64 =
										emit_checked_int_cast(idx_val, idx_ty, usize_ty, env.fail_bb);
									LLVMValueRef in_b = LLVM().LLVMBuildICmp(
										m_builder.get(),
										LLVMIntULT,
										idx64,
										pit->second.len,
										"idx.ok"
									);
									guard_cond(in_b, env.fail_bb, "idx.pass");
									const Type  elem_ty = *pit->second.sym->type.element;
									LLVMTypeRef elem_ll = LowerType(elem_ty);
									LLVMValueRef gep = LLVM().LLVMBuildGEP2(
										m_builder.get(), elem_ll, pit->second.ptr, &idx64, 1, "el.p"
									);
									LLVMValueRef ld =
										emit_checked_mem_load(gep, elem_ty, env.fail_bb);
									return {elem_ty, ld};
								}
							case Expr::Kind::Range:
								{
									if (!env.self_val.has_value() || !expr.first || !expr.second)
									{
										fail_unsupported(
											expr.span, "range expression outside refinement"
										);
										return {Type::Error(), nullptr};
									}
									const Type s_ty = resolve_enum_underlying(env.self_val->first);
									if (!s_ty.IsConcreteInteger())
									{
										fail_unsupported(
											expr.span, "non-integer range refinement"
										);
										return {Type::Error(), nullptr};
									}
									const auto [lo_ty, lo_v] =
										eval_expr(*expr.first, &s_ty, env);
									const auto [hi_ty, hi_v] =
										eval_expr(*expr.second, &s_ty, env);
									(void)lo_ty;
									(void)hi_ty;
									if (contract_error || !lo_v || !hi_v)
										return {Type::Error(), nullptr};
									const bool inclusive = (expr.text == "..=");
									LLVMValueRef ge_lo = LLVM().LLVMBuildICmp(
										m_builder.get(),
										s_ty.is_signed ? LLVMIntSGE : LLVMIntUGE,
										env.self_val->second,
										lo_v,
										"rng.lo"
									);
									LLVMValueRef cmp_hi = LLVM().LLVMBuildICmp(
										m_builder.get(),
										inclusive
											? (s_ty.is_signed ? LLVMIntSLE : LLVMIntULE)
											: (s_ty.is_signed ? LLVMIntSLT : LLVMIntULT),
										env.self_val->second,
										hi_v,
										"rng.hi"
									);
									return {
										Type::Bool(),
										LLVM().LLVMBuildAnd(
											m_builder.get(), ge_lo, cmp_hi, "rng.ok"
										),
									};
								}
							case Expr::Kind::Unary:
								{
									if (!expr.first)
									{
										fail_unsupported(expr.span, "invalid unary expression");
										return {Type::Error(), nullptr};
									}
									if (expr.text == "!")
									{
										const Type bty = Type::Bool();
										const auto [ot, ov] = eval_expr(*expr.first, &bty, env);
										(void)ot;
										if (contract_error || !ov)
											return {Type::Error(), nullptr};
										return {
											Type::Bool(),
											LLVM().LLVMBuildNot(m_builder.get(), ov, "lnot"),
										};
									}
									if (expr.text == "~")
									{
										const auto [ot, ov] = eval_expr(*expr.first, &ty, env);
										if (contract_error || !ov || !ot.IsConcreteInteger())
										{
											fail_unsupported(expr.span, "unsupported `~` operand");
											return {Type::Error(), nullptr};
										}
										return {
											ot,
											LLVM().LLVMBuildNot(m_builder.get(), ov, "bnot"),
										};
									}
									if (expr.text == "-")
									{
										// Fold signed integer constants (including `-INT_MIN`,
										// e.g. `-128` for `i8` or `-9223372036854775808` for `i64`)
										// before evaluating the positive magnitude.
										if (ty.IsConcreteInteger())
										{
											const auto [lo, hi] = integer_bounds(ty);
											if (info && info->signed_constant.known
											    && info->signed_constant.value >= lo
											    && info->signed_constant.value <= hi)
												return {
													ty,
													LLVM().LLVMConstInt(
														LowerType(ty),
														static_cast<std::uint64_t>(
															info->signed_constant.value
														),
														ty.is_signed
													),
												};
											if (ty.is_signed
											    && expr.first->kind == Expr::Kind::Integer)
											{
												const Int128 neg =
													-static_cast<Int128>(expr.first->integer_value);
												if (neg >= lo && neg <= hi)
													return {
														ty,
														LLVM().LLVMConstInt(
															LowerType(ty),
															static_cast<std::uint64_t>(neg),
															true
														),
													};
											}
										}
										const auto [ot, ov] = eval_expr(*expr.first, &ty, env);
										if (contract_error || !ov || !ot.IsConcreteInteger())
										{
											fail_unsupported(expr.span, "unsupported unary `-`");
											return {Type::Error(), nullptr};
										}
										LLVMTypeRef ity  = LowerType(ot);
										LLVMValueRef zero = LLVM().LLVMConstInt(ity, 0, false);
										LLVMTypeRef flds[2] = {ity, i1_ty};
										LLVMTypeRef ov_ty = LLVM().LLVMStructTypeInContext(
											m_context.get(), flds, 2, 0
										);
										const std::string iname =
											(ot.is_signed ? "llvm.ssub.with.overflow.i"
											              : "llvm.usub.with.overflow.i")
											+ std::to_string(ot.bit_width);
										LLVMValueRef r = EmitIntrinsicCall(
											iname, ov_ty, {ity, ity}, {zero, ov}, "neg.ov"
										);
										LLVMValueRef nv = LLVM().LLVMBuildExtractValue(
											m_builder.get(), r, 0, "neg.v"
										);
										LLVMValueRef ovf = LLVM().LLVMBuildExtractValue(
											m_builder.get(), r, 1, "neg.f"
										);
										guard_cond(
											LLVM().LLVMBuildNot(m_builder.get(), ovf, "neg.ok"),
											env.fail_bb,
											"neg.pass"
										);
										return {ot, nv};
									}
									fail_unsupported(
										expr.span,
										"unsupported unary operator `" + expr.text
											+ "` in checked contract"
									);
									return {Type::Error(), nullptr};
								}
							case Expr::Kind::Binary:
								{
									if (!expr.first || !expr.second)
									{
										fail_unsupported(expr.span, "invalid binary expression");
										return {Type::Error(), nullptr};
									}
									// Short-circuit `&&` and `||`.
									if (expr.text == "&&" || expr.text == "||")
									{
										const Type bty = Type::Bool();
										const auto [lt, lv] = eval_expr(*expr.first, &bty, env);
										(void)lt;
										if (contract_error || !lv)
											return {Type::Error(), nullptr};
										LLVMBasicBlockRef lhs_bb =
											LLVM().LLVMGetInsertBlock(m_builder.get());
										LLVMBasicBlockRef rhs_bb =
											LLVM().LLVMAppendBasicBlockInContext(
												m_context.get(), wrapper_fn, "sc.rhs"
											);
										LLVMBasicBlockRef merge_bb =
											LLVM().LLVMAppendBasicBlockInContext(
												m_context.get(), wrapper_fn, "sc.merge"
											);
										const bool is_and = (expr.text == "&&");
										LLVM().LLVMBuildCondBr(
											m_builder.get(),
											lv,
											is_and ? rhs_bb : merge_bb,
											is_and ? merge_bb : rhs_bb
										);
										LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), rhs_bb);
										const auto [rt, rv] = eval_expr(*expr.second, &bty, env);
										(void)rt;
										if (contract_error || !rv)
											return {Type::Error(), nullptr};
										LLVMBasicBlockRef rhs_end_bb =
											LLVM().LLVMGetInsertBlock(m_builder.get());
										LLVM().LLVMBuildBr(m_builder.get(), merge_bb);
										LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_bb);
										LLVMValueRef phi =
											LLVM().LLVMBuildPhi(m_builder.get(), i1_ty, "sc.val");
										LLVMValueRef short_c = LLVM().LLVMConstInt(
											i1_ty, is_and ? 0 : 1, false
										);
										LLVMValueRef      in_vals[2] = {short_c, rv};
										LLVMBasicBlockRef in_bbs[2]  = {lhs_bb, rhs_end_bb};
										LLVM().LLVMAddIncoming(phi, in_vals, in_bbs, 2);
										return {Type::Bool(), phi};
									}

									const ExpressionInfo* li = m_semantics.Get(expr.first.get());
									const ExpressionInfo* ri = m_semantics.Get(expr.second.get());
									Type peer_ty = ty;
									if (li && !li->type.IsError()
									    && li->type.kind != Type::Kind::UntypedInteger)
										peer_ty = li->type.WithoutSecret();
									else if (ri && !ri->type.IsError()
									         && ri->type.kind != Type::Kind::UntypedInteger)
										peer_ty = ri->type.WithoutSecret();

									const bool is_shift =
										(expr.text == "<<" || expr.text == ">>");
									const auto [lt, lv] =
										eval_expr(*expr.first, &peer_ty, env);
									const Type rhs_exp =
										is_shift ? Type::Integer(32, false, "u32") : lt;
									const auto [rt, rv] =
										eval_expr(*expr.second, &rhs_exp, env);
									if (contract_error || !lv || !rv)
										return {Type::Error(), nullptr};

									// Comparisons (pointer, bool, enum, integer).
									if (expr.text == "==" || expr.text == "!=" || expr.text == "<"
									    || expr.text == "<=" || expr.text == ">"
									    || expr.text == ">=")
									{
										if (lt.kind == Type::Kind::Pointer
										    || rt.kind == Type::Kind::Pointer)
										{
											if (expr.text != "==" && expr.text != "!=")
											{
												fail_unsupported(
													expr.span,
													"ordered pointer comparison not supported in "
													"`--checked-exports`"
												);
												return {Type::Error(), nullptr};
											}
											return {
												Type::Bool(),
												LLVM().LLVMBuildICmp(
													m_builder.get(),
													expr.text == "==" ? LLVMIntEQ : LLVMIntNE,
													lv,
													rv,
													"pcmp"
												),
											};
										}
										const Type ct = resolve_enum_underlying(lt);
										if (!ct.IsConcreteInteger() && ct != Type::Bool())
										{
											fail_unsupported(
												expr.span,
												"unsupported comparison operand type `"
													+ lt.ToString() + "` in checked contract"
											);
											return {Type::Error(), nullptr};
										}
										LLVMIntPredicate pred = LLVMIntEQ;
										if (expr.text == "==")
											pred = LLVMIntEQ;
										else if (expr.text == "!=")
											pred = LLVMIntNE;
										else if (expr.text == "<")
											pred = ct.is_signed ? LLVMIntSLT : LLVMIntULT;
										else if (expr.text == "<=")
											pred = ct.is_signed ? LLVMIntSLE : LLVMIntULE;
										else if (expr.text == ">")
											pred = ct.is_signed ? LLVMIntSGT : LLVMIntUGT;
										else
											pred = ct.is_signed ? LLVMIntSGE : LLVMIntUGE;
										return {
											Type::Bool(),
											LLVM().LLVMBuildICmp(
												m_builder.get(), pred, lv, rv, "cmp"
											),
										};
									}

									if (!lt.IsConcreteInteger())
									{
										fail_unsupported(
											expr.span,
											"non-integer binary operator `" + expr.text
												+ "` in checked contract"
										);
										return {Type::Error(), nullptr};
									}
									LLVMTypeRef ity = LowerType(lt);
									if (expr.text == "+" || expr.text == "-" || expr.text == "*")
									{
										const char* op_prefix =
											expr.text == "+"
												? (lt.is_signed ? "llvm.sadd.with.overflow.i"
												                : "llvm.uadd.with.overflow.i")
											: expr.text == "-"
												? (lt.is_signed ? "llvm.ssub.with.overflow.i"
												                : "llvm.usub.with.overflow.i")
												: (lt.is_signed ? "llvm.smul.with.overflow.i"
												                : "llvm.umul.with.overflow.i");
										LLVMTypeRef flds[2] = {ity, i1_ty};
										LLVMTypeRef ov_ty = LLVM().LLVMStructTypeInContext(
											m_context.get(), flds, 2, 0
										);
										LLVMValueRef r = EmitIntrinsicCall(
											std::string(op_prefix) + std::to_string(lt.bit_width),
											ov_ty,
											{ity, ity},
											{lv, rv},
											"arith.ov"
										);
										LLVMValueRef av = LLVM().LLVMBuildExtractValue(
											m_builder.get(), r, 0, "arith.v"
										);
										LLVMValueRef ovf = LLVM().LLVMBuildExtractValue(
											m_builder.get(), r, 1, "arith.f"
										);
										guard_cond(
											LLVM().LLVMBuildNot(m_builder.get(), ovf, "arith.ok"),
											env.fail_bb,
											"arith.pass"
										);
										return {lt, av};
									}
									if (expr.text == "/" || expr.text == "%")
									{
										LLVMValueRef nz = LLVM().LLVMBuildICmp(
											m_builder.get(),
											LLVMIntNE,
											rv,
											LLVM().LLVMConstInt(ity, 0, false),
											"div.nz"
										);
										guard_cond(nz, env.fail_bb, "div.nz.ok");
										if (lt.is_signed)
										{
											const auto [smin, _smax] = integer_bounds(lt);
											LLVMValueRef is_min = LLVM().LLVMBuildICmp(
												m_builder.get(),
												LLVMIntEQ,
												lv,
												LLVM().LLVMConstInt(
													ity, static_cast<std::uint64_t>(smin), true
												),
												"div.min"
											);
											LLVMValueRef is_m1 = LLVM().LLVMBuildICmp(
												m_builder.get(),
												LLVMIntEQ,
												rv,
												LLVM().LLVMConstInt(ity, ~std::uint64_t{0}, true),
												"div.m1"
											);
											LLVMValueRef no_ov = LLVM().LLVMBuildNot(
												m_builder.get(),
												LLVM().LLVMBuildAnd(
													m_builder.get(), is_min, is_m1, "div.ov"
												),
												"div.noov"
											);
											guard_cond(no_ov, env.fail_bb, "div.ov.ok");
										}
										LLVMValueRef res =
											expr.text == "/"
												? (lt.is_signed
												       ? LLVM().LLVMBuildSDiv(
															 m_builder.get(), lv, rv, "sdiv"
														 )
												       : LLVM().LLVMBuildUDiv(
															 m_builder.get(), lv, rv, "udiv"
														 ))
												: (lt.is_signed
												       ? LLVM().LLVMBuildSRem(
															 m_builder.get(), lv, rv, "srem"
														 )
												       : LLVM().LLVMBuildURem(
															 m_builder.get(), lv, rv, "urem"
														 ));
										return {lt, res};
									}
									if (expr.text == "&")
										return {
											lt, LLVM().LLVMBuildAnd(m_builder.get(), lv, rv, "band")
										};
									if (expr.text == "|")
										return {
											lt, LLVM().LLVMBuildOr(m_builder.get(), lv, rv, "bor")
										};
									if (expr.text == "^")
										return {
											lt, LLVM().LLVMBuildXor(m_builder.get(), lv, rv, "bxor")
										};
									if (is_shift)
									{
										if (!rt.IsConcreteInteger())
										{
											fail_unsupported(
												expr.span, "non-integer shift count in contract"
											);
											return {Type::Error(), nullptr};
										}
										LLVMValueRef amt =
											emit_checked_int_cast(rv, rt, lt, env.fail_bb);
										LLVMValueRef in_rng = LLVM().LLVMBuildICmp(
											m_builder.get(),
											LLVMIntULT,
											amt,
											LLVM().LLVMConstInt(ity, lt.bit_width, false),
											"sh.ok"
										);
										guard_cond(in_rng, env.fail_bb, "sh.pass");
										if (expr.text == "<<")
										{
											// Checked shift-left: reject losing significant bits.
											LLVMValueRef shifted = LLVM().LLVMBuildShl(
												m_builder.get(), lv, amt, "shl"
											);
											LLVMValueRef back =
												lt.is_signed
													? LLVM().LLVMBuildAShr(
														  m_builder.get(), shifted, amt, "shl.chk"
													  )
													: LLVM().LLVMBuildLShr(
														  m_builder.get(), shifted, amt, "shl.chk"
													  );
											LLVMValueRef exact = LLVM().LLVMBuildICmp(
												m_builder.get(), LLVMIntEQ, back, lv, "shl.exact"
											);
											guard_cond(exact, env.fail_bb, "shl.ok");
											return {lt, shifted};
										}
										LLVMValueRef shr =
											lt.is_signed
												? LLVM().LLVMBuildAShr(
													  m_builder.get(), lv, amt, "ashr"
												  )
												: LLVM().LLVMBuildLShr(
													  m_builder.get(), lv, amt, "lshr"
												  );
										return {lt, shr};
									}
									fail_unsupported(
										expr.span,
										"unsupported binary operator `" + expr.text
											+ "` in checked contract"
									);
									return {Type::Error(), nullptr};
								}
							case Expr::Kind::Conditional:
								{
									if (!expr.first || !expr.second || !expr.third)
									{
										fail_unsupported(expr.span, "invalid ternary expression");
										return {Type::Error(), nullptr};
									}
									const Type bty = Type::Bool();
									const auto [ct, cv] = eval_expr(*expr.first, &bty, env);
									(void)ct;
									if (contract_error || !cv)
										return {Type::Error(), nullptr};
									LLVMBasicBlockRef t_bb = LLVM().LLVMAppendBasicBlockInContext(
										m_context.get(), wrapper_fn, "tern.t"
									);
									LLVMBasicBlockRef f_bb = LLVM().LLVMAppendBasicBlockInContext(
										m_context.get(), wrapper_fn, "tern.f"
									);
									LLVMBasicBlockRef m_bb = LLVM().LLVMAppendBasicBlockInContext(
										m_context.get(), wrapper_fn, "tern.m"
									);
									LLVM().LLVMBuildCondBr(m_builder.get(), cv, t_bb, f_bb);
									LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), t_bb);
									const auto [tt, tv] = eval_expr(*expr.second, &ty, env);
									if (contract_error || !tv)
										return {Type::Error(), nullptr};
									LLVMBasicBlockRef t_end =
										LLVM().LLVMGetInsertBlock(m_builder.get());
									LLVM().LLVMBuildBr(m_builder.get(), m_bb);
									LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), f_bb);
									const auto [ft, fv] = eval_expr(*expr.third, &tt, env);
									(void)ft;
									if (contract_error || !fv)
										return {Type::Error(), nullptr};
									LLVMBasicBlockRef f_end =
										LLVM().LLVMGetInsertBlock(m_builder.get());
									LLVM().LLVMBuildBr(m_builder.get(), m_bb);
									LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), m_bb);
									LLVMValueRef phi = LLVM().LLVMBuildPhi(
										m_builder.get(), LowerType(tt), "tern.v"
									);
									LLVMValueRef      vals[2] = {tv, fv};
									LLVMBasicBlockRef bbs[2]  = {t_end, f_end};
									LLVM().LLVMAddIncoming(phi, vals, bbs, 2);
									return {tt, phi};
								}
							case Expr::Kind::Call:
								{
									// Unwrap pure branch hints (`likely`/`unlikely`) in contracts.
									if ((IsUnshadowedBuiltinCall(m_semantics, &expr, "likely")
									     || IsUnshadowedBuiltinCall(m_semantics, &expr, "unlikely"))
									    && expr.arguments.size() == 1 && expr.arguments[0])
									{
										return eval_expr(*expr.arguments[0], expected_ty, env);
									}
									// Support ONLY explicit scalar/enum/refinement type
									// conversions (e.g., `usize(w) * usize(h) <= dst.len`).
									// Fail closed on ALL builtins (`popcnt32`, `ctz32`, ...)
									// and arbitrary function/`spec` calls.
									if (expr.first && expr.first->kind == Expr::Kind::Name
									    && expr.arguments.size() == 1
									    && is_scalar_type_conversion(expr.first->text)
									    && m_semantics.resolved_calls.count(&expr) == 0
									    && m_semantics.functions.count(expr.first->text) == 0
									    && (ty.IsConcreteInteger() || ty.kind == Type::Kind::Enum
									        || ty == Type::Bool()))
									{
										const auto [at, av] =
											eval_expr(*expr.arguments[0], nullptr, env);
										if (contract_error || !av)
											return {Type::Error(), nullptr};
										if (!at.IsConcreteInteger() && at.kind != Type::Kind::Enum
										    && at != Type::Bool())
										{
											fail_unsupported(
												expr.span,
												"non-scalar conversion operand `" + at.ToString()
													+ "` in `--checked-exports` contract"
											);
											return {Type::Error(), nullptr};
										}
										LLVMValueRef converted =
											emit_checked_int_cast(av, at, ty, env.fail_bb);
										if (ty.kind == Type::Kind::Enum)
											emit_enum_valid(ty, converted, env.fail_bb);
										if (!ty.refinement.empty())
											check_type_refinements(
												ty, converted, nullptr, env.fail_bb
											);
										return {ty, converted};
									}
									fail_unsupported(
										expr.span,
										"function, builtin, or spec call in `requires` cannot be "
										"checked at the C boundary"
									);
									return {Type::Error(), nullptr};
								}
							default:
								fail_unsupported(
									expr.span,
									"unsupported expression construct in `--checked-exports` "
									"contract"
								);
								return {Type::Error(), nullptr};
						}
					};

					check_type_refinements = [&](const Type&       t,
					                             LLVMValueRef      val,
					                             LLVMValueRef      len_val,
					                             LLVMBasicBlockRef fail_bb)
					{
						if (contract_error)
							return;
						if (t.kind == Type::Kind::Enum && val)
							emit_enum_valid(t, val, fail_bb);
						if (!t.refinement.empty())
						{
							std::vector<const TypeAliasDecl*> chain;
							std::unordered_set<std::string>   visited;
							std::string                       cur = t.refinement;
							while (!cur.empty() && visited.insert(cur).second)
							{
								const auto ait = m_semantics.type_aliases.find(cur);
								if (ait == m_semantics.type_aliases.end())
									break;
								if (ait->second.declaration && ait->second.declaration->predicate)
									chain.push_back(ait->second.declaration);
								cur = ait->second.parent_refinement;
							}
							// Check parent refinements first, then derived refinements.
							for (auto it = chain.rbegin(); it != chain.rend() && !contract_error;
							     ++it)
							{
								EvalEnv renv;
								renv.fail_bb = fail_bb;
								if (val)
									renv.self_val = {t.WithoutRefinement(), val};
								if (len_val)
									renv.self_len = len_val;
								const Type bty = Type::Bool();
								const auto [pt, pv] =
									eval_expr(*(*it)->predicate, &bty, renv);
								(void)pt;
								if (contract_error || !pv)
									return;
								guard_cond(pv, fail_bb, "ref.ok");
							}
						}
						if (t.kind == Type::Kind::Pointer && t.element)
						{
							std::unordered_set<std::string> pseen;
							if (type_needs_value_refinement(
									type_needs_value_refinement, *t.element, pseen
								))
							{
								fail_unsupported(
									function.span,
									"raw pointer field or element with refined, enum, bool, or "
									"invariant pointee cannot be validated without length"
								);
								return;
							}
							if (val && t.element->kind != Type::Kind::Void)
							{
								const std::uint64_t p_al = checked_type_align(*t.element);
								if (p_al > 1)
								{
									LLVMValueRef p_nn = LLVM().LLVMBuildICmp(
										m_builder.get(), LLVMIntNE, val, null_ptr, "pf.nn"
									);
									LLVMValueRef p_addr = LLVM().LLVMBuildPtrToInt(
										m_builder.get(), val, ptr_int_ty, "pf.addr"
									);
									guard_aligned(p_addr, p_nn, p_al, "pf.al.ok");
								}
							}
							return;
						}
						if (t.kind == Type::Kind::Array && t.element && val)
						{
							std::unordered_set<std::string> aseen;
							if (type_needs_elem_check(type_needs_elem_check, *t.element, aseen))
							{
								if (t.array_length <= 16)
								{
									for (std::uint64_t ei = 0;
									     ei < t.array_length && !contract_error; ++ei)
									{
										LLVMValueRef ev = LLVM().LLVMBuildExtractValue(
											m_builder.get(),
											val,
											static_cast<unsigned>(ei),
											"ae"
										);
										check_type_refinements(*t.element, ev, nullptr, fail_bb);
									}
								}
								else
								{
									LLVMValueRef tmp =
										create_wrapper_entry_alloca(LowerType(t), "arr.chk");
									LLVM().LLVMBuildStore(m_builder.get(), val, tmp);
									LLVMBasicBlockRef pre_bb =
										LLVM().LLVMGetInsertBlock(m_builder.get());
									LLVMBasicBlockRef hdr_bb =
										LLVM().LLVMAppendBasicBlockInContext(
											m_context.get(), wrapper_fn, "ae.hdr"
										);
									LLVMBasicBlockRef body_bb =
										LLVM().LLVMAppendBasicBlockInContext(
											m_context.get(), wrapper_fn, "ae.body"
										);
									LLVMBasicBlockRef done_bb =
										LLVM().LLVMAppendBasicBlockInContext(
											m_context.get(), wrapper_fn, "ae.done"
										);
									LLVM().LLVMBuildBr(m_builder.get(), hdr_bb);
									LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), hdr_bb);
									LLVMValueRef idx_phi =
										LLVM().LLVMBuildPhi(m_builder.get(), i64_ty, "ae.i");
									LLVMValueRef more = LLVM().LLVMBuildICmp(
										m_builder.get(),
										LLVMIntULT,
										idx_phi,
										LLVM().LLVMConstInt(i64_ty, t.array_length, false),
										"ae.more"
									);
									LLVM().LLVMBuildCondBr(
										m_builder.get(), more, body_bb, done_bb
									);
									LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_bb);
									LLVMTypeRef  el_ll = LowerType(*t.element);
									LLVMValueRef ep = LLVM().LLVMBuildGEP2(
										m_builder.get(), el_ll, tmp, &idx_phi, 1, "ae.p"
									);
									LLVMValueRef ev = LLVM().LLVMBuildLoad2(
										m_builder.get(), el_ll, ep, "ae.v"
									);
									check_type_refinements(*t.element, ev, nullptr, fail_bb);
									if (!contract_error)
									{
										LLVMValueRef next_i = LLVM().LLVMBuildAdd(
											m_builder.get(),
											idx_phi,
											LLVM().LLVMConstInt(i64_ty, 1, false),
											"ae.next"
										);
										LLVMBasicBlockRef latch_bb =
											LLVM().LLVMGetInsertBlock(m_builder.get());
										LLVM().LLVMBuildBr(m_builder.get(), hdr_bb);
										LLVMValueRef      ivs[2] = {zero_i64, next_i};
										LLVMBasicBlockRef ibs[2] = {pre_bb, latch_bb};
										LLVM().LLVMAddIncoming(idx_phi, ivs, ibs, 2);
										LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), done_bb);
									}
								}
							}
							return;
						}
						if (t.kind == Type::Kind::Struct && val)
						{
							const auto sit = m_semantics.structs.find(t.name);
							if (sit != m_semantics.structs.end())
							{
								EvalEnv senv;
								senv.fail_bb = fail_bb;
								for (std::size_t fi = 0; fi < sit->second.fields.size(); ++fi)
								{
									const StructFieldSymbol& f = sit->second.fields[fi];
									LLVMValueRef fv = LLVM().LLVMBuildExtractValue(
										m_builder.get(), val, static_cast<unsigned>(fi), "sf"
									);
									LLVMValueRef f_len =
										f.type.kind == Type::Kind::Array
											? LLVM().LLVMConstInt(
												  i64_ty, f.type.array_length, false
											  )
											: nullptr;
									check_type_refinements(f.type, fv, f_len, fail_bb);
									senv.fields.emplace(f.name, std::make_pair(f.type, fv));
								}
								if (sit->second.declaration)
								{
									const Type bty = Type::Bool();
									for (const auto& inv: sit->second.declaration->invariants)
									{
										if (contract_error)
											return;
										const auto [it, iv] = eval_expr(*inv, &bty, senv);
										(void)it;
										if (contract_error || !iv)
											return;
										guard_cond(iv, fail_bb, "sinv.ok");
									}
								}
							}
						}
					};

					// Step 4: Validate parameter refinements, enums, `bool` memory bytes,
					//         struct invariants, `out` entry invariants, and slice elements.
					for (const CheckedParamVal& cp: checked_params)
					{
						if (contract_error)
							break;
						if (cp.sym->out || PassStructByConstPointer(symbol, *cp.sym))
						{
							std::unordered_set<std::string> seen;
							if (type_needs_elem_check(
									type_needs_elem_check, cp.sym->type, seen
								))
							{
								std::unordered_set<std::string> sseen;
								if (type_contains_secret(
										type_contains_secret, cp.sym->type, sseen
									))
								{
									fail_unsupported(
										function.span,
										std::string(
											cp.sym->out
												? "cannot emit runtime entry check on `secret` `out` parameter `"
												: "cannot emit runtime entry check on `secret` `const` struct parameter `"
										)
											+ cp.sym->name + "` in `--checked-exports`"
									);
									break;
								}
								LLVMValueRef init_val = emit_checked_mem_load(
									cp.ptr, cp.sym->type, fail_refine_bb
								);
								check_type_refinements(
									cp.sym->type, init_val, nullptr, fail_refine_bb
								);
							}
							continue;
						}
						if (cp.sym->type.kind == Type::Kind::Pointer && cp.sym->type.element)
						{
							if (cp.sym->noalias)
							{
								fail_unsupported(
									function.span,
									"`noalias` raw pointer parameter `" + cp.sym->name
										+ "` cannot have overlap validated without a length; "
										  "use a slice instead"
								);
								break;
							}
							if (!cp.sym->type.refinement.empty())
							{
								std::unordered_set<std::string> sseen;
								if (type_contains_secret(
										type_contains_secret, cp.sym->type, sseen
									))
								{
									fail_unsupported(
										function.span,
										"cannot emit runtime check on `secret` pointer `"
											+ cp.sym->name + "` in `--checked-exports`"
									);
									break;
								}
								check_type_refinements(
									cp.sym->type, cp.val, nullptr, fail_refine_bb
								);
							}
							std::unordered_set<std::string> seen;
							if (!contract_error
							    && type_needs_value_refinement(
									type_needs_value_refinement, *cp.sym->type.element, seen
								))
							{
								fail_unsupported(
									function.span,
									"raw pointer parameter `" + cp.sym->name
										+ "` with refined, enum, bool, or invariant pointee "
										  "cannot be validated without length"
								);
								break;
							}
							continue;
						}
						if (cp.sym->type.kind == Type::Kind::Slice && cp.sym->type.element)
						{
							if (!cp.sym->type.refinement.empty())
								check_type_refinements(
									cp.sym->type, nullptr, cp.len, fail_refine_bb
								);
							std::unordered_set<std::string> seen;
							if (!contract_error
							    && type_needs_elem_check(
									type_needs_elem_check, *cp.sym->type.element, seen
								))
							{
								std::unordered_set<std::string> sseen;
								if (type_contains_secret(
										type_contains_secret, *cp.sym->type.element, sseen
									))
								{
									fail_unsupported(
										function.span,
										"cannot emit runtime element branch on `secret` slice `"
											+ cp.sym->name + "` in `--checked-exports`"
									);
									break;
								}
								// Bounded runtime loop verifying every readable slice element.
								LLVMBasicBlockRef pre_bb =
									LLVM().LLVMGetInsertBlock(m_builder.get());
								LLVMBasicBlockRef hdr_bb = LLVM().LLVMAppendBasicBlockInContext(
									m_context.get(), wrapper_fn, "el.chk.hdr"
								);
								LLVMBasicBlockRef body_bb = LLVM().LLVMAppendBasicBlockInContext(
									m_context.get(), wrapper_fn, "el.chk.body"
								);
								LLVMBasicBlockRef done_bb = LLVM().LLVMAppendBasicBlockInContext(
									m_context.get(), wrapper_fn, "el.chk.done"
								);
								LLVM().LLVMBuildBr(m_builder.get(), hdr_bb);
								LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), hdr_bb);
								LLVMValueRef idx_phi =
									LLVM().LLVMBuildPhi(m_builder.get(), i64_ty, "el.i");
								LLVMValueRef more = LLVM().LLVMBuildICmp(
									m_builder.get(), LLVMIntULT, idx_phi, cp.len, "el.more"
								);
								LLVM().LLVMBuildCondBr(m_builder.get(), more, body_bb, done_bb);
								LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_bb);
								LLVMTypeRef  elem_ll = LowerType(*cp.sym->type.element);
								LLVMValueRef gep = LLVM().LLVMBuildGEP2(
									m_builder.get(), elem_ll, cp.ptr, &idx_phi, 1, "el.p"
								);
								LLVMValueRef el_val = emit_checked_mem_load(
									gep, *cp.sym->type.element, fail_refine_bb
								);
								check_type_refinements(
									*cp.sym->type.element, el_val, nullptr, fail_refine_bb
								);
								if (!contract_error)
								{
									LLVMValueRef next_i = LLVM().LLVMBuildAdd(
										m_builder.get(),
										idx_phi,
										LLVM().LLVMConstInt(i64_ty, 1, false),
										"el.next"
									);
									LLVMBasicBlockRef latch_bb =
										LLVM().LLVMGetInsertBlock(m_builder.get());
									LLVM().LLVMBuildBr(m_builder.get(), hdr_bb);
									LLVMValueRef      ivs[2] = {zero_i64, next_i};
									LLVMBasicBlockRef ibs[2] = {pre_bb, latch_bb};
									LLVM().LLVMAddIncoming(idx_phi, ivs, ibs, 2);
									LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), done_bb);
								}
							}
							continue;
						}
						{
							if (cp.sym->type.kind == Type::Kind::Enum
							    || !cp.sym->type.refinement.empty())
							{
								std::unordered_set<std::string> sseen;
								if (type_contains_secret(
										type_contains_secret, cp.sym->type, sseen
									))
								{
									fail_unsupported(
										function.span,
										"cannot emit runtime check on `secret` parameter `"
											+ cp.sym->name + "` in `--checked-exports`"
									);
									break;
								}
							}
						}
						check_type_refinements(cp.sym->type, cp.val, nullptr, fail_refine_bb);
					}

					// Step 5: Validate every `requires` precondition clause in declaration order.
					for (const auto& contract: function.contracts)
					{
						if (contract_error)
							break;
						EvalEnv penv;
						penv.fail_bb      = fail_precond_bb;
						penv.allow_params = true;
						const Type bty    = Type::Bool();
						const auto [ct, cv] = eval_expr(*contract, &bty, penv);
						(void)ct;
						if (contract_error || !cv)
							break;
						guard_cond(cv, fail_precond_bb, "req.ok");
					}

					if (contract_error)
					{
						// Keep LLVM IR well-formed if we bailed out after recording diagnostics.
						if (!IsTerminated(m_builder.get()))
							LLVM().LLVMBuildRet(
								m_builder.get(),
								LLVM().LLVMConstInt(i32_ty, kStatusPrecondition, false)
							);
						continue;
					}

					// Step 6: All boundary contracts satisfied — invoke proved zero-check kernel.
					LLVMBasicBlockRef call_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(), wrapper_fn, "call.kernel"
					);
					LLVM().LLVMBuildBr(m_builder.get(), call_bb);
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), call_bb);
					LLVMValueRef res_val = LLVM().LLVMBuildCall2(
						m_builder.get(),
						ft_it->second,
						fn_it->second,
						kernel_args.empty() ? nullptr : kernel_args.data(),
						static_cast<unsigned>(kernel_args.size()),
						has_ret ? "kernel.res" : ""
					);
					// Mirror C-ABI `signext`/`zeroext` call-site attributes matching the kernel
					// declaration (required by LLVM LangRef ABI lowering).
					if (const char* ret_ext = ExtensionAttribute(symbol.return_type))
						AddCallAttribute(res_val, LLVMAttributeReturnIndex, ret_ext);
					{
						unsigned call_idx = 0;
						for (const ParameterSymbol& parameter: symbol.parameters)
						{
							if (!parameter.out && parameter.type.kind != Type::Kind::Slice)
								if (const char* arg_ext = ExtensionAttribute(parameter.type))
									AddCallAttribute(res_val, call_idx + 1, arg_ext);
							call_idx +=
								(!parameter.out && parameter.type.kind == Type::Kind::Slice)
									? 2u
									: 1u;
						}
					}
					if (has_ret)
						LLVM().LLVMBuildStore(m_builder.get(), res_val, out_result_ptr);
					LLVM().LLVMBuildRet(
						m_builder.get(), LLVM().LLVMConstInt(i32_ty, kStatusOk, false)
					);
				}
			}

			void InitializeDebugInfo()
			{
				LLVMTypeRef i32_type = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVM().LLVMAddModuleFlag(
					m_module.get(),
					LLVMModuleFlagBehaviorWarning,
					"Dwarf Version",
					13,
					LLVM().LLVMValueAsMetadata(LLVM().LLVMConstInt(i32_type, 4, false))
				);
				LLVM().LLVMAddModuleFlag(
					m_module.get(),
					LLVMModuleFlagBehaviorWarning,
					"Debug Info Version",
					18,
					LLVM().LLVMValueAsMetadata(
						LLVM().LLVMConstInt(i32_type, LLVM().LLVMDebugMetadataVersion(), false)
					)
				);
				m_di_builder.reset(LLVM().LLVMCreateDIBuilder(m_module.get()));
				std::string directory = ".";
				std::string filename  = m_options.source_path;
				if (filename.empty() || filename.front() == '<')
					filename = m_options.module_name + ".rhn";
				else
				{
					const std::size_t slash = filename.find_last_of("/\\");
					if (slash != std::string::npos)
					{
						directory = slash == 0 ? "/" : filename.substr(0, slash);
						filename  = filename.substr(slash + 1);
					}
				}
				m_di_file = LLVM().LLVMDIBuilderCreateFile(
					m_di_builder.get(),
					filename.c_str(),
					filename.size(),
					directory.c_str(),
					directory.size()
				);
				const std::string producer = "rheniumc";
				m_di_compile_unit          = LLVM().LLVMDIBuilderCreateCompileUnit(
                    m_di_builder.get(),
                    LLVMDWARFSourceLanguageC99,
                    m_di_file,
                    producer.c_str(),
                    producer.size(),
                    m_options.EffectiveOptLevel() != OptLevel::O0 ? 1 : 0,
                    "",
                    0,
                    0,
                    "",
                    0,
                    LLVMDWARFEmissionFull,
                    0,
                    0,
                    0,
                    "",
                    0,
                    "",
                    0
                );
			}

			std::uint64_t DITypeSizeBits(const Type& type)
			{
				if (type.kind == Type::Kind::Void)
					return 0;
				return LLVM().LLVMABISizeOfType(m_target_data.get(), LowerType(type)) * 8;
			}

			LLVMMetadataRef LowerDIType(const Type& type)
			{
				if (!m_di_builder)
					return nullptr;
				const std::uint64_t ptr_bits =
					static_cast<std::uint64_t>(LLVM().LLVMPointerSize(m_target_data.get())) * 8;
				switch (type.kind)
				{
					case Type::Kind::Void: return nullptr;
					case Type::Kind::Bool:
						return LLVM().LLVMDIBuilderCreateBasicType(
							m_di_builder.get(),
							"bool",
							4,
							8,
							2,  // DW_ATE_boolean
							LLVMDIFlagZero
						);
					case Type::Kind::Integer:
						{
							const std::uint64_t bits =
								std::max<std::uint64_t>(8, DITypeSizeBits(type));
							const std::string name =
								type.name.empty() ? (type.is_signed ? "int" : "uint") : type.name;
							return LLVM().LLVMDIBuilderCreateBasicType(
								m_di_builder.get(),
								name.c_str(),
								name.size(),
								bits,
								type.is_signed ? 5 : 7,  // DW_ATE_signed / DW_ATE_unsigned
								LLVMDIFlagZero
							);
						}
					case Type::Kind::Float:
						{
							const std::string name = type.name.empty() ? "float" : type.name;
							return LLVM().LLVMDIBuilderCreateBasicType(
								m_di_builder.get(),
								name.c_str(),
								name.size(),
								type.bit_width,
								4,  // DW_ATE_float
								LLVMDIFlagZero
							);
						}
					case Type::Kind::Pointer:
						{
							LLVMMetadataRef pointee =
								type.element ? LowerDIType(*type.element) : nullptr;
							return LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								pointee,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
						}
					case Type::Kind::Slice:
						{
							LLVMMetadataRef elem_di =
								type.element ? LowerDIType(*type.element) : nullptr;
							LLVMMetadataRef ptr_di = LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								elem_di,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
							LLVMMetadataRef len_di =
								LowerDIType(Type::Integer(64, false, "usize"));
							LLVMMetadataRef members[2] = {
								LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									"ptr",
									3,
									m_di_file,
									0,
									ptr_bits,
									static_cast<std::uint32_t>(ptr_bits),
									0,
									LLVMDIFlagZero,
									ptr_di
								),
								LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									"len",
									3,
									m_di_file,
									0,
									64,
									64,
									ptr_bits,
									LLVMDIFlagZero,
									len_di
								),
							};
							const std::string sname = "slice";
							return LLVM().LLVMDIBuilderCreateStructType(
								m_di_builder.get(),
								m_di_file,
								sname.c_str(),
								sname.size(),
								m_di_file,
								0,
								ptr_bits + 64,
								static_cast<std::uint32_t>(ptr_bits),
								LLVMDIFlagZero,
								nullptr,
								members,
								2,
								0,
								nullptr,
								"",
								0
							);
						}
					case Type::Kind::DynamicArray:
						{
							LLVMMetadataRef elem_di =
								type.element ? LowerDIType(*type.element) : nullptr;
							return LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								elem_di,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
						}
					case Type::Kind::Vector:
						{
							LLVMMetadataRef elem_di =
								type.element ? LowerDIType(*type.element) : nullptr;
							LLVMMetadataRef subrange = LLVM().LLVMDIBuilderGetOrCreateSubrange(
								m_di_builder.get(),
								0,
								static_cast<std::int64_t>(type.array_length)
							);
							const std::uint64_t total_bits = DITypeSizeBits(type);
							const std::uint32_t align_bits =
								static_cast<std::uint32_t>(TypeABIAlignment(type) * 8u);
							return LLVM().LLVMDIBuilderCreateVectorType(
								m_di_builder.get(),
								total_bits,
								align_bits,
								elem_di,
								&subrange,
								1
							);
						}
					case Type::Kind::VectorMask:
						{
							LLVMMetadataRef elem_di  = LowerDIType(Type::Bool());
							LLVMMetadataRef subrange = LLVM().LLVMDIBuilderGetOrCreateSubrange(
								m_di_builder.get(),
								0,
								static_cast<std::int64_t>(type.array_length)
							);
							const std::uint64_t total_bits =
								std::max<std::uint64_t>(8, DITypeSizeBits(type));
							return LLVM().LLVMDIBuilderCreateVectorType(
								m_di_builder.get(),
								total_bits,
								static_cast<std::uint32_t>(TypeABIAlignment(type) * 8u),
								elem_di,
								&subrange,
								1
							);
						}
					case Type::Kind::Array:
						{
							LLVMMetadataRef elem_di =
								type.element ? LowerDIType(*type.element) : nullptr;
							LLVMMetadataRef subrange = LLVM().LLVMDIBuilderGetOrCreateSubrange(
								m_di_builder.get(),
								0,
								static_cast<std::int64_t>(type.array_length)
							);
							const std::uint64_t total_bits = DITypeSizeBits(type);
							const std::uint64_t elem_bits =
								type.element ? std::max<std::uint64_t>(8, DITypeSizeBits(*type.element))
								             : 8;
							return LLVM().LLVMDIBuilderCreateArrayType(
								m_di_builder.get(),
								total_bits,
								static_cast<std::uint32_t>(std::min<std::uint64_t>(elem_bits, 64)),
								elem_di,
								&subrange,
								1
							);
						}
					case Type::Kind::Enum:
						{
							const std::string cache_key = "enum:" + type.name;
							if (const auto found = m_di_types.find(cache_key);
							    found != m_di_types.end())
								return found->second;
							const std::uint64_t bits =
								std::max<std::uint64_t>(8, DITypeSizeBits(type));
							LLVMMetadataRef backing = LLVM().LLVMDIBuilderCreateBasicType(
								m_di_builder.get(),
								type.is_signed ? "int" : "uint",
								type.is_signed ? 3 : 4,
								bits,
								type.is_signed ? 5 : 7,
								LLVMDIFlagZero
							);
							std::vector<LLVMMetadataRef> enumerators;
							unsigned                     line = 0;
							if (const auto it = m_semantics.enums.find(type.name);
							    it != m_semantics.enums.end())
							{
								if (it->second.declaration)
									line = static_cast<unsigned>(
										it->second.declaration->span.begin.line
									);
								for (const auto& [cname, cval]: it->second.cases)
									enumerators.push_back(LLVM().LLVMDIBuilderCreateEnumerator(
										m_di_builder.get(),
										cname.c_str(),
										cname.size(),
										static_cast<std::int64_t>(cval),
										type.is_signed ? 0 : 1
									));
							}
							LLVMMetadataRef di = LLVM().LLVMDIBuilderCreateEnumerationType(
								m_di_builder.get(),
								m_di_file,
								type.name.c_str(),
								type.name.size(),
								m_di_file,
								line,
								bits,
								static_cast<std::uint32_t>(std::min<std::uint64_t>(bits, 64)),
								enumerators.data(),
								static_cast<unsigned>(enumerators.size()),
								backing
							);
							m_di_types.emplace(cache_key, di);
							return di;
						}
					case Type::Kind::Struct:
						{
							const std::string cache_key = "struct:" + type.name;
							if (const auto found = m_di_types.find(cache_key);
							    found != m_di_types.end())
								return found->second;
							const auto it = m_semantics.structs.find(type.name);
							if (it == m_semantics.structs.end())
								return nullptr;
							const StructSymbol& structure = it->second;
							const unsigned      line =
								structure.declaration
									? static_cast<unsigned>(structure.declaration->span.begin.line)
									: 0u;
							// Insert a replaceable forward declaration first so recursive
							// pointer structs (`struct Node { Node* next; }`) terminate cleanly.
							constexpr unsigned kDwTagStructureType = 0x13u;
							LLVMMetadataRef    temp_di =
								LLVM().LLVMDIBuilderCreateReplaceableCompositeType(
									m_di_builder.get(),
									kDwTagStructureType,
									type.name.c_str(),
									type.name.size(),
									m_di_file,
									m_di_file,
									line,
									0,
									structure.size * 8,
									static_cast<std::uint32_t>(structure.align * 8),
									LLVMDIFlagFwdDecl,
									"",
									0
								);
							m_di_types[cache_key] = temp_di;
							std::vector<LLVMMetadataRef> members;
							members.reserve(structure.fields.size());
							for (const StructFieldSymbol& field: structure.fields)
							{
								LLVMMetadataRef     ftype = LowerDIType(field.type);
								const std::uint64_t fsize = DITypeSizeBits(field.type);
								const std::uint32_t falign =
									static_cast<std::uint32_t>(
										std::max<std::uint64_t>(8, std::min<std::uint64_t>(fsize, 64))
									);
								members.push_back(LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									field.name.c_str(),
									field.name.size(),
									m_di_file,
									line,
									fsize,
									falign,
									field.offset * 8,
									LLVMDIFlagZero,
									ftype
								));
							}
							LLVMMetadataRef di = LLVM().LLVMDIBuilderCreateStructType(
								m_di_builder.get(),
								m_di_file,
								type.name.c_str(),
								type.name.size(),
								m_di_file,
								line,
								structure.size * 8,
								static_cast<std::uint32_t>(structure.align * 8),
								LLVMDIFlagZero,
								nullptr,
								members.data(),
								static_cast<unsigned>(members.size()),
								0,
								nullptr,
								"",
								0
							);
							m_di_types[cache_key] = di;
							LLVM().LLVMMetadataReplaceAllUsesWith(temp_di, di);
							return di;
						}
					case Type::Kind::Union:
						{
							const std::string cache_key = "union:" + type.name;
							if (const auto found = m_di_types.find(cache_key);
							    found != m_di_types.end())
								return found->second;
							const auto it = m_semantics.unions.find(type.name);
							if (it == m_semantics.unions.end())
								return nullptr;
							const UnionSymbol& tagged = it->second;
							const unsigned     line =
								tagged.declaration
									? static_cast<unsigned>(tagged.declaration->span.begin.line)
									: 0u;
							const std::uint32_t tag_bits =
								std::max<std::uint32_t>(8, tagged.tag_bit_width);
							const std::string tag_name = "u" + std::to_string(tag_bits);
							LLVMMetadataRef   tag_ty   = LowerDIType(
                                Type::Integer(tag_bits, false, tag_name)
                            );
							std::vector<LLVMMetadataRef> members;
							members.push_back(LLVM().LLVMDIBuilderCreateMemberType(
								m_di_builder.get(),
								m_di_file,
								"tag",
								3,
								m_di_file,
								line,
								tag_bits,
								tag_bits,
								0,
								LLVMDIFlagZero,
								tag_ty
							));
							if (tagged.payload_size > 0)
							{
								LLVMMetadataRef byte_ty = LowerDIType(Type::Integer(8, false, "u8"));
								LLVMMetadataRef subrange = LLVM().LLVMDIBuilderGetOrCreateSubrange(
									m_di_builder.get(),
									0,
									static_cast<std::int64_t>(tagged.payload_size)
								);
								LLVMMetadataRef payload_ty = LLVM().LLVMDIBuilderCreateArrayType(
									m_di_builder.get(),
									tagged.payload_size * 8,
									8,
									byte_ty,
									&subrange,
									1
								);
								members.push_back(LLVM().LLVMDIBuilderCreateMemberType(
									m_di_builder.get(),
									m_di_file,
									"payload",
									7,
									m_di_file,
									line,
									tagged.payload_size * 8,
									static_cast<std::uint32_t>(tagged.payload_align * 8),
									tagged.payload_offset * 8,
									LLVMDIFlagZero,
									payload_ty
								));
							}
							LLVMMetadataRef di = LLVM().LLVMDIBuilderCreateStructType(
								m_di_builder.get(),
								m_di_file,
								type.name.c_str(),
								type.name.size(),
								m_di_file,
								line,
								tagged.size * 8,
								static_cast<std::uint32_t>(tagged.align * 8),
								LLVMDIFlagZero,
								nullptr,
								members.data(),
								static_cast<unsigned>(members.size()),
								0,
								nullptr,
								"",
								0
							);
							m_di_types.emplace(cache_key, di);
							return di;
						}
					default: return nullptr;
				}
			}

			LLVMMetadataRef CurrentDIScope() const
			{
				for (auto it = m_scopes.rbegin(); it != m_scopes.rend(); ++it)
					if (it->di_scope)
						return it->di_scope;
				return m_current_subprogram;
			}

			LLVMMetadataRef MakeDebugLocation(const SourceSpan& span) const
			{
				if (!m_di_builder)
					return nullptr;
				LLVMMetadataRef scope = CurrentDIScope();
				if (!scope)
					return nullptr;
				const unsigned line =
					span.begin.line > 0 ? static_cast<unsigned>(span.begin.line)
					                    : m_current_function_line;
				const unsigned col =
					span.begin.column > 0 ? static_cast<unsigned>(span.begin.column) : 1u;
				return LLVM().LLVMDIBuilderCreateDebugLocation(
					m_context.get(),
					line,
					col,
					scope,
					nullptr
				);
			}

			void SetDebugLocation(const SourceSpan& span)
			{
				if (!m_di_builder)
					return;
				if (LLVMMetadataRef loc = MakeDebugLocation(span))
					LLVM().LLVMSetCurrentDebugLocation2(m_builder.get(), loc);
			}

			void EmitDebugLocalDeclare(
				const std::string& name,
				const Type&        type,
				LLVMValueRef       storage,
				const SourceSpan&  span
			)
			{
				if (!m_di_builder || !storage)
					return;
				LLVMMetadataRef scope = CurrentDIScope();
				LLVMMetadataRef ty    = LowerDIType(type);
				if (!scope || !ty)
					return;
				const unsigned line =
					span.begin.line > 0 ? static_cast<unsigned>(span.begin.line)
					                    : m_current_function_line;
				LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateAutoVariable(
					m_di_builder.get(),
					scope,
					name.c_str(),
					name.size(),
					m_di_file,
					line,
					ty,
					1,
					LLVMDIFlagZero,
					0
				);
				LLVMMetadataRef expr = LLVM().LLVMDIBuilderCreateExpression(
					m_di_builder.get(),
					nullptr,
					0
				);
				LLVMMetadataRef loc = MakeDebugLocation(span);
				LLVM().LLVMDIBuilderInsertDeclareRecordAtEnd(
					m_di_builder.get(),
					storage,
					var,
					expr,
					loc,
					LLVM().LLVMGetInsertBlock(m_builder.get())
				);
			}

			void EmitFunction(const FunctionDecl& function)
			{
				const auto symbol_it = m_semantics.functions.find(function.name);
				const auto value_it  = m_functions.find(function.name);
				if (symbol_it == m_semantics.functions.end() || value_it == m_functions.end())
					return;
				m_current_symbol        = &symbol_it->second;
				m_current_function      = value_it->second;
				m_current_function_line = function.span.begin.line > 0
				                            ? static_cast<unsigned>(function.span.begin.line)
				                            : 1u;
				if (m_di_builder)
				{
					std::vector<LLVMMetadataRef> param_types;
					param_types.push_back(LowerDIType(m_current_symbol->return_type));
					for (const ParameterSymbol& parameter: m_current_symbol->parameters)
					{
						if (parameter.out || PassParamByPointer(*m_current_symbol, parameter))
						{
							const std::uint64_t ptr_bits =
								static_cast<std::uint64_t>(
									LLVM().LLVMPointerSize(m_target_data.get())
								)
								* 8;
							param_types.push_back(LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								LowerDIType(parameter.type),
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							));
						}
						else
							param_types.push_back(LowerDIType(parameter.type));
					}
					LLVMMetadataRef sub_type = LLVM().LLVMDIBuilderCreateSubroutineType(
						m_di_builder.get(),
						m_di_file,
						param_types.data(),
						static_cast<unsigned>(param_types.size()),
						LLVMDIFlagZero
					);
					const bool is_local =
						!m_current_symbol->is_pub
						&& function.export_linkage == ExportLinkage::None
						&& function.name != "main";
					const unsigned scope_line =
						function.body && function.body->span.begin.line > 0
							? static_cast<unsigned>(function.body->span.begin.line)
							: m_current_function_line;
					const std::string linkage_name = NativeFunctionSymbolName(*m_current_symbol);
					m_current_subprogram = LLVM().LLVMDIBuilderCreateFunction(
						m_di_builder.get(),
						m_di_file,
						function.name.c_str(),
						function.name.size(),
						linkage_name.c_str(),
						linkage_name.size(),
						m_di_file,
						m_current_function_line,
						sub_type,
						is_local ? 1 : 0,
						1,
						scope_line,
						LLVMDIFlagPrototyped,
						m_options.EffectiveOptLevel() != OptLevel::O0 ? 1 : 0
					);
					LLVM().LLVMSetSubprogram(m_current_function, m_current_subprogram);
				}
				m_entry_block = LLVM().LLVMAppendBasicBlockInContext(
                    m_context.get(),
                    m_current_function,
                    "entry"
                );
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), m_entry_block);
				m_scopes.clear();
				m_local_var_symbols.clear();
				m_escaped_local_symbols.clear();
				m_mutated_local_symbols.clear();
				m_tail_slice_vars.clear();
				m_index_cursor_vars.clear();
				m_index_cursor_ptr_cmps.clear();
				m_break_targets.clear();
				m_continue_targets.clear();
				m_label_blocks.clear();
				m_label_offsets.clear();
				m_wrapping_depth             = 0;
				m_current_function_has_unsafe = m_current_symbol->is_unsafe;
				if (!m_current_function_has_unsafe && function.body)
				{
					auto has_unsafe_stmt = [&](const auto& self, const Stmt* s) -> bool
					{
						if (!s)
							return false;
						if (s->kind == Stmt::Kind::Unsafe)
							return true;
						if (self(self, s->initializer.get()) || self(self, s->iteration.get())
						    || self(self, s->then_branch.get()) || self(self, s->else_branch.get()))
							return true;
						for (const auto& sub: s->statements)
							if (self(self, sub.get()))
								return true;
						for (const auto& arm: s->arms)
							if (self(self, arm.get()))
								return true;
						return false;
					};
					m_current_function_has_unsafe =
						has_unsafe_stmt(has_unsafe_stmt, function.body.get());
				}
				// Walk function body to collect local variable symbols and any local whose address
				// or sub-slice escapes (used to preserve exact value semantics for const structs).
				CollectEscapedSymbolsInBody(
					function.body.get(),
					m_local_var_symbols,
					m_escaped_local_symbols
				);
				// Collect every local or parameter symbol mutated anywhere in the function body
				// (direct assignment, `out` argument, or escaped address).
				m_mutated_local_symbols = m_escaped_local_symbols;
				if (function.body)
				{
					auto collect_mut_expr = [&](auto&& self, const Expr* e) -> void
					{
						if (!e)
							return;
						if (e->kind == Expr::Kind::Call)
						{
							const auto rc = m_semantics.resolved_calls.find(e);
							const auto fit = (rc != m_semantics.resolved_calls.end())
							                   ? m_semantics.functions.find(rc->second)
							                   : m_semantics.functions.end();
							if (fit != m_semantics.functions.end())
							{
								const std::size_t n = std::min(
									e->arguments.size(), fit->second.parameters.size()
								);
								for (std::size_t i = 0; i < n; ++i)
									if (fit->second.parameters[i].out)
										if (const void* r =
										        CallArgRootSymbol(e->arguments[i].get()))
											m_mutated_local_symbols.insert(r);
							}
							else if (rc != m_semantics.resolved_calls.end())
							{
								for (const auto& a: e->arguments)
									if (const void* r = CallArgRootSymbol(a.get()))
										m_mutated_local_symbols.insert(r);
							}
							else
							{
								// Fail closed for builtins / unresolved calls (e.g. `mul_wide_u32`,
								// `addc_u32/u64`, `subb_u32/u64`, `clmul_u64` write through lvalue
								// arguments via `EmitAddress`): treat every argument root as
								// mutated unless the call is a pure type conversion or a direct
								// known non-lvalue-output builtin (for store builtins, still mark
								// argument 0 as mutated in case it targets a local fixed array).
								const ExpressionInfo* ci = m_semantics.Get(e);
								if (!ci || !ci->is_type_conversion)
								{
									const bool is_direct_non_mut =
										e->first && e->first->kind == Expr::Kind::Name
										&& m_semantics.Get(e->first.get()) == nullptr
										&& IsKnownNonMutatingBuiltin(e->first->text);
									if (is_direct_non_mut)
									{
										const std::string& nm = e->first->text;
										if ((nm == "store_le16" || nm == "store_le32"
										     || nm == "store_le64" || nm == "store_be16"
										     || nm == "store_be32" || nm == "store_be64"
										     || nm == "vstore" || nm == "vstore_bytes"
										     || nm == "vstore_stream" || nm == "vstore_partial")
										    && !e->arguments.empty())
										{
											if (const void* r =
											        CallArgRootSymbol(e->arguments[0].get()))
												m_mutated_local_symbols.insert(r);
										}
									}
									else
									{
										for (const auto& a: e->arguments)
											if (const void* r = CallArgRootSymbol(a.get()))
												m_mutated_local_symbols.insert(r);
									}
								}
							}
						}
						self(self, e->first.get());
						self(self, e->second.get());
						self(self, e->third.get());
						for (const auto& a: e->arguments)
							self(self, a.get());
						for (const auto& it: e->initializers)
							self(self, it.value.get());
					};
					auto collect_mut_stmt = [&](auto&& self, const Stmt* s) -> void
					{
						if (!s)
							return;
						if (s->kind == Stmt::Kind::Assignment && s->condition)
							if (const void* r = CallArgRootSymbol(s->condition.get()))
								m_mutated_local_symbols.insert(r);
						collect_mut_expr(collect_mut_expr, s->array_extent.get());
						collect_mut_expr(collect_mut_expr, s->expression.get());
						collect_mut_expr(collect_mut_expr, s->condition.get());
						self(self, s->initializer.get());
						self(self, s->iteration.get());
						self(self, s->then_branch.get());
						self(self, s->else_branch.get());
						for (const auto& sub: s->statements)
							self(self, sub.get());
						for (const auto& arm: s->arms)
							self(self, arm.get());
					};
					collect_mut_stmt(collect_mut_stmt, function.body.get());
				}
				AnalyzeTailSliceCursors(function.body.get(), m_tail_slice_vars);
				AnalyzeSliceIndexCursors(function);
				if (function.body && function.body->kind == Stmt::Kind::Block)
					for (const auto& statement: function.body->statements)
						if (statement->kind == Stmt::Kind::Label)
						{
							m_label_offsets.emplace(statement->name, statement->span.begin.offset);
							m_label_blocks.emplace(
								statement->name,
								LLVM().LLVMAppendBasicBlockInContext(
									m_context.get(),
									m_current_function,
									("label." + statement->name).c_str()
								)
							);
						}
				PushScope(function.span, m_current_subprogram);
				SetDebugLocation(function.span);

				unsigned llvm_index = 0;
				unsigned arg_index  = 0;
				m_current_sret      = nullptr;
				if (ReturnBySretPointer(*m_current_symbol))
					m_current_sret = LLVM().LLVMGetParam(m_current_function, llvm_index++);
				for (const ParameterSymbol& parameter: m_current_symbol->parameters)
				{
					++arg_index;
					Local local;
					local.type     = parameter.type;
					local.is_const = !parameter.out && parameter.type.kind == Type::Kind::Slice;
					if (parameter.out)
					{
						local.address  = LLVM().LLVMGetParam(m_current_function, llvm_index++);
						local.is_const = false;
					}
					else if (PassStructByConstPointer(*m_current_symbol, parameter))
					{
						LLVMValueRef ptr = LLVM().LLVMGetParam(m_current_function, llvm_index++);
						if (m_current_symbol->export_linkage != ExportLinkage::None)
						{
							// Foreign callers of unchecked `export c`/`export c++` functions may
							// alias a `const Struct*` with a mutable buffer parameter; copy into
							// a private stack slot on entry so value semantics and proof
							// invariants remain sound throughout the function body.
							LLVMValueRef val = LLVM().LLVMBuildLoad2(
								m_builder.get(),
								LowerType(parameter.type),
								ptr,
								parameter.name.c_str()
							);
							local.address = CreateAlloca(parameter.type, parameter.name);
							LLVM().LLVMBuildStore(m_builder.get(), val, local.address);
						}
						else
							local.address = ptr;
						local.is_const = true;
					}
					else if (PassParamByPointer(*m_current_symbol, parameter))
					{
						LLVMValueRef ptr = LLVM().LLVMGetParam(m_current_function, llvm_index++);
						LLVMValueRef val = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							LowerType(parameter.type),
							ptr,
							parameter.name.c_str()
						);
						local.address = CreateAlloca(parameter.type, parameter.name);
						LLVM().LLVMBuildStore(m_builder.get(), val, local.address);
						local.is_const = false;
					}
					else if (parameter.type.kind == Type::Kind::Slice)
					{
						local.pointer = LLVM().LLVMGetParam(m_current_function, llvm_index++);
						local.length  = LLVM().LLVMGetParam(m_current_function, llvm_index++);
					}
					else
					{
						LLVMValueRef argument =
							LLVM().LLVMGetParam(m_current_function, llvm_index++);
						local.address = CreateAlloca(parameter.type, parameter.name);
						LLVM().LLVMBuildStore(m_builder.get(), argument, local.address);
					}
					if (m_di_builder && m_current_subprogram)
					{
						const SourceSpan pspan =
							arg_index - 1 < function.parameters.size()
								? function.parameters[arg_index - 1].span
								: function.span;
						const unsigned pline =
							pspan.begin.line > 0 ? static_cast<unsigned>(pspan.begin.line)
							                     : m_current_function_line;
						LLVMMetadataRef expr = LLVM().LLVMDIBuilderCreateExpression(
							m_di_builder.get(),
							nullptr,
							0
						);
						LLVMMetadataRef loc = MakeDebugLocation(pspan);
						if (parameter.type.kind == Type::Kind::Slice && !parameter.out
						    && local.pointer)
						{
							const std::uint64_t ptr_bits =
								static_cast<std::uint64_t>(
									LLVM().LLVMPointerSize(m_target_data.get())
								)
								* 8;
							LLVMMetadataRef elem_di =
								parameter.type.element ? LowerDIType(*parameter.type.element)
								                       : nullptr;
							LLVMMetadataRef ptr_di = LLVM().LLVMDIBuilderCreatePointerType(
								m_di_builder.get(),
								elem_di,
								ptr_bits,
								static_cast<std::uint32_t>(ptr_bits),
								0,
								"",
								0
							);
							LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateParameterVariable(
								m_di_builder.get(),
								m_current_subprogram,
								parameter.name.c_str(),
								parameter.name.size(),
								arg_index,
								m_di_file,
								pline,
								ptr_di,
								1,
								LLVMDIFlagZero
							);
							LLVM().LLVMDIBuilderInsertDbgValueRecordAtEnd(
								m_di_builder.get(),
								local.pointer,
								var,
								expr,
								loc,
								m_entry_block
							);
						}
						else if (local.address)
						{
							LLVMMetadataRef pty = LowerDIType(parameter.type);
							if (pty)
							{
								LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateParameterVariable(
									m_di_builder.get(),
									m_current_subprogram,
									parameter.name.c_str(),
									parameter.name.size(),
									arg_index,
									m_di_file,
									pline,
									pty,
									1,
									LLVMDIFlagZero
								);
								LLVM().LLVMDIBuilderInsertDeclareRecordAtEnd(
									m_di_builder.get(),
									local.address,
									var,
									expr,
									loc,
									m_entry_block
								);
							}
						}
					}
					local.symbol = parameter.symbol;
					m_scopes.back().locals.emplace(parameter.name, local);
				}

				// Promote selected immutable `usize` parameter cursors to direct `gep i8`
				// pointers relative to their paired `u8[]` slice parameter.
				if (!m_index_cursor_vars.empty())
				{
					LLVMTypeRef i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
					LLVMTypeRef i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
					for (const ParameterSymbol& parameter: m_current_symbol->parameters)
					{
						if (parameter.out || !parameter.symbol)
							continue;
						const auto ic_it = m_index_cursor_vars.find(parameter.symbol);
						if (ic_it == m_index_cursor_vars.end())
							continue;
						const Local* slice_local = LookupLocalBySymbol(ic_it->second.slice_sym);
						auto         param_it    = m_scopes.back().locals.find(parameter.name);
						if (!slice_local || !slice_local->pointer || !slice_local->length
						    || param_it == m_scopes.back().locals.end()
						    || !param_it->second.address)
							continue;
						LLVMValueRef p_val = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							i64_ty,
							param_it->second.address,
							(parameter.name + ".init").c_str()
						);
						LLVMValueRef dp = LLVM().LLVMBuildGEP2(
							m_builder.get(),
							i8_ty,
							slice_local->pointer,
							&p_val,
							1,
							(parameter.name + ".dp").c_str()
						);
						Local& pl                 = param_it->second;
						pl.is_const               = true;
						pl.is_index_cursor        = true;
						pl.index_cursor_is_const  = true;
						pl.index_cursor_slice_sym = ic_it->second.slice_sym;
						pl.index_cursor_base_ptr  = slice_local->pointer;
						pl.index_cursor_len       = slice_local->length;
						pl.pointer                = dp;
						pl.address                = nullptr;
					}
				}

				if (function.body)
					EmitStatement(*function.body);
				if (!IsTerminated(m_builder.get()))
				{
					SetDebugLocation(function.span);
					if (m_current_symbol->return_type.kind == Type::Kind::Void)
						LLVM().LLVMBuildRetVoid(m_builder.get());
					else
						LLVM().LLVMBuildUnreachable(m_builder.get());
				}
				PopScope();
				if (m_di_builder)
					LLVM().LLVMSetCurrentDebugLocation2(m_builder.get(), nullptr);
				m_current_subprogram = nullptr;
				m_current_symbol     = nullptr;
				m_current_function   = nullptr;
				m_current_sret       = nullptr;
				m_entry_block        = nullptr;
			}

			unsigned TypeABIAlignment(const Type& type) const
			{
				switch (type.kind)
				{
					case Type::Kind::Bool: return 1;
					case Type::Kind::Integer:
					case Type::Kind::Enum:
						if (type.bit_width <= 8)
							return 1;
						if (type.bit_width <= 16)
							return 2;
						if (type.bit_width <= 32)
							return 4;
						if (type.bit_width <= 64)
							return 8;
						return 16;
					case Type::Kind::Float:
						if (type.bit_width <= 16)
							return 2;
						if (type.bit_width <= 32)
							return 4;
						if (type.bit_width <= 64)
							return 8;
						return 16;
					case Type::Kind::Vector:
						{
							const std::uint64_t bytes =
								type.element ? (type.array_length * type.element->bit_width) / 8u
								             : 16;
							return static_cast<unsigned>(std::min<std::uint64_t>(bytes, 64));
						}
					case Type::Kind::VectorMask:
						return static_cast<unsigned>(
							std::max<std::uint64_t>(1, (type.array_length + 7u) / 8u)
						);
					case Type::Kind::Pointer:
					case Type::Kind::Slice:
					case Type::Kind::DynamicArray: return 8;
					case Type::Kind::Array:
						return type.element ? TypeABIAlignment(*type.element) : 1;
					case Type::Kind::Struct:
						if (const auto it = m_semantics.structs.find(type.name);
						    it != m_semantics.structs.end() && it->second.align > 0)
							return static_cast<unsigned>(it->second.align);
						return 1;
					case Type::Kind::Union:
						if (const auto it = m_semantics.unions.find(type.name);
						    it != m_semantics.unions.end() && it->second.align > 0)
							return static_cast<unsigned>(it->second.align);
						return 1;
					default: return 0;
				}
			}

			LLVMValueRef CreateAlloca(const Type& type, const std::string& name)
			{
				BuilderPtr   alloca_builder(LLVM().LLVMCreateBuilderInContext(m_context.get()));
				LLVMValueRef first = LLVM().LLVMGetFirstInstruction(m_entry_block);
				if (first)
					LLVM().LLVMPositionBuilderBefore(alloca_builder.get(), first);
				else
					LLVM().LLVMPositionBuilderAtEnd(alloca_builder.get(), m_entry_block);
				LLVMValueRef alloca_inst =
					LLVM().LLVMBuildAlloca(alloca_builder.get(), LowerType(type), name.c_str());
				if (const unsigned align = TypeABIAlignment(type); align > 1)
					LLVM().LLVMSetAlignment(alloca_inst, align);
				return alloca_inst;
			}

			void DeclareAutomaticStorageRuntime()
			{
				if (m_calloc)
					return;
				LLVMTypeRef usize_type   = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef pointer_type = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
				LLVMTypeRef calloc_parameters[] = {usize_type, usize_type};
				m_calloc_type = LLVM().LLVMFunctionType(pointer_type, calloc_parameters, 2, false);
				m_calloc      = LLVM().LLVMAddFunction(m_module.get(), "calloc", m_calloc_type);
				m_free_type   = LLVM().LLVMFunctionType(
                    LLVM().LLVMVoidTypeInContext(m_context.get()),
                    &pointer_type,
                    1,
                    false
                );
				m_free       = LLVM().LLVMAddFunction(m_module.get(), "free", m_free_type);
			}

			void DeclareAbortRuntime()
			{
				if (m_abort)
					return;
				m_abort_type = LLVM().LLVMFunctionType(
					LLVM().LLVMVoidTypeInContext(m_context.get()),
					nullptr,
					0,
					false
				);
				m_abort = LLVM().LLVMAddFunction(m_module.get(), "abort", m_abort_type);
				AddAttribute(m_abort, LLVMAttributeFunctionIndex, "noreturn");
			}

			Local EmitDynamicArray(const Stmt& statement, const Type& type)
			{
				DeclareAutomaticStorageRuntime();
				Value        extent     = EmitExpression(*statement.array_extent);
				LLVMTypeRef  usize_type = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMValueRef length     = extent.value;
				if (LLVM().LLVMTypeOf(length) != usize_type)
					length = LLVM().LLVMBuildIntCast2(
						m_builder.get(),
						length,
						usize_type,
						false,
						statement.name.c_str()
					);
				const std::uint64_t abi_size = std::max<std::uint64_t>(
					1,
					LLVM().LLVMABISizeOfType(m_target_data.get(), LowerType(*type.element))
				);
				LLVMValueRef arguments[] = {
					length,
					LLVM().LLVMConstInt(usize_type, abi_size, false),
				};
				LLVMValueRef pointer = LLVM().LLVMBuildCall2(
					m_builder.get(),
					m_calloc_type,
					m_calloc,
					arguments,
					2,
					(statement.name + ".storage").c_str()
				);
				if (statement.else_branch)
				{
					AddAttribute(m_calloc, LLVMAttributeFunctionIndex, "nobuiltin");
					AddCallAttribute(pointer, LLVMAttributeFunctionIndex, "nobuiltin");
				}

				LLVMValueRef zero  = LLVM().LLVMConstInt(usize_type, 0, false);
				LLVMValueRef empty = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntEQ,
					length,
					zero,
					(statement.name + ".empty").c_str()
				);
				LLVMValueRef allocated = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntNE,
					pointer,
					LLVM().LLVMConstNull(LLVM().LLVMPointerTypeInContext(m_context.get(), 0)),
					(statement.name + ".allocated").c_str()
				);
				LLVMValueRef available = LLVM().LLVMBuildOr(
					m_builder.get(),
					empty,
					allocated,
					(statement.name + ".available").c_str()
				);
				LLVMBasicBlockRef failure = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"allocation.failed"
				);
				LLVMBasicBlockRef success = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"allocation.ready"
				);
				LLVMValueRef alloc_br =
					LLVM().LLVMBuildCondBr(m_builder.get(), available, success, failure);
				AttachBranchWeights(alloc_br, kBranchWeightHot, kBranchWeightCold);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), failure);
				if (statement.else_branch)
				{
					EmitStatement(*statement.else_branch);
					if (!IsTerminated(m_builder.get()))
						LLVM().LLVMBuildUnreachable(m_builder.get());
				}
				else
				{
					DeclareAbortRuntime();
					LLVM().LLVMBuildCall2(m_builder.get(), m_abort_type, m_abort, nullptr, 0, "");
					LLVM().LLVMBuildUnreachable(m_builder.get());
				}
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), success);

				m_scopes.back().cleanups.push_back(
					Cleanup{Cleanup::Kind::Free, pointer, nullptr, statement.span.begin.offset}
				);
				Local local;
				local.type     = type;
				local.pointer  = pointer;
				local.length   = length;
				local.is_const = false;
				return local;
			}

			void EmitFree(LLVMValueRef pointer)
			{
				DeclareAutomaticStorageRuntime();
				LLVM().LLVMBuildCall2(m_builder.get(), m_free_type, m_free, &pointer, 1, "");
			}

			void EmitCleanup(const Cleanup& cleanup)
			{
				if (cleanup.kind == Cleanup::Kind::Free)
					EmitFree(cleanup.pointer);
				else if (cleanup.defer_body && !IsTerminated(m_builder.get()))
				{
					const std::uint32_t saved_wrapping = m_wrapping_depth;
					m_wrapping_depth                   = cleanup.wrapping_depth;
					EmitStatement(*cleanup.defer_body);
					m_wrapping_depth = saved_wrapping;
				}
			}

			void EmitCleanupsToDepth(std::size_t depth)
			{
				std::vector<Cleanup> pending;
				for (std::size_t index = m_scopes.size(); index > depth; --index)
				{
					const auto& cleanups = m_scopes[index - 1].cleanups;
					pending.insert(pending.end(), cleanups.rbegin(), cleanups.rend());
				}
				for (const Cleanup& cleanup: pending)
					EmitCleanup(cleanup);
			}

			void EmitGotoCleanups(std::size_t target_offset)
			{
				std::vector<Cleanup> pending;
				for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
				{
					const bool target_in_scope = scope->span.begin.offset <= target_offset
					                          && target_offset < scope->span.end.offset;
					for (auto cleanup = scope->cleanups.rbegin(); cleanup != scope->cleanups.rend();
					     ++cleanup)
						if (!target_in_scope || cleanup->declaration_offset > target_offset)
							pending.push_back(*cleanup);
				}
				for (const Cleanup& cleanup: pending)
					EmitCleanup(cleanup);
			}

			void EmitStatement(const Stmt& statement)
			{
				if (IsTerminated(m_builder.get()) && statement.kind != Stmt::Kind::Label)
					return;
				SetDebugLocation(statement.span);
				switch (statement.kind)
				{
					case Stmt::Kind::Block:
						PushScope(statement.span);
						for (std::size_t si = 0; si < statement.statements.size(); ++si)
						{
							const auto& child = statement.statements[si];
							if (IsTerminated(m_builder.get()) && child->kind != Stmt::Kind::Label)
								continue;
							if (si + 1 < statement.statements.size() && child
							    && statement.statements[si + 1]
							    && TryEmitPairedU32Store64(
									*child, *statement.statements[si + 1]
								))
							{
								++si;
								continue;
							}
							EmitStatement(*child);
						}
						PopScope();
						break;
					case Stmt::Kind::Variable:
						{
							Type type = ResolveStatementType(statement);
							if (type.kind == Type::Kind::DynamicArray)
							{
								Local dyn = EmitDynamicArray(statement, type);
								if (m_di_builder && dyn.pointer)
								{
									LLVMMetadataRef scope = CurrentDIScope();
									LLVMMetadataRef ty    = LowerDIType(type);
									if (scope && ty)
									{
										const unsigned line =
											statement.span.begin.line > 0
												? static_cast<unsigned>(statement.span.begin.line)
												: m_current_function_line;
										LLVMMetadataRef var = LLVM().LLVMDIBuilderCreateAutoVariable(
											m_di_builder.get(),
											scope,
											statement.name.c_str(),
											statement.name.size(),
											m_di_file,
											line,
											ty,
											1,
											LLVMDIFlagZero,
											0
										);
										LLVMMetadataRef expr = LLVM().LLVMDIBuilderCreateExpression(
											m_di_builder.get(),
											nullptr,
											0
										);
										LLVM().LLVMDIBuilderInsertDbgValueRecordAtEnd(
											m_di_builder.get(),
											dyn.pointer,
											var,
											expr,
											MakeDebugLocation(statement.span),
											LLVM().LLVMGetInsertBlock(m_builder.get())
										);
									}
								}
								dyn.symbol                             = static_cast<const void*>(&statement);
								m_scopes.back().locals[statement.name] = dyn;
								break;
							}
							const void* var_sym = static_cast<const void*>(&statement);
							if (m_tail_slice_vars.count(var_sym) != 0 && statement.expression)
							{
								Value        initializer = EmitExpression(*statement.expression);
								LLVMValueRef init_ptr    = SequencePointer(initializer);
								LLVMValueRef init_len    = SequenceLength(initializer);
								if (init_ptr && init_len)
								{
									LLVMTypeRef i8_ty =
										LLVM().LLVMInt8TypeInContext(m_context.get());
									Local local;
									local.type            = type;
									local.symbol          = var_sym;
									local.is_const        = false;
									local.is_tail_slice   = true;
									local.tail_symbol     = var_sym;
									local.address         = CreateAlloca(
                                        Type::Pointer(*type.element, type.is_const),
                                        statement.name + ".ptr"
                                    );
									local.tail_init_ptr   = init_ptr;
									local.tail_init_len   = init_len;
									local.tail_end_ptr    = BuildInBoundsNUWGEP2(
                                        i8_ty,
                                        init_ptr,
                                        &init_len,
                                        1,
                                        (statement.name + ".end").c_str()
                                    );
									local.tail_init_store = LLVM().LLVMBuildStore(
										m_builder.get(),
										init_ptr,
										local.address
									);
									m_scopes.back().locals[statement.name] = std::move(local);
									break;
								}
							}
							if (const auto ic_it = m_index_cursor_vars.find(var_sym);
							    ic_it != m_index_cursor_vars.end() && statement.expression)
							{
								const Local* slice_local =
									LookupLocalBySymbol(ic_it->second.slice_sym);
								if (slice_local && slice_local->pointer && slice_local->length)
								{
									LLVMTypeRef i8_ty =
										LLVM().LLVMInt8TypeInContext(m_context.get());
									LLVMValueRef dp = TryEmitIndexCursorPtrExpr(
										*statement.expression, ic_it->second.slice_sym
									);
									if (!dp)
									{
										Value init_v = EmitExpression(*statement.expression);
										LLVMValueRef init_i64 =
											MaterializeValue(init_v, type, statement.expression->span);
										if (init_i64)
											dp = LLVM().LLVMBuildGEP2(
												m_builder.get(),
												i8_ty,
												slice_local->pointer,
												&init_i64,
												1,
												(statement.name + ".dp.init").c_str()
											);
									}
									if (dp)
									{
										Local local;
										local.type                   = type;
										local.symbol                 = var_sym;
										local.is_const               = statement.is_const;
										local.is_index_cursor        = true;
										local.index_cursor_is_const  = ic_it->second.is_const_derived;
										local.index_cursor_slice_sym = ic_it->second.slice_sym;
										local.index_cursor_base_ptr  = slice_local->pointer;
										local.index_cursor_len       = slice_local->length;
										if (ic_it->second.is_const_derived)
										{
											local.pointer = dp;
											local.address = nullptr;
										}
										else
										{
											local.address = CreateAlloca(
												Type::Pointer(Type::Integer(8, false, "u8"), false),
												statement.name + ".dp"
											);
											LLVM().LLVMBuildStore(m_builder.get(), dp, local.address);
										}
										m_scopes.back().locals[statement.name] = std::move(local);
										break;
									}
								}
							}
							Local local;
							local.type     = type;
							local.symbol   = var_sym;
							local.is_const = statement.is_const;
							if (statement.is_const && statement.expression)
							{
								local.const_init_expr        = statement.expression.get();
								local.const_init_in_wrapping = (m_wrapping_depth != 0);
							}
							if (statement.is_const && statement.expression
							    && type.IsConcreteInteger() && !type.is_signed && !type.is_secret
							    && type.bit_width == 64)
								local.const_u64_value =
									TryEvalPureUnsignedConst(statement.expression.get());
							local.address  = CreateAlloca(type, statement.name);
							EmitDebugLocalDeclare(statement.name, type, local.address, statement.span);
							if (statement.expression)
							{
								Value initializer = EmitExpression(*statement.expression);
								EmitStoreValue(
									local.address,
									initializer,
									type,
									statement.expression->span
								);
							}
							else
								EmitZeroMemory(local.address, LowerType(type));
							m_scopes.back().locals[statement.name] = local;
							break;
						}
					case Stmt::Kind::Expression:
						if (statement.expression)
						{
							const ExpressionInfo* expr_info =
								m_semantics.Get(statement.expression.get());
							if (statement.expression->kind == Expr::Kind::Call && expr_info
							    && expr_info->symbol)
							{
								const auto* decl =
									static_cast<const FunctionDecl*>(expr_info->symbol);
								if (decl && (decl->is_lemma || decl->is_spec))
									break;
							}
							EmitExpression(*statement.expression);
						}
						break;
					case Stmt::Kind::Assignment:
						{
							if (statement.operation == "=" && statement.condition
							    && statement.condition->kind == Expr::Kind::Name
							    && statement.condition->text == "_")
							{
								if (statement.expression)
									EmitExpression(*statement.expression);
								break;
							}
							if (statement.condition && statement.condition->kind == Expr::Kind::Name)
							{
								const ExpressionInfo* lhs_ei =
									m_semantics.Get(statement.condition.get());
								const Local* tail_local = LookupLocal(
									statement.condition->text,
									lhs_ei ? lhs_ei->symbol : nullptr
								);
								if (tail_local && tail_local->is_tail_slice && tail_local->address
								    && IsTailSliceSelfAssign(statement, tail_local->tail_symbol))
								{
									Value step_val =
										EmitExpression(*statement.expression->second->first);
									LLVMTypeRef usize_ty =
										LLVM().LLVMInt64TypeInContext(m_context.get());
									LLVMValueRef step_i64 = step_val.value;
									if (step_i64
									    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(step_i64))
									           == LLVMIntegerTypeKind
									    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(step_i64))
									           != 64)
										step_i64 = LLVM().LLVMBuildIntCast2(
											m_builder.get(),
											step_i64,
											usize_ty,
											false,
											"tail.step"
										);
									LLVMTypeRef ptr_ty =
										LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
									LLVMTypeRef i8_ty =
										LLVM().LLVMInt8TypeInContext(m_context.get());
									LLVMValueRef cur_ptr = LLVM().LLVMBuildLoad2(
										m_builder.get(),
										ptr_ty,
										tail_local->address,
										"tail.cur"
									);
									LLVMValueRef next_ptr = BuildInBoundsNUWGEP2(
										i8_ty,
										cur_ptr,
										&step_i64,
										1,
										"tail.next"
									);
									LLVM().LLVMBuildStore(
										m_builder.get(),
										next_ptr,
										tail_local->address
									);
									break;
								}
								if (tail_local && tail_local->is_index_cursor
								    && !tail_local->index_cursor_is_const && tail_local->address)
								{
									LLVMTypeRef ptr_ty =
										LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
									LLVMTypeRef i8_ty =
										LLVM().LLVMInt8TypeInContext(m_context.get());
									LLVMTypeRef i64_ty =
										LLVM().LLVMInt64TypeInContext(m_context.get());
									LLVMValueRef next_dp = nullptr;
									if (statement.operation == "=" && statement.expression)
									{
										next_dp = TryEmitIndexCursorPtrExpr(
											*statement.expression,
											tail_local->index_cursor_slice_sym
										);
										if (!next_dp)
										{
											Value rhs_v = EmitExpression(*statement.expression);
											LLVMValueRef rhs_i64 = MaterializeValue(
												rhs_v,
												tail_local->type,
												statement.expression->span
											);
											if (rhs_i64)
												next_dp = LLVM().LLVMBuildGEP2(
													m_builder.get(),
													i8_ty,
													tail_local->index_cursor_base_ptr,
													&rhs_i64,
													1,
													"idxcur.set"
												);
										}
									}
									else if (statement.operation == "++"
									         || statement.operation == "--")
									{
										LLVMValueRef cur_dp = LLVM().LLVMBuildLoad2(
											m_builder.get(),
											ptr_ty,
											tail_local->address,
											"idxcur.cur"
										);
										LLVMValueRef step = LLVM().LLVMConstInt(
											i64_ty,
											statement.operation == "++"
												? std::uint64_t{1}
												: ~std::uint64_t{0},
											false
										);
										next_dp = LLVM().LLVMBuildGEP2(
											m_builder.get(),
											i8_ty,
											cur_dp,
											&step,
											1,
											"idxcur.step"
										);
									}
									else if ((statement.operation == "+="
									          || statement.operation == "-=")
									         && statement.expression)
									{
										LLVMValueRef cur_dp = LLVM().LLVMBuildLoad2(
											m_builder.get(),
											ptr_ty,
											tail_local->address,
											"idxcur.cur"
										);
										Value rhs_v = EmitExpression(*statement.expression);
										LLVMValueRef step = MaterializeValue(
											rhs_v,
											tail_local->type,
											statement.expression->span
										);
										if (step)
										{
											if (statement.operation == "-=")
												step = LLVM().LLVMBuildNeg(
													m_builder.get(), step, "idxcur.neg"
												);
											next_dp = LLVM().LLVMBuildGEP2(
												m_builder.get(),
												i8_ty,
												cur_dp,
												&step,
												1,
												"idxcur.adv"
											);
										}
									}
									if (next_dp)
									{
										LLVM().LLVMBuildStore(
											m_builder.get(),
											next_dp,
											tail_local->address
										);
										break;
									}
								}
							}
							if (statement.condition && statement.condition->kind == Expr::Kind::Index
							    && statement.condition->first && statement.condition->second)
							{
								const ExpressionInfo* base_info =
									m_semantics.Get(statement.condition->first.get());
								if (base_info
								    && (base_info->type.IsVector()
								        || base_info->type.IsVectorMask()))
								{
									LLVMValueRef vec_addr =
										EmitAddress(*statement.condition->first);
									const ExpressionInfo* lane_info =
										m_semantics.Get(statement.condition.get());
									if (!vec_addr || !lane_info)
										break;
									LLVMTypeRef  vec_ty  = LowerType(base_info->type);
									Value        idx_val = EmitExpression(*statement.condition->second);
									LLVMTypeRef  i32_ty  = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
									LLVMValueRef idx32   = LLVM().LLVMBuildIntCast2(
                                        m_builder.get(),
                                        idx_val.value,
                                        i32_ty,
                                        false,
                                        "vec.idx"
                                    );
									LLVMValueRef new_lane = nullptr;
									if (statement.operation == "++" || statement.operation == "--")
									{
										LLVMValueRef old_vec = LLVM().LLVMBuildLoad2(
											m_builder.get(),
											vec_ty,
											vec_addr,
											"vec.load"
										);
										LLVMValueRef old_lane = LLVM().LLVMBuildExtractElement(
											m_builder.get(),
											old_vec,
											idx32,
											"vec.lane.old"
										);
										LLVMValueRef one = LLVM().LLVMConstInt(
											LowerType(lane_info->type),
											1,
											false
										);
										new_lane = EmitIntegerOperation(
											statement.operation == "++" ? "+" : "-",
											old_lane,
											one,
											lane_info->type,
											"vec.lane.step"
										);
									}
									else
									{
										LLVMValueRef old_lane = nullptr;
										if (statement.operation != "=")
										{
											LLVMValueRef old_vec = LLVM().LLVMBuildLoad2(
												m_builder.get(),
												vec_ty,
												vec_addr,
												"vec.load"
											);
											old_lane = LLVM().LLVMBuildExtractElement(
												m_builder.get(),
												old_vec,
												idx32,
												"vec.lane.old"
											);
										}
										Value        rhs = EmitExpression(*statement.expression);
										LLVMValueRef rhs_v = MaterializeValue(
											rhs,
											lane_info->type,
											statement.expression->span
										);
										if (!rhs_v)
											break;
										new_lane = rhs_v;
										if (statement.operation != "=")
										{
											const std::string op = statement.operation.substr(
												0,
												statement.operation.size() - 1
											);
											new_lane =
												lane_info->type.IsConcreteFloat()
													? EmitFloatingOperation(
														  op,
														  old_lane,
														  rhs_v,
														  "vec.lane.val"
													  )
													: EmitIntegerOperation(
														  op,
														  old_lane,
														  rhs_v,
														  lane_info->type,
														  "vec.lane.val"
													  );
										}
									}
									// Reload the vector AFTER index & RHS evaluation so writes
									// to other lanes by intervening calls are preserved.
									LLVMValueRef fresh_vec = LLVM().LLVMBuildLoad2(
										m_builder.get(),
										vec_ty,
										vec_addr,
										"vec.reload"
									);
									LLVMValueRef updated = LLVM().LLVMBuildInsertElement(
										m_builder.get(),
										fresh_vec,
										new_lane,
										idx32,
										"vec.insert"
									);
									LLVM().LLVMBuildStore(m_builder.get(), updated, vec_addr);
									break;
								}
							}
							LLVMValueRef          address = EmitAddress(*statement.condition);
							const ExpressionInfo* target_info =
								m_semantics.Get(statement.condition.get());
							if (!address || !target_info)
								break;
							if (statement.operation == "++" || statement.operation == "--")
							{
								LLVMValueRef left = LLVM().LLVMBuildLoad2(
									m_builder.get(),
									LowerType(target_info->type),
									address,
									"step.old"
								);
								LLVMValueRef one =
									LLVM().LLVMConstInt(LowerType(target_info->type), 1, false);
								LLVMValueRef value = EmitIntegerOperation(
									statement.operation == "++" ? "+" : "-",
									left,
									one,
									target_info->type,
									"step.value"
								);
								LLVM().LLVMBuildStore(m_builder.get(), value, address);
								break;
							}
							Value      right = EmitExpression(*statement.expression);
							if (statement.operation == "=")
							{
								EmitStoreValue(
									address,
									right,
									target_info->type,
									statement.expression->span
								);
								break;
							}
							const bool shift_assign =
								statement.operation == "<<=" || statement.operation == ">>=";
							LLVMValueRef right_value = MaterializeValue(
								right,
								shift_assign ? right.type : target_info->type,
								statement.expression->span
							);
							if (!right_value)
								break;
							LLVMValueRef value = right_value;
							{
								LLVMValueRef left = LLVM().LLVMBuildLoad2(
									m_builder.get(),
									LowerType(target_info->type),
									address,
									"assign.old"
								);
								const std::string operation =
									statement.operation.substr(0, statement.operation.size() - 1);
								value = (target_info->type.IsConcreteFloat()
								         || target_info->type.IsFloatVector())
								          ? EmitFloatingOperation(
												operation,
												left,
												value,
												"assign.value"
											)
								          : EmitIntegerOperation(
												operation,
												left,
												value,
												target_info->type,
												"assign.value"
											);
							}
							LLVM().LLVMBuildStore(m_builder.get(), value, address);
							break;
						}
					case Stmt::Kind::Return:
						if (statement.expression
						    && m_current_symbol->return_type.kind != Type::Kind::Void)
						{
							Value value = EmitExpression(*statement.expression);
							if (m_current_sret)
							{
								EmitStoreValue(
									m_current_sret,
									value,
									m_current_symbol->return_type,
									statement.expression->span
								);
								EmitCleanupsToDepth(0);
								LLVM().LLVMBuildRetVoid(m_builder.get());
							}
							else if (LLVMValueRef materialized = MaterializeValue(
										 value,
										 m_current_symbol->return_type,
										 statement.expression->span
									 ))
							{
								EmitCleanupsToDepth(0);
								LLVM().LLVMBuildRet(m_builder.get(), materialized);
							}
						}
						else
						{
							if (statement.expression)
								EmitExpression(*statement.expression);
							EmitCleanupsToDepth(0);
							LLVM().LLVMBuildRetVoid(m_builder.get());
						}
						break;
					case Stmt::Kind::If: EmitIf(statement); break;
					case Stmt::Kind::While: EmitWhile(statement); break;
					case Stmt::Kind::RangeFor: EmitRangeFor(statement); break;
					case Stmt::Kind::CFor: EmitCFor(statement); break;
					case Stmt::Kind::Match: EmitMatch(statement); break;
					case Stmt::Kind::Break:
						if (!m_break_targets.empty())
						{
							EmitCleanupsToDepth(m_break_targets.back().scope_depth);
							LLVM().LLVMBuildBr(m_builder.get(), m_break_targets.back().block);
						}
						break;
					case Stmt::Kind::Continue:
						if (!m_continue_targets.empty())
						{
							EmitCleanupsToDepth(m_continue_targets.back().scope_depth);
							LLVMValueRef cont_br = LLVM().LLVMBuildBr(
								m_builder.get(),
								m_continue_targets.back().block
							);
							if (m_continue_targets.back().loop_md)
								AttachLoopMetadata(cont_br, m_continue_targets.back().loop_md);
						}
						break;
					case Stmt::Kind::Goto:
						if (const auto target = m_label_blocks.find(statement.name);
						    target != m_label_blocks.end())
						{
							EmitGotoCleanups(m_label_offsets.at(statement.name));
							LLVM().LLVMBuildBr(m_builder.get(), target->second);
						}
						else
							AddError(
								statement.name_span,
								"unknown goto target `" + statement.name + "`"
							);
						break;
					case Stmt::Kind::Label:
						if (const auto target = m_label_blocks.find(statement.name);
						    target != m_label_blocks.end())
						{
							if (!IsTerminated(m_builder.get()))
								LLVM().LLVMBuildBr(m_builder.get(), target->second);
							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), target->second);
						}
						else
							AddError(statement.name_span, "unknown label `" + statement.name + "`");
						break;
					case Stmt::Kind::Wrapping:
						++m_wrapping_depth;
						if (statement.then_branch)
							EmitStatement(*statement.then_branch);
						--m_wrapping_depth;
						break;
					case Stmt::Kind::Unsafe:
						if (statement.then_branch)
							EmitStatement(*statement.then_branch);
						break;
					case Stmt::Kind::Defer:
						if (!m_scopes.empty() && statement.then_branch)
							m_scopes.back().cleanups.push_back(
								Cleanup{
									Cleanup::Kind::Defer,
									nullptr,
									statement.then_branch.get(),
									statement.span.begin.offset,
									m_wrapping_depth,
								}
							);
						break;
					case Stmt::Kind::Assert: break;
				}
			}

			bool IsLargeAggregate(const Type& type)
			{
				if (type.kind != Type::Kind::Array && type.kind != Type::Kind::Struct
				    && type.kind != Type::Kind::Union)
					return false;
				return LLVM().LLVMABISizeOfType(m_target_data.get(), LowerType(type)) > 32;
			}

			void EmitZeroMemory(LLVMValueRef ptr, LLVMTypeRef ll_type)
			{
				const std::uint64_t abi_size =
					LLVM().LLVMABISizeOfType(m_target_data.get(), ll_type);
				if (abi_size > 32)
				{
					const unsigned align =
						LLVM().LLVMABIAlignmentOfType(m_target_data.get(), ll_type);
					LLVM().LLVMBuildMemSet(
						m_builder.get(),
						ptr,
						LLVM().LLVMConstInt(
							LLVM().LLVMInt8TypeInContext(m_context.get()),
							0,
							false
						),
						LLVM().LLVMConstInt(
							LLVM().LLVMInt64TypeInContext(m_context.get()),
							abi_size,
							false
						),
						align > 0 ? align : 1
					);
					return;
				}
				LLVM().LLVMBuildStore(m_builder.get(), LLVM().LLVMConstNull(ll_type), ptr);
			}

			void EmitStoreValue(
				LLVMValueRef      dst_ptr,
				const Value&      src,
				const Type&       expected,
				const SourceSpan& span
			)
			{
				if (!src.value && src.address && src.type == expected
				    && (expected.kind == Type::Kind::Array || expected.kind == Type::Kind::Struct
				        || expected.kind == Type::Kind::Union))
				{
					LLVMTypeRef         ll_type = LowerType(expected);
					const std::uint64_t abi_size =
						LLVM().LLVMABISizeOfType(m_target_data.get(), ll_type);
					if (abi_size > 32)
					{
						const unsigned align =
							LLVM().LLVMABIAlignmentOfType(m_target_data.get(), ll_type);
						const unsigned eff_align = align > 0 ? align : 1;
						LLVM().LLVMBuildMemMove(
							m_builder.get(),
							dst_ptr,
							eff_align,
							src.address,
							eff_align,
							LLVM().LLVMConstInt(
								LLVM().LLVMInt64TypeInContext(m_context.get()),
								abi_size,
								false
							)
						);
						return;
					}
				}
				if (LLVMValueRef val = MaterializeValue(src, expected, span))
					LLVM().LLVMBuildStore(m_builder.get(), val, dst_ptr);
			}

			LLVMValueRef MaterializeValue(
				const Value&      value,
				const Type&       expected,
				const SourceSpan& span
			)
			{
				if (expected.kind == Type::Kind::Slice)
				{
					if (value.type.kind == Type::Kind::Slice && value.value
					    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(value.value))
					           == LLVMStructTypeKind)
						return value.value;
					LLVMValueRef ptr = SequencePointer(value);
					LLVMValueRef len = SequenceLength(value);
					if (ptr && len)
						return PackSlice(ptr, len);
					if (value.address)
						return LLVM().LLVMBuildLoad2(
							m_builder.get(),
							SliceStructType(),
							value.address,
							"slice.value"
						);
					AddError(span, "cannot materialize slice value for native lowering");
					return nullptr;
				}
				if (value.value)
					return value.value;
				if ((expected.kind == Type::Kind::Array || expected.kind == Type::Kind::Struct
				     || expected.kind == Type::Kind::Union)
				    && value.address)
					return LLVM().LLVMBuildLoad2(
						m_builder.get(),
						LowerType(expected),
						value.address,
						expected.kind == Type::Kind::Struct  ? "struct.value"
						: expected.kind == Type::Kind::Union ? "union.value"
						                                     : "array.value"
					);
				AddError(span, "cannot materialize expression value for native lowering");
				return nullptr;
			}

			bool ExprContainsExplicitBranchHint(const Expr* expr) const
			{
				if (!expr)
					return false;
				if (IsHintCall(expr, "likely") || IsHintCall(expr, "unlikely"))
					return true;
				if (ExprContainsExplicitBranchHint(expr->first.get())
				    || ExprContainsExplicitBranchHint(expr->second.get())
				    || ExprContainsExplicitBranchHint(expr->third.get()))
					return true;
				for (const auto& a: expr->arguments)
					if (ExprContainsExplicitBranchHint(a.get()))
						return true;
				return false;
			}

			bool ExprUnconditionallyCallsCold(const Expr* expr) const
			{
				if (!expr)
					return false;
				if (expr->kind == Expr::Kind::Binary
				    && (expr->text == "&&" || expr->text == "||"))
					return ExprUnconditionallyCallsCold(expr->first.get());
				if (expr->kind == Expr::Kind::Conditional)
					return ExprUnconditionallyCallsCold(expr->first.get());
				if (expr->kind == Expr::Kind::Call)
				{
					if (const auto rc = m_semantics.resolved_calls.find(expr);
					    rc != m_semantics.resolved_calls.end())
					{
						const auto fit = m_semantics.functions.find(rc->second);
						if (fit != m_semantics.functions.end() && fit->second.declaration
						    && fit->second.declaration->is_cold)
							return true;
					}
					for (const auto& a: expr->arguments)
						if (ExprUnconditionallyCallsCold(a.get()))
							return true;
					return false;
				}
				if (ExprUnconditionallyCallsCold(expr->first.get())
				    || ExprUnconditionallyCallsCold(expr->second.get())
				    || ExprUnconditionallyCallsCold(expr->third.get()))
					return true;
				for (const auto& it: expr->initializers)
					if (ExprUnconditionallyCallsCold(it.value.get()))
						return true;
				return false;
			}

			bool StmtUnconditionallyCallsCold(const Stmt* stmt) const
			{
				if (!stmt)
					return false;
				switch (stmt->kind)
				{
					case Stmt::Kind::Block:
						for (const auto& child: stmt->statements)
						{
							if (!child)
								continue;
							if (StmtUnconditionallyCallsCold(child.get()))
								return true;
							// Stop at any control-flow branch, loop, or jump so we only match
							// straight-line unconditional cold calls.
							if (child->kind == Stmt::Kind::If || child->kind == Stmt::Kind::While
							    || child->kind == Stmt::Kind::CFor
							    || child->kind == Stmt::Kind::RangeFor
							    || child->kind == Stmt::Kind::Match
							    || child->kind == Stmt::Kind::Return
							    || child->kind == Stmt::Kind::Break
							    || child->kind == Stmt::Kind::Continue
							    || child->kind == Stmt::Kind::Goto)
								return false;
						}
						return false;
					case Stmt::Kind::Expression:
					case Stmt::Kind::Return:
						return ExprUnconditionallyCallsCold(stmt->expression.get());
					case Stmt::Kind::Variable:
						return ExprUnconditionallyCallsCold(stmt->expression.get());
					case Stmt::Kind::Assignment:
						return ExprUnconditionallyCallsCold(stmt->condition.get())
						    || ExprUnconditionallyCallsCold(stmt->expression.get());
					default: return false;
				}
			}

			bool StmtUnconditionallyExitsLoop(const Stmt* stmt) const
			{
				if (!stmt)
					return false;
				switch (stmt->kind)
				{
					case Stmt::Kind::Break:
					case Stmt::Kind::Return: return true;
					case Stmt::Kind::Block:
						for (const auto& child: stmt->statements)
							if (StmtUnconditionallyExitsLoop(child.get()))
								return true;
						return false;
					case Stmt::Kind::If:
						return stmt->then_branch && stmt->else_branch
						    && StmtUnconditionallyExitsLoop(stmt->then_branch.get())
						    && StmtUnconditionallyExitsLoop(stmt->else_branch.get());
					default: return false;
				}
			}

			void EmitIf(const Stmt& statement)
			{
				if (const auto static_cond = TryEvalStaticTargetBool(statement.condition.get()))
				{
					if (*static_cond)
					{
						if (statement.then_branch)
							EmitStatement(*statement.then_branch);
					}
					else if (statement.else_branch)
					{
						EmitStatement(*statement.else_branch);
					}
					return;
				}
				LLVMBasicBlockRef then_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"if.then"
				);
				LLVMBasicBlockRef else_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"if.else"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"if.end"
				);
				BranchHint auto_hint = BranchHint::None;
				const ExpressionInfo* cond_info = m_semantics.Get(statement.condition.get());
				if ((!cond_info || !cond_info->type.is_secret)
				    && !ExprContainsExplicitBranchHint(statement.condition.get()))
				{
					const bool then_cold =
						StmtUnconditionallyCallsCold(statement.then_branch.get());
					const bool else_cold =
						StmtUnconditionallyCallsCold(statement.else_branch.get());
					if (then_cold != else_cold)
						auto_hint = then_cold ? BranchHint::Unlikely : BranchHint::Likely;
				}
				EmitBranchOnBool(*statement.condition, then_block, else_block, auto_hint);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), then_block);
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), else_block);
				if (statement.else_branch)
					EmitStatement(*statement.else_branch);
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
			}

			void EmitWhile(const Stmt& statement)
			{
				if (const auto static_cond = TryEvalStaticTargetBool(statement.condition.get());
				    static_cond && !*static_cond)
					return;
				LLVMBasicBlockRef condition_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.cond"
				);
				LLVMBasicBlockRef body_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.body"
				);
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"while.end"
				);
				LLVMMetadataRef loop_md =
					statement.no_unroll ? CreateNoUnrollLoopMetadata() : nullptr;
				LLVM().LLVMBuildBr(m_builder.get(), condition_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
				EmitBranchOnBool(*statement.condition, body_block, end_block, BranchHint::None);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				m_break_targets.push_back(BranchTarget{end_block, m_scopes.size(), nullptr});
				m_continue_targets.push_back(
					BranchTarget{condition_block, m_scopes.size(), loop_md}
				);
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				if (!IsTerminated(m_builder.get()))
				{
					LLVMValueRef latch_br = LLVM().LLVMBuildBr(m_builder.get(), condition_block);
					if (loop_md)
						AttachLoopMetadata(latch_br, loop_md);
				}
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
			}

			void EmitRangeFor(const Stmt& statement)
			{
				Value        sequence = EmitExpression(*statement.expression);
				LLVMValueRef length   = SequenceLength(sequence);
				LLVMValueRef pointer  = SequencePointer(sequence);
				if (!length || !pointer)
					return;
				const Type   element_type = *sequence.type.element;
				LLVMTypeRef  i64_ty       = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMValueRef zero         = LLVM().LLVMConstInt(i64_ty, 0, false);
				LLVMValueRef index_address =
					CreateAlloca(Type::Integer(64, false, "usize"), statement.name + ".index");
				LLVM().LLVMBuildStore(m_builder.get(), zero, index_address);
				const bool        use_guarded = !StatementContainsLabel(statement.then_branch.get());
				LLVMBasicBlockRef condition_block =
					use_guarded ? nullptr
					            : LLVM().LLVMAppendBasicBlockInContext(
									  m_context.get(),
									  m_current_function,
									  "for.cond"
								  );
				LLVMBasicBlockRef body_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"for.body"
				);
				LLVMBasicBlockRef latch_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"for.latch"
				);
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"for.end"
				);
				LLVMValueRef index = nullptr;
				if (use_guarded)
				{
					LLVMValueRef init_test = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntULT,
						zero,
						length,
						"for.init.test"
					);
					LLVM().LLVMBuildCondBr(m_builder.get(), init_test, body_block, end_block);
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
					index = LLVM().LLVMBuildLoad2(m_builder.get(), i64_ty, index_address, "for.index");
				}
				else
				{
					LLVM().LLVMBuildBr(m_builder.get(), condition_block);
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
					index = LLVM().LLVMBuildLoad2(m_builder.get(), i64_ty, index_address, "for.index");
					LLVMValueRef test =
						LLVM().LLVMBuildICmp(m_builder.get(), LLVMIntULT, index, length, "for.test");
					LLVM().LLVMBuildCondBr(m_builder.get(), test, body_block, end_block);
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				}
				const bool   allow_inbounds = !InvolvesRawPointerDereference(statement.expression.get());
				LLVMValueRef element_address =
					allow_inbounds
						? BuildInBoundsNUWGEP2(
							  LowerType(element_type),
							  pointer,
							  &index,
							  1,
							  "for.element"
						  )
						: LLVM().LLVMBuildGEP2(
							  m_builder.get(),
							  LowerType(element_type),
							  pointer,
							  &index,
							  1,
							  "for.element"
						  );
				std::string range_global_key;
				if (allow_inbounds && statement.expression
				    && statement.expression->kind == Expr::Kind::Name
				    && !LookupLocal(statement.expression->text)
				    && m_const_array_info.count(statement.expression->text) != 0)
					range_global_key = statement.expression->text;
				const std::size_t outer_scope_depth = m_scopes.size();
				PushScope(statement.then_branch ? statement.then_branch->span : statement.span);
				Local range_local;
				range_local.type             = element_type;
				range_local.address          = element_address;
				range_local.symbol           = static_cast<const void*>(&statement);
				range_local.is_const         = true;
				range_local.is_range_element = allow_inbounds;
				range_local.range_global_key = std::move(range_global_key);
				m_scopes.back().locals[statement.name] = std::move(range_local);
				EmitDebugLocalDeclare(statement.name, element_type, element_address, statement.span);
				m_break_targets.push_back(BranchTarget{end_block, outer_scope_depth});
				m_continue_targets.push_back(BranchTarget{latch_block, outer_scope_depth});
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				PopScope();
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), latch_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), latch_block);
				LLVMValueRef old_index =
					LLVM().LLVMBuildLoad2(m_builder.get(), i64_ty, index_address, "for.old");
				LLVMValueRef next = LLVM().LLVMBuildAdd(
					m_builder.get(),
					old_index,
					LLVM().LLVMConstInt(i64_ty, 1, false),
					"for.next"
				);
				if (LLVM().LLVMIsAInstruction(next))
					LLVM().LLVMSetNUW(next, 1);
				LLVM().LLVMBuildStore(m_builder.get(), next, index_address);
				LLVMMetadataRef loop_md =
					statement.no_unroll ? CreateNoUnrollLoopMetadata() : nullptr;
				if (use_guarded)
				{
					LLVMValueRef latch_test = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntNE,
						next,
						length,
						"for.latch.test"
					);
					LLVMValueRef latch_br = LLVM().LLVMBuildCondBr(
						m_builder.get(),
						latch_test,
						body_block,
						end_block
					);
					if (loop_md)
						AttachLoopMetadata(latch_br, loop_md);
				}
				else
				{
					LLVMValueRef latch_br = LLVM().LLVMBuildBr(m_builder.get(), condition_block);
					if (loop_md)
						AttachLoopMetadata(latch_br, loop_md);
				}
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
			}

			void EmitCFor(const Stmt& statement)
			{
				PushScope(statement.span);
				if (statement.initializer)
					EmitStatement(*statement.initializer);
				if (statement.condition && !StatementContainsLabel(statement.then_branch.get())
				    && !StatementContainsLabel(statement.iteration.get()))
				{
					if (const auto static_cond = TryEvalStaticTargetBool(statement.condition.get());
					    static_cond.has_value() && !*static_cond)
					{
						PopScope();
						return;
					}
				}
				const std::size_t loop_scope_depth = m_scopes.size();

				// For a unit-stride ascending counted loop `for (T i = start; i < limit; i += 1)`
				// with unmodified `i`, pure loop-invariant `limit`, and no labels in the body,
				// guarding entry with `start < limit` guarantees `i < limit` before each `+1`
				// increment so `i + 1 <= limit` and the post-increment test `i + 1 != limit` is
				// unconditionally equivalent to `i + 1 < limit` while keeping SCEV's trip count
				// exact even when `limit` carries `nuw`/`nsw`.
				if (const auto counted = AnalyzeCountedAscendingCFor(
				        statement,
				        m_escaped_local_symbols,
				        m_current_symbol
				    ))
				{
					if (const Local* iv_local = LookupLocal(statement.initializer->name);
					    iv_local && iv_local->address && !iv_local->is_index_cursor)
					{
						LLVMTypeRef  iv_llvm_ty = LowerType(counted->iv_type);
						LLVMValueRef start_val  = LLVM().LLVMBuildLoad2(
                            m_builder.get(),
                            iv_llvm_ty,
                            iv_local->address,
                            "cfor.start"
                        );
						LLVMValueRef limit_val = EmitExpression(*counted->limit_expr).value;
						if (start_val && limit_val)
						{
							LLVMBasicBlockRef body_block = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(),
								m_current_function,
								"cfor.body"
							);
							LLVMBasicBlockRef iteration_block = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(),
								m_current_function,
								"cfor.iter"
							);
							LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(),
								m_current_function,
								"cfor.end"
							);
							const BranchHint cond_hint =
								ExtractExprBranchHint(statement.condition.get());
							LLVMMetadataRef loop_md =
								statement.no_unroll ? CreateNoUnrollLoopMetadata() : nullptr;
							LLVMValueRef init_cond = LLVM().LLVMBuildICmp(
								m_builder.get(),
								counted->iv_type.is_signed ? LLVMIntSLT : LLVMIntULT,
								start_val,
								limit_val,
								"cfor.init.lt"
							);
							LLVMValueRef init_br = LLVM().LLVMBuildCondBr(
								m_builder.get(),
								init_cond,
								body_block,
								end_block
							);
							ApplyBranchHint(init_br, cond_hint);

							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
							m_break_targets.push_back(BranchTarget{end_block, loop_scope_depth});
							m_continue_targets.push_back(
								BranchTarget{iteration_block, loop_scope_depth}
							);
							if (statement.then_branch)
								EmitStatement(*statement.then_branch);
							m_continue_targets.pop_back();
							m_break_targets.pop_back();
							if (!IsTerminated(m_builder.get()))
								LLVM().LLVMBuildBr(m_builder.get(), iteration_block);

							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), iteration_block);
							EmitStatement(*statement.iteration);
							if (!IsTerminated(m_builder.get()))
							{
								LLVMValueRef next_val = LLVM().LLVMBuildLoad2(
									m_builder.get(),
									iv_llvm_ty,
									iv_local->address,
									"cfor.next"
								);
								LLVMValueRef latch_cond = LLVM().LLVMBuildICmp(
									m_builder.get(),
									LLVMIntNE,
									next_val,
									limit_val,
									"cfor.latch.ne"
								);
								LLVMValueRef latch_br = LLVM().LLVMBuildCondBr(
									m_builder.get(),
									latch_cond,
									body_block,
									end_block
								);
								ApplyBranchHint(latch_br, cond_hint);
								if (loop_md)
									AttachLoopMetadata(latch_br, loop_md);
							}

							LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
							PopScope();
							return;
						}
					}
				}

				LLVMBasicBlockRef condition_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"cfor.cond"
				);
				LLVMBasicBlockRef body_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"cfor.body"
				);
				LLVMBasicBlockRef iteration_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"cfor.iter"
				);
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"cfor.end"
				);
				LLVMMetadataRef loop_md =
					statement.no_unroll ? CreateNoUnrollLoopMetadata() : nullptr;
				LLVM().LLVMBuildBr(m_builder.get(), condition_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), condition_block);
				if (statement.condition)
				{
					EmitBranchOnBool(*statement.condition, body_block, end_block, BranchHint::None);
				}
				else
					LLVM().LLVMBuildBr(m_builder.get(), body_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), body_block);
				m_break_targets.push_back(BranchTarget{end_block, loop_scope_depth});
				m_continue_targets.push_back(BranchTarget{iteration_block, loop_scope_depth});
				if (statement.then_branch)
					EmitStatement(*statement.then_branch);
				m_continue_targets.pop_back();
				m_break_targets.pop_back();
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildBr(m_builder.get(), iteration_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), iteration_block);
				if (statement.iteration)
					EmitStatement(*statement.iteration);
				if (!IsTerminated(m_builder.get()))
				{
					LLVMValueRef latch_br = LLVM().LLVMBuildBr(m_builder.get(), condition_block);
					if (loop_md)
						AttachLoopMetadata(latch_br, loop_md);
				}

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
				PopScope();
			}

			void EmitMatch(const Stmt& statement)
			{
				Value subject = EmitExpression(*statement.expression);
				if (subject.type.kind == Type::Kind::Union)
				{
					const auto union_it = m_semantics.unions.find(subject.type.name);
					const auto arms_it  = m_semantics.union_match_arms.find(&statement);
					if (union_it == m_semantics.unions.end()
					    || arms_it == m_semantics.union_match_arms.end())
						return;
					const UnionSymbol& tagged          = union_it->second;
					LLVMTypeRef        union_llvm_type = LowerType(subject.type);
					LLVMValueRef       subject_addr    = subject.address;
					if (!subject_addr)
					{
						subject_addr = CreateAlloca(subject.type, "match.union");
						LLVMValueRef val =
							MaterializeValue(subject, subject.type, statement.expression->span);
						if (val)
							LLVM().LLVMBuildStore(m_builder.get(), val, subject_addr);
					}
					LLVMValueRef tag_ptr = LLVM().LLVMBuildStructGEP2(
						m_builder.get(),
						union_llvm_type,
						subject_addr,
						0,
						"union.tag.ptr"
					);
					LLVMTypeRef  tag_type =
						LLVM().LLVMIntTypeInContext(m_context.get(), tagged.tag_bit_width);
					LLVMValueRef tag_val =
						LLVM().LLVMBuildLoad2(m_builder.get(), tag_type, tag_ptr, "union.tag");
					LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(),
						m_current_function,
						"match.end"
					);
					bool has_live_arm = false;
					for (std::size_t index = 0; index < statement.arms.size(); ++index)
					{
						LLVMBasicBlockRef arm_block = LLVM().LLVMAppendBasicBlockInContext(
							m_context.get(),
							m_current_function,
							"match.arm"
						);
						const std::optional<UnionMatchArmInfo>& arm_info =
							index < arms_it->second.size() ? arms_it->second[index]
							                               : std::optional<UnionMatchArmInfo>{};
						LLVMBasicBlockRef next_block = nullptr;
						if (!arm_info)
						{
							LLVM().LLVMBuildBr(m_builder.get(), arm_block);
						}
						else
						{
							next_block = LLVM().LLVMAppendBasicBlockInContext(
								m_context.get(),
								m_current_function,
								"match.next"
							);
							LLVMValueRef expected_tag =
								LLVM().LLVMConstInt(tag_type, arm_info->tag, false);
							LLVMValueRef matches = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntEQ,
								tag_val,
								expected_tag,
								"match.tag"
							);
							LLVM().LLVMBuildCondBr(m_builder.get(), matches, arm_block, next_block);
						}
						LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), arm_block);
						PushScope(statement.arms[index]->span);
						if (arm_info && arm_info->has_payload && !arm_info->binding_name.empty())
						{
							LLVMValueRef payload_slot = LLVM().LLVMBuildStructGEP2(
								m_builder.get(),
								union_llvm_type,
								subject_addr,
								1,
								"union.payload.ptr"
							);
							LLVMValueRef loaded = LLVM().LLVMBuildLoad2(
								m_builder.get(),
								LowerType(arm_info->payload_type),
								payload_slot,
								arm_info->binding_name.c_str()
							);
							LLVMValueRef binding_addr =
								CreateAlloca(arm_info->payload_type, arm_info->binding_name);
							LLVM().LLVMBuildStore(m_builder.get(), loaded, binding_addr);
							Local local;
							local.type     = arm_info->payload_type;
							local.address  = binding_addr;
							local.symbol   = arm_info->binding_symbol;
							local.is_const = true;
							m_scopes.back().locals[arm_info->binding_name] = local;
							EmitDebugLocalDeclare(
								arm_info->binding_name,
								arm_info->payload_type,
								binding_addr,
								statement.arms[index]->span
							);
						}
						EmitStatement(*statement.arms[index]);
						PopScope();
						if (!IsTerminated(m_builder.get()))
						{
							has_live_arm = true;
							LLVM().LLVMBuildBr(m_builder.get(), end_block);
						}
						if (next_block == nullptr)
							break;
						LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), next_block);
					}
					if (!IsTerminated(m_builder.get()))
						LLVM().LLVMBuildUnreachable(m_builder.get());
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
					if (!has_live_arm)
						LLVM().LLVMBuildUnreachable(m_builder.get());
					return;
				}
				LLVMBasicBlockRef end_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"match.end"
				);
				bool has_live_arm = false;
				for (std::size_t index = 0; index < statement.arms.size(); ++index)
				{
					LLVMBasicBlockRef arm_block = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(),
						m_current_function,
						"match.arm"
					);
					const Expr*       pattern    = index < statement.patterns.size()
					                                 ? statement.patterns[index].get()
					                                 : nullptr;
					LLVMBasicBlockRef next_block = nullptr;
					if (pattern == nullptr)
						LLVM().LLVMBuildBr(m_builder.get(), arm_block);
					else
					{
						next_block = LLVM().LLVMAppendBasicBlockInContext(
							m_context.get(),
							m_current_function,
							"match.next"
						);
						LLVMValueRef condition = nullptr;
						if (pattern->kind == Expr::Kind::Range && pattern->first && pattern->second)
						{
							LLVMValueRef lower    = EmitConstant(*pattern->first, subject.type);
							LLVMValueRef upper    = EmitConstant(*pattern->second, subject.type);
							LLVMValueRef at_least = LLVM().LLVMBuildICmp(
								m_builder.get(),
								subject.type.is_signed ? LLVMIntSGE : LLVMIntUGE,
								subject.value,
								lower,
								"match.lower"
							);
							LLVMValueRef below = LLVM().LLVMBuildICmp(
								m_builder.get(),
								pattern->text == ".."
									? (subject.type.is_signed ? LLVMIntSLT : LLVMIntULT)
									: (subject.type.is_signed ? LLVMIntSLE : LLVMIntULE),
								subject.value,
								upper,
								"match.upper"
							);
							condition =
								LLVM()
									.LLVMBuildAnd(m_builder.get(), at_least, below, "match.range");
						}
						else
							condition = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntEQ,
								subject.value,
								EmitConstant(*pattern, subject.type),
								"match.equal"
							);
						LLVM().LLVMBuildCondBr(m_builder.get(), condition, arm_block, next_block);
					}

					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), arm_block);
					EmitStatement(*statement.arms[index]);
					if (!IsTerminated(m_builder.get()))
					{
						has_live_arm = true;
						LLVM().LLVMBuildBr(m_builder.get(), end_block);
					}
					if (next_block == nullptr)
						break;
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), next_block);
				}
				if (!IsTerminated(m_builder.get()))
					LLVM().LLVMBuildUnreachable(m_builder.get());
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), end_block);
				if (!has_live_arm)
					LLVM().LLVMBuildUnreachable(m_builder.get());
			}

			Value EmitExpression(const Expr& expression)
			{
				const ExpressionInfo* info = m_semantics.Get(&expression);
				Value                 result;
				result.type = info ? info->type : Type::Error();
				switch (expression.kind)
				{
					case Expr::Kind::Integer:
						{
							const std::uint64_t value =
								info && info->interval.known
										&& info->interval.lower == info->interval.upper
									? info->interval.lower
									: expression.integer_value;
							result.value =
								LLVM().LLVMConstInt(LowerType(result.type), value, false);
							break;
						}
					case Expr::Kind::Float:
						result.value = EmitFloatConstant(expression, result.type);
						break;
					case Expr::Kind::Bool:
						result.value = LLVM().LLVMConstInt(
							LLVM().LLVMInt1TypeInContext(m_context.get()),
							expression.bool_value ? 1 : 0,
							false
						);
						break;
					case Expr::Kind::Null:
						result.value = LLVM().LLVMConstNull(
							LLVM().LLVMPointerTypeInContext(m_context.get(), 0)
						);
						break;
					case Expr::Kind::ByteCharacter:
						{
							std::vector<std::uint8_t> bytes =
								DecodeByteLiteral(expression.text).bytes;
							result.value = LLVM().LLVMConstInt(
								LowerType(result.type),
								bytes.empty() ? 0 : bytes.front(),
								false
							);
							break;
						}
					case Expr::Kind::ByteString:
					case Expr::Kind::String: return EmitString(expression, result.type);
					case Expr::Kind::Name: return EmitName(expression, result.type);
					case Expr::Kind::EnumShorthand:
					case Expr::Kind::Member: return EmitMember(expression, result.type);
					case Expr::Kind::Unary:
						{
							if (expression.text == "-" && expression.first
							    && expression.first->kind == Expr::Kind::Integer
							    && result.type.IsConcreteInteger())
							{
								LLVMValueRef positive = LLVM().LLVMConstInt(
									LowerType(result.type),
									expression.first->integer_value,
									false
								);
								result.value = LLVM().LLVMConstNeg(positive);
								break;
							}
							if (expression.text == "&")
							{
								result.value = EmitAddress(*expression.first);
								break;
							}
							if (expression.text == "*")
							{
								Value pointer  = EmitExpression(*expression.first);
								result.address = pointer.value;
								if (result.type.kind == Type::Kind::Array)
									result.length = LLVM().LLVMConstInt(
										LLVM().LLVMInt64TypeInContext(m_context.get()),
										result.type.array_length,
										false
									);
								else if (!IsLargeAggregate(result.type))
									result.value = LLVM().LLVMBuildLoad2(
										m_builder.get(),
										LowerType(result.type),
										result.address,
										"deref"
									);
								break;
							}
							Value operand = EmitExpression(*expression.first);
							if (expression.text == "!")
								result.value =
									LLVM().LLVMBuildNot(m_builder.get(), operand.value, "not");
							else if (expression.text == "~")
								result.value =
									LLVM().LLVMBuildNot(m_builder.get(), operand.value, "bitnot");
							else if (expression.text == "-")
								result.value = (result.type.IsConcreteFloat()
								                || result.type.IsFloatVector())
								                 ? LLVM().LLVMBuildFNeg(
													   m_builder.get(),
													   operand.value,
													   "fneg"
												   )
								                 : MarkNoWrap(
													   LLVM().LLVMBuildNeg(
														   m_builder.get(),
														   operand.value,
														   "neg"
													   ),
													   result.type
												   );
							else
								result.value = operand.value;
							break;
						}
					case Expr::Kind::Binary: return EmitBinary(expression, result.type);
					case Expr::Kind::Conditional: return EmitConditional(expression, result.type);
					case Expr::Kind::Call: return EmitCall(expression, result.type);
					case Expr::Kind::Index:
						{
							if (expression.first->kind == Expr::Kind::Member
							    && expression.first->text == "bits" && expression.first->first)
							{
								const ExpressionInfo* bits_base =
									m_semantics.Get(expression.first->first.get());
								if (bits_base && bits_base->type.IsConcreteInteger())
									return EmitBits(expression, result.type);
							}
							if (expression.second && expression.second->kind == Expr::Kind::Range
							    && expression.second->first && expression.second->second)
							{
								Value       sequence  = EmitExpression(*expression.first);
								Value       start_val = EmitExpression(*expression.second->first);
								Value       end_val   = EmitExpression(*expression.second->second);
								LLVMTypeRef usize_type =
									LLVM().LLVMInt64TypeInContext(m_context.get());
								auto to_usize = [&](LLVMValueRef v, const char* name)
								{
									if (v
									    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(v))
									           == LLVMIntegerTypeKind
									    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(v)) != 64)
										return LLVM().LLVMBuildIntCast2(
											m_builder.get(),
											v,
											usize_type,
											false,
											name
										);
									return v;
								};
								LLVMValueRef start_i64 =
									to_usize(start_val.value, "subslice.start");
								LLVMValueRef end_i64  = to_usize(end_val.value, "subslice.end");
								LLVMValueRef base_ptr = SequencePointer(sequence);
								LLVMValueRef sub_ptr  = (sequence.type.kind != Type::Kind::Pointer
								                         && !InvolvesRawPointerDereference(
															 expression.first.get()
														 ))
								                          ? BuildInBoundsNUWGEP2(
																LowerType(*result.type.element),
																base_ptr,
																&start_i64,
																1,
																"subslice.ptr",
																!start_val.type.is_signed
															)
								                          : LLVM().LLVMBuildGEP2(
																m_builder.get(),
																LowerType(*result.type.element),
																base_ptr,
																&start_i64,
																1,
																"subslice.ptr"
															);
								LLVMValueRef sub_len = LLVM().LLVMBuildSub(
									m_builder.get(),
									end_i64,
									start_i64,
									"subslice.len"
								);
								LLVM().LLVMSetNUW(sub_len, 1);
								result.value = PackSlice(sub_ptr, sub_len);
								break;
							}
							if (const ExpressionInfo* base_info =
							        m_semantics.Get(expression.first.get());
							    base_info
							    && (base_info->type.IsVector() || base_info->type.IsVectorMask()))
							{
								Value        vec_val = EmitExpression(*expression.first);
								Value        idx_val = EmitExpression(*expression.second);
								LLVMTypeRef  i32_ty  = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
								LLVMValueRef idx32   = LLVM().LLVMBuildIntCast2(
                                    m_builder.get(),
                                    idx_val.value,
                                    i32_ty,
                                    false,
                                    "vec.idx"
                                );
								result.value = LLVM().LLVMBuildExtractElement(
									m_builder.get(),
									vec_val.value,
									idx32,
									"vec.lane"
								);
								break;
							}
							result.address = EmitAddress(expression);
							if (result.type.kind == Type::Kind::Array)
								result.length = LLVM().LLVMConstInt(
									LLVM().LLVMInt64TypeInContext(m_context.get()),
									result.type.array_length,
									false
								);
							else if (!IsLargeAggregate(result.type))
							{
								result.value = LLVM().LLVMBuildLoad2(
									m_builder.get(),
									LowerType(result.type),
									result.address,
									"index.value"
								);
								const ExpressionInfo* idx_base_info =
									m_semantics.Get(expression.first.get());
								if (idx_base_info && idx_base_info->type.kind != Type::Kind::Pointer
								    && !InvolvesRawPointerDereference(&expression))
								{
									std::string direct_global_key;
									if (expression.first
									    && expression.first->kind == Expr::Kind::Name
									    && !LookupLocal(expression.first->text)
									    && m_const_array_info.count(expression.first->text) != 0)
										direct_global_key = expression.first->text;
									AttachLoadRangeMetadata(
										result.value,
										result.type,
										direct_global_key
									);
								}
							}
							break;
						}
					case Expr::Kind::Range: break;
					case Expr::Kind::Lut:
						result.value = EmitConstant(expression, result.type);
						break;
					case Expr::Kind::Sizeof:
					case Expr::Kind::Alignof:
						result.value = LLVM().LLVMConstInt(
							LowerType(result.type),
							info && info->interval.known ? info->interval.lower : 0,
							false
						);
						break;
					case Expr::Kind::Old:
					case Expr::Kind::Forall: break;
					case Expr::Kind::CompoundLiteral:
						return EmitCompoundLiteral(expression, result.type);
				}
				return result;
			}

			Value EmitName(const Expr& expression, const Type& type)
			{
				Value result;
				result.type        = type;
				const ExpressionInfo* name_info = m_semantics.Get(&expression);
				const Local*          local =
					LookupLocal(expression.text, name_info ? name_info->symbol : nullptr);
				if (local)
				{
					if (type.kind == Type::Kind::Slice && local->is_tail_slice && local->address)
					{
						LLVMTypeRef ptr_ty =
							LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
						result.value = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							ptr_ty,
							local->address,
							expression.text.c_str()
						);
						result.address      = nullptr;
						result.length       = nullptr;
						result.tail_end_ptr = local->tail_end_ptr;
						return result;
					}
					if (local->is_index_cursor && local->index_cursor_base_ptr)
					{
						LLVMTypeRef ptr_ty =
							LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
						LLVMTypeRef i64_ty =
							LLVM().LLVMInt64TypeInContext(m_context.get());
						LLVMValueRef dp = local->index_cursor_is_const
						                    ? local->pointer
						                    : LLVM().LLVMBuildLoad2(
												  m_builder.get(),
												  ptr_ty,
												  local->address,
												  (expression.text + ".dp").c_str()
											  );
						LLVMValueRef dp_i = LLVM().LLVMBuildPtrToInt(
							m_builder.get(), dp, i64_ty, "idxcur.p2i"
						);
						LLVMValueRef base_i = LLVM().LLVMBuildPtrToInt(
							m_builder.get(),
							local->index_cursor_base_ptr,
							i64_ty,
							"idxcur.base.i"
						);
						result.value = LLVM().LLVMBuildSub(
							m_builder.get(), dp_i, base_i, "idxcur.idx"
						);
						result.address = nullptr;
						return result;
					}
					result.address = local->address;
					if (type.kind == Type::Kind::Slice)
					{
						if (local->pointer)
						{
							result.value  = local->pointer;
							result.length = local->length;
						}
						else if (local->address)
						{
							result.value = LLVM().LLVMBuildLoad2(
								m_builder.get(),
								SliceStructType(),
								local->address,
								expression.text.c_str()
							);
						}
					}
					else if (type.kind == Type::Kind::Array)
					{
						result.length = LLVM().LLVMConstInt(
							LLVM().LLVMInt64TypeInContext(m_context.get()),
							type.array_length,
							false
						);
					}
					else if (type.kind == Type::Kind::DynamicArray)
					{
						result.address = local->pointer;
						result.length  = local->length;
					}
					else if (local->address && !IsLargeAggregate(type))
					{
						result.value = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							LowerType(type),
							local->address,
							expression.text.c_str()
						);
						if (local->is_range_element)
							AttachLoadRangeMetadata(
								result.value,
								type,
								local->range_global_key
							);
					}
					return result;
				}
				const auto global = m_globals.find(expression.text);
				if (global != m_globals.end())
				{
					result.address = global->second;
					if (type.kind == Type::Kind::Array)
						result.length = LLVM().LLVMConstInt(
							LLVM().LLVMInt64TypeInContext(m_context.get()),
							type.array_length,
							false
						);
					else if (!IsLargeAggregate(type))
						result.value = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							LowerType(type),
							result.address,
							expression.text.c_str()
						);
				}
				return result;
			}

			Value EmitUnionConstruction(
				const UnionSymbol& tagged,
				std::uint32_t      tag,
				const Expr*        payload_expr
			)
			{
				Value result;
				result.type             = tagged.type;
				LLVMTypeRef  union_type = LowerType(tagged.type);
				LLVMValueRef storage    = CreateAlloca(tagged.type, "union.init");
				EmitZeroMemory(storage, union_type);
				LLVMValueRef tag_ptr = LLVM().LLVMBuildStructGEP2(
					m_builder.get(),
					union_type,
					storage,
					0,
					"union.tag.ptr"
				);
				LLVMTypeRef tag_type =
					LLVM().LLVMIntTypeInContext(m_context.get(), tagged.tag_bit_width);
				LLVM().LLVMBuildStore(
					m_builder.get(),
					LLVM().LLVMConstInt(tag_type, tag, false),
					tag_ptr
				);
				if (payload_expr && tag < tagged.variants.size()
				    && tagged.variants[tag].type.kind != Type::Kind::Void)
				{
					Value        payload     = EmitExpression(*payload_expr);
					LLVMValueRef payload_ptr = LLVM().LLVMBuildStructGEP2(
						m_builder.get(),
						union_type,
						storage,
						1,
						"union.payload.ptr"
					);
					EmitStoreValue(
						payload_ptr,
						payload,
						tagged.variants[tag].type,
						payload_expr->span
					);
				}
				result.address = storage;
				if (LLVM().LLVMABISizeOfType(m_target_data.get(), union_type) <= 32)
					result.value = LLVM().LLVMBuildLoad2(
						m_builder.get(),
						union_type,
						storage,
						"union.value"
					);
				return result;
			}

			Value EmitMember(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				if (const auto rg = m_semantics.resolved_globals.find(&expression);
				    rg != m_semantics.resolved_globals.end())
				{
					// Fold imported scalar `const` initializers directly to LLVM constants so
					// compile-time C-macro constants (`pub const i64 ANSWER = 42;`) need no
					// external data symbol at link time.
					if (type.kind != Type::Kind::Array && type.kind != Type::Kind::Struct
					    && type.kind != Type::Kind::Union)
					{
						if (const auto init_it = m_global_initializers.find(rg->second);
						    init_it != m_global_initializers.end() && init_it->second != nullptr)
						{
							result.value = init_it->second;
							return result;
						}
					}
					const auto global = m_globals.find(rg->second);
					if (global != m_globals.end())
					{
						result.address = global->second;
						if (type.kind == Type::Kind::Array)
							result.length = LLVM().LLVMConstInt(
								LLVM().LLVMInt64TypeInContext(m_context.get()),
								type.array_length,
								false
							);
						else if (!IsLargeAggregate(type))
							result.value = LLVM().LLVMBuildLoad2(
								m_builder.get(),
								LowerType(type),
								global->second,
								"global.value"
							);
						return result;
					}
				}
				const ExpressionInfo* info = m_semantics.Get(&expression);
				if (type.kind == Type::Kind::Union && info && info->interval.known)
				{
					const auto union_it = m_semantics.unions.find(type.name);
					if (union_it != m_semantics.unions.end())
						return EmitUnionConstruction(
							union_it->second,
							static_cast<std::uint32_t>(info->interval.lower),
							nullptr
						);
				}
				if ((type.kind == Type::Kind::Enum || type.IsConcreteInteger()) && info
				    && expression.text != "len" && expression.text != "bits")
				{
					// Evaluate non-name vector/mask receivers for side effects (e.g.
					// `make(x).lanes`) before folding to the constant lane count.
					if (expression.text == "lanes" && expression.first
					    && expression.first->kind != Expr::Kind::Name)
					{
						const ExpressionInfo* recv_info = m_semantics.Get(expression.first.get());
						if (recv_info
						    && (recv_info->type.IsVector() || recv_info->type.IsVectorMask()))
							(void)EmitExpression(*expression.first);
					}
					if (info->signed_constant.known && info->signed_constant.value < 0)
					{
						result.value = LLVM().LLVMConstInt(
							LowerType(type),
							static_cast<std::uint64_t>(info->signed_constant.value),
							true
						);
						return result;
					}
					if (info->interval.known)
					{
						result.value =
							LLVM().LLVMConstInt(LowerType(type), info->interval.lower, false);
						return result;
					}
				}
				const ExpressionInfo* member_base_info =
					expression.first ? m_semantics.Get(expression.first.get()) : nullptr;
				if (expression.text == "len" && member_base_info
				    && member_base_info->type.IsSequence())
				{
					Value sequence = EmitExpression(*expression.first);
					result.value   = SequenceLength(sequence);
					return result;
				}
				if (expression.text == "bits" && member_base_info
				    && member_base_info->type.IsConcreteInteger())
					return EmitExpression(*expression.first);
				if (expression.first)
				{
					const ExpressionInfo* base_info = m_semantics.Get(expression.first.get());
					if (base_info && base_info->type.kind == Type::Kind::Struct)
					{
						const auto struct_it = m_semantics.structs.find(base_info->type.name);
						if (struct_it != m_semantics.structs.end())
						{
							const auto field_it =
								struct_it->second.field_indices.find(expression.text);
							if (field_it != struct_it->second.field_indices.end())
							{
								if (base_info->is_lvalue)
								{
									result.address = EmitAddress(expression);
									if (result.address)
									{
										if (type.kind == Type::Kind::Array)
											result.length = LLVM().LLVMConstInt(
												LLVM().LLVMInt64TypeInContext(m_context.get()),
												type.array_length,
												false
											);
										else if (!IsLargeAggregate(type))
										{
											result.value = LLVM().LLVMBuildLoad2(
												m_builder.get(),
												LowerType(type),
												result.address,
												("field." + expression.text).c_str()
											);
											if (!InvolvesRawPointerDereference(&expression))
												AttachLoadRangeMetadata(result.value, type, {});
										}
									}
									return result;
								}
								Value base_value = EmitExpression(*expression.first);
								if (base_value.address && !base_value.value)
								{
									result.address = LLVM().LLVMBuildStructGEP2(
										m_builder.get(),
										LowerType(base_info->type),
										base_value.address,
										field_it->second,
										("field." + expression.text).c_str()
									);
									if (type.kind == Type::Kind::Array)
										result.length = LLVM().LLVMConstInt(
											LLVM().LLVMInt64TypeInContext(m_context.get()),
											type.array_length,
											false
										);
									else if (!IsLargeAggregate(type))
									{
										result.value = LLVM().LLVMBuildLoad2(
											m_builder.get(),
											LowerType(type),
											result.address,
											("field." + expression.text).c_str()
										);
										if (!InvolvesRawPointerDereference(&expression))
											AttachLoadRangeMetadata(result.value, type, {});
									}
									return result;
								}
								LLVMValueRef agg = MaterializeValue(
									base_value,
									base_info->type,
									expression.first->span
								);
								if (agg)
								{
									result.value = LLVM().LLVMBuildExtractValue(
										m_builder.get(),
										agg,
										field_it->second,
										("extract." + expression.text).c_str()
									);
									if (type.kind == Type::Kind::Array)
										result.length = LLVM().LLVMConstInt(
											LLVM().LLVMInt64TypeInContext(m_context.get()),
											type.array_length,
											false
										);
								}
								return result;
							}
						}
					}
				}
				return result;
			}

			Value EmitCompoundLiteral(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				if (type.kind == Type::Kind::Union)
				{
					const auto            union_it = m_semantics.unions.find(type.name);
					const ExpressionInfo* info     = m_semantics.Get(&expression);
					if (union_it != m_semantics.unions.end() && info && info->interval.known
					    && expression.initializers.size() == 1)
						return EmitUnionConstruction(
							union_it->second,
							static_cast<std::uint32_t>(info->interval.lower),
							expression.initializers[0].value.get()
						);
					return result;
				}
				if (type.kind == Type::Kind::Struct)
				{
					const auto struct_it = m_semantics.structs.find(type.name);
					if (struct_it == m_semantics.structs.end())
						return result;
					const StructSymbol&      structure = struct_it->second;
					std::vector<const Expr*> field_exprs(structure.fields.size(), nullptr);
					for (std::size_t index = 0; index < expression.initializers.size(); ++index)
					{
						const Expr::InitializerItem& item        = expression.initializers[index];
						std::size_t                  field_index = index;
						if (!item.field_name.empty())
						{
							const auto it = structure.field_indices.find(item.field_name);
							if (it == structure.field_indices.end())
								continue;
							field_index = it->second;
						}
						if (field_index < field_exprs.size())
							field_exprs[field_index] = item.value.get();
					}
					LLVMValueRef aggregate = LLVM().LLVMGetUndef(LowerType(type));
					for (std::size_t index = 0; index < structure.fields.size(); ++index)
					{
						if (!field_exprs[index])
							continue;
						Value        field_val = EmitExpression(*field_exprs[index]);
						LLVMValueRef materialized = MaterializeValue(
							field_val,
							structure.fields[index].type,
							field_exprs[index]->span
						);
						if (!materialized)
							continue;
						aggregate = LLVM().LLVMBuildInsertValue(
							m_builder.get(),
							aggregate,
							materialized,
							static_cast<unsigned>(index),
							"struct.init"
						);
					}
					result.value = aggregate;
					return result;
				}
				if ((type.kind == Type::Kind::Vector && type.element)
				    || type.kind == Type::Kind::VectorMask)
				{
					const Type   lane_type =
						type.kind == Type::Kind::VectorMask ? Type::Bool() : *type.element;
					LLVMTypeRef  i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
					LLVMValueRef vec    = LLVM().LLVMGetUndef(LowerType(type));
					for (std::size_t index = 0; index < expression.initializers.size(); ++index)
					{
						const Expr::InitializerItem& item = expression.initializers[index];
						if (!item.value)
							continue;
						Value        elem_val = EmitExpression(*item.value);
						LLVMValueRef materialized =
							MaterializeValue(elem_val, lane_type, item.value->span);
						if (!materialized)
							continue;
						vec = LLVM().LLVMBuildInsertElement(
							m_builder.get(),
							vec,
							materialized,
							LLVM().LLVMConstInt(i32_ty, index, false),
							"vec.init"
						);
					}
					result.value = vec;
					return result;
				}
				if (type.kind == Type::Kind::Array && type.element)
				{
					LLVMValueRef aggregate = LLVM().LLVMGetUndef(LowerType(type));
					for (std::size_t index = 0; index < expression.initializers.size(); ++index)
					{
						const Expr::InitializerItem& item = expression.initializers[index];
						if (!item.value)
							continue;
						Value        elem_val = EmitExpression(*item.value);
						LLVMValueRef materialized =
							MaterializeValue(elem_val, *type.element, item.value->span);
						if (!materialized)
							continue;
						aggregate = LLVM().LLVMBuildInsertValue(
							m_builder.get(),
							aggregate,
							materialized,
							static_cast<unsigned>(index),
							"array.init"
						);
					}
					result.value  = aggregate;
					result.length = LLVM().LLVMConstInt(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						type.array_length,
						false
					);
					return result;
				}
				return result;
			}

			Value EmitString(const Expr& expression, const Type& type)
			{
				const std::vector<std::uint8_t> bytes = DecodeByteLiteral(expression.text).bytes;
				LLVMTypeRef               byte_type = LLVM().LLVMInt8TypeInContext(m_context.get());
				std::vector<LLVMValueRef> values;
				values.reserve(bytes.size());
				for (std::uint8_t byte: bytes)
					values.push_back(LLVM().LLVMConstInt(byte_type, byte, false));
				LLVMTypeRef  array_type = LLVM().LLVMArrayType2(byte_type, values.size());
				LLVMValueRef initializer =
					LLVM().LLVMConstArray2(byte_type, values.data(), values.size());
				const std::string name = ".rhenium.bytes." + std::to_string(m_string_counter++);
				LLVMValueRef      global =
					LLVM().LLVMAddGlobal(m_module.get(), array_type, name.c_str());
				LLVM().LLVMSetInitializer(global, initializer);
				LLVM().LLVMSetGlobalConstant(global, 1);
				LLVM().LLVMSetLinkage(global, LLVMPrivateLinkage);
				LLVM().LLVMSetUnnamedAddress(global, LLVMGlobalUnnamedAddr);
				Value result;
				result.type    = type;
				result.address = global;
				result.length  = LLVM().LLVMConstInt(
                    LLVM().LLVMInt64TypeInContext(m_context.get()),
                    values.size(),
                    false
                );
				return result;
			}

			std::optional<std::uint64_t> TryEvalPureUnsignedConst(const Expr* expr) const
			{
				if (!expr)
					return std::nullopt;
				const ExpressionInfo* info = m_semantics.Get(expr);
				if (!info || info->type.is_secret || info->signed_constant.known)
					return std::nullopt;
				if (expr->kind == Expr::Kind::Name)
				{
					if (const Local* loc = LookupLocal(expr->text, info->symbol))
					{
						if (!loc->is_const)
							return std::nullopt;
						if (loc->const_u64_value.has_value())
							return loc->const_u64_value;
						if (info->interval.known && info->interval.lower == info->interval.upper)
							return info->interval.lower;
						return std::nullopt;
					}
					if (m_semantics.globals.count(expr->text) != 0 && info->interval.known
					    && info->interval.lower == info->interval.upper)
						return info->interval.lower;
					return std::nullopt;
				}
				if (!info->interval.known || info->interval.lower != info->interval.upper)
					return std::nullopt;
				if (expr->kind == Expr::Kind::Integer)
					return info->interval.lower;
				if (expr->kind == Expr::Kind::Member
				    && m_semantics.resolved_globals.count(expr) != 0)
					return info->interval.lower;
				return std::nullopt;
			}

			Local* MatchTailSliceLenExpr(const Expr* expr)
			{
				if (!expr || expr->kind != Expr::Kind::Member || expr->text != "len"
				    || !expr->first || expr->first->kind != Expr::Kind::Name)
					return nullptr;
				const ExpressionInfo* ei = m_semantics.Get(expr->first.get());
				Local* local = LookupLocalMut(expr->first->text, ei ? ei->symbol : nullptr);
				if (!local || !local->is_tail_slice || !local->address || !local->tail_end_ptr)
					return nullptr;
				if (!ei || ei->symbol != local->tail_symbol)
					return nullptr;
				return local;
			}

			LLVMValueRef GetOrCreateTailSliceLimit(Local& local, std::uint64_t k)
			{
				if (k <= 1)
					return local.tail_end_ptr;
				if (const auto it = local.tail_limits.find(k); it != local.tail_limits.end())
					return it->second;
				LLVMBasicBlockRef saved_bb = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVM().LLVMPositionBuilderBefore(m_builder.get(), local.tail_init_store);
				LLVMTypeRef  i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef  i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
				LLVMValueRef k_val  = LLVM().LLVMConstInt(i64_ty, k, false);
				LLVMValueRef km1    = LLVM().LLVMConstInt(i64_ty, k - 1, false);
				LLVMValueRef zero   = LLVM().LLVMConstInt(i64_ty, 0, false);
				LLVMValueRef has_k  = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntUGE,
					local.tail_init_len,
					k_val,
					"tail.has_k"
				);
				LLVMValueRef off_ok = LLVM().LLVMBuildSub(
					m_builder.get(),
					local.tail_init_len,
					km1,
					"tail.lim_off"
				);
				LLVMValueRef lim_off = LLVM().LLVMBuildSelect(
					m_builder.get(),
					has_k,
					off_ok,
					zero,
					"tail.lim_sel"
				);
				LLVMValueRef lim_ptr = BuildInBoundsNUWGEP2(
					i8_ty,
					local.tail_init_ptr,
					&lim_off,
					1,
					"tail.limit"
				);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), saved_bb);
				local.tail_limits.emplace(k, lim_ptr);
				return lim_ptr;
			}

			std::optional<Value> TryEmitTailSliceLenCompare(
				const Expr& expression,
				const Type& type
			)
			{
				if (type != Type::Bool() || !expression.first || !expression.second)
					return std::nullopt;
				const std::string& raw_op = expression.text;
				if (raw_op != "==" && raw_op != "!=" && raw_op != "<" && raw_op != "<="
				    && raw_op != ">" && raw_op != ">=")
					return std::nullopt;
				const ExpressionInfo* li = m_semantics.Get(expression.first.get());
				const ExpressionInfo* ri = m_semantics.Get(expression.second.get());
				if (!li || !ri || li->type.is_secret || ri->type.is_secret
				    || !li->type.IsConcreteInteger() || !ri->type.IsConcreteInteger()
				    || li->type.is_signed || ri->type.is_signed || li->type.bit_width != 64
				    || ri->type.bit_width != 64)
					return std::nullopt;

				Local*                       local = nullptr;
				std::optional<std::uint64_t> c_opt;
				std::string                  op = raw_op;
				if ((local = MatchTailSliceLenExpr(expression.first.get())) != nullptr)
				{
					c_opt = TryEvalPureUnsignedConst(expression.second.get());
				}
				else if ((local = MatchTailSliceLenExpr(expression.second.get())) != nullptr)
				{
					c_opt = TryEvalPureUnsignedConst(expression.first.get());
					if (op == "<")
						op = ">";
					else if (op == "<=")
						op = ">=";
					else if (op == ">")
						op = "<";
					else if (op == ">=")
						op = "<=";
				}
				if (!local || !c_opt.has_value())
					return std::nullopt;

				const std::uint64_t c = *c_opt;
				LLVMTypeRef         i1_ty = LLVM().LLVMInt1TypeInContext(m_context.get());
				LLVMTypeRef         ptr_ty =
					LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
				auto emit_cur = [&]() -> LLVMValueRef
				{
					return LLVM().LLVMBuildLoad2(
						m_builder.get(),
						ptr_ty,
						local->address,
						"tail.cur"
					);
				};

				LLVMValueRef cmp = nullptr;
				if (op == "==" && c == 0)
					cmp = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntEQ,
						emit_cur(),
						local->tail_end_ptr,
						"tail.empty"
					);
				else if (op == "!=" && c == 0)
					cmp = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntNE,
						emit_cur(),
						local->tail_end_ptr,
						"tail.nonempty"
					);
				else if (op == ">=")
				{
					if (c == 0)
						cmp = LLVM().LLVMConstInt(i1_ty, 1, false);
					else
					{
						LLVMValueRef lim = GetOrCreateTailSliceLimit(*local, c);
						cmp              = LLVM().LLVMBuildICmp(
                            m_builder.get(),
                            LLVMIntULT,
                            emit_cur(),
                            lim,
                            "tail.ge"
                        );
					}
				}
				else if (op == ">")
				{
					if (c == std::numeric_limits<std::uint64_t>::max())
						cmp = LLVM().LLVMConstInt(i1_ty, 0, false);
					else
					{
						LLVMValueRef lim = GetOrCreateTailSliceLimit(*local, c + 1);
						cmp              = LLVM().LLVMBuildICmp(
                            m_builder.get(),
                            LLVMIntULT,
                            emit_cur(),
                            lim,
                            "tail.gt"
                        );
					}
				}
				else if (op == "<")
				{
					if (c == 0)
						cmp = LLVM().LLVMConstInt(i1_ty, 0, false);
					else
					{
						LLVMValueRef lim = GetOrCreateTailSliceLimit(*local, c);
						cmp              = LLVM().LLVMBuildICmp(
                            m_builder.get(),
                            LLVMIntUGE,
                            emit_cur(),
                            lim,
                            "tail.lt"
                        );
					}
				}
				else if (op == "<=")
				{
					if (c == std::numeric_limits<std::uint64_t>::max())
						cmp = LLVM().LLVMConstInt(i1_ty, 1, false);
					else
					{
						LLVMValueRef lim = GetOrCreateTailSliceLimit(*local, c + 1);
						cmp              = LLVM().LLVMBuildICmp(
                            m_builder.get(),
                            LLVMIntUGE,
                            emit_cur(),
                            lim,
                            "tail.le"
                        );
					}
				}
				if (!cmp)
					return std::nullopt;
				Value result;
				result.type  = type;
				result.value = cmp;
				return result;
			}

			// D7: Proof-backed packed `u16` halfword load peephole:
			//   `(arr[idx] >> ((k & 1) << 4)) & 0xffff`
			// where `arr` is a verified `u32[]`/`u32[N]` (4-byte aligned, non-raw-pointer,
			// non-secret, non-unsafe) and `k` is unsigned -> endian-aware `inbounds nuw`
			// `load i16 align 2` + `zext i32`. When `idx` (or its immutable `const usize`
			// initializer) decomposes as `base + usize((k >> 1) & M)` for the exact same
			// immutable symbol `k`, emits `gep i32 %arr, zext64(base)` + `gep i16, (k & (2M+1))`
			// so LLVM hoists the bucket base pointer and emits a single `movzwl (%base,%k,2)`.
			std::optional<Value> TryEmitPackedU16Load(
				const Expr& expression,
				const Type& type
			)
			{
				if (expression.text != "&" || m_current_function_has_unsafe
				    || m_wrapping_depth != 0
				    || !type.IsConcreteInteger() || type.is_signed || type.bit_width != 32
				    || type.is_secret || !expression.first || !expression.second)
					return std::nullopt;

				auto is_const_u64 = [&](const Expr* e, std::uint64_t expected) -> bool
				{
					auto v = TryEvalPureUnsignedConst(e);
					return v.has_value() && *v == expected;
				};
				const Expr* shift_expr = nullptr;
				if (is_const_u64(expression.second.get(), 0xffffu))
					shift_expr = expression.first.get();
				else if (is_const_u64(expression.first.get(), 0xffffu))
					shift_expr = expression.second.get();
				else
					return std::nullopt;

				if (!shift_expr || shift_expr->kind != Expr::Kind::Binary
				    || shift_expr->text != ">>" || !shift_expr->first || !shift_expr->second)
					return std::nullopt;

				// LHS of `>>` must be `arr[idx]` where `arr` is a safe `u32[]` or `u32[N]`.
				const Expr* idx_expr = shift_expr->first.get();
				if (idx_expr->kind != Expr::Kind::Index || !idx_expr->first || !idx_expr->second)
					return std::nullopt;
				if (InvolvesRawPointerDereference(idx_expr->first.get()))
					return std::nullopt;
				const ExpressionInfo* arr_info = m_semantics.Get(idx_expr->first.get());
				if (!arr_info
				    || (arr_info->type.kind != Type::Kind::Slice
				        && arr_info->type.kind != Type::Kind::Array)
				    || !arr_info->type.element || !arr_info->type.element->IsConcreteInteger()
				    || arr_info->type.element->is_signed
				    || arr_info->type.element->bit_width != 32
				    || arr_info->type.is_secret || arr_info->type.element->is_secret)
					return std::nullopt;
				const ExpressionInfo* slot_idx_info = m_semantics.Get(idx_expr->second.get());
				if (!slot_idx_info || !slot_idx_info->type.IsConcreteInteger()
				    || slot_idx_info->type.is_signed || slot_idx_info->type.is_secret
				    || slot_idx_info->type.bit_width > 64)
					return std::nullopt;

				// RHS of `>>` must be `(k & 1) << 4` or `(k & 1) * 16` where `k` is unsigned.
				const Expr* sh_amt = shift_expr->second.get();
				const Expr* bit0_expr = nullptr;
				if (sh_amt->kind == Expr::Kind::Binary && sh_amt->text == "<<"
				    && is_const_u64(sh_amt->second.get(), 4u))
					bit0_expr = sh_amt->first.get();
				else if (sh_amt->kind == Expr::Kind::Binary && sh_amt->text == "*")
				{
					if (is_const_u64(sh_amt->second.get(), 16u))
						bit0_expr = sh_amt->first.get();
					else if (is_const_u64(sh_amt->first.get(), 16u))
						bit0_expr = sh_amt->second.get();
				}
				if (!bit0_expr || bit0_expr->kind != Expr::Kind::Binary
				    || bit0_expr->text != "&" || !bit0_expr->first || !bit0_expr->second)
					return std::nullopt;
				const Expr* k_expr = nullptr;
				if (is_const_u64(bit0_expr->second.get(), 1u))
					k_expr = bit0_expr->first.get();
				else if (is_const_u64(bit0_expr->first.get(), 1u))
					k_expr = bit0_expr->second.get();
				else
					return std::nullopt;
				const ExpressionInfo* k_info = m_semantics.Get(k_expr);
				if (!k_info || !k_info->type.IsConcreteInteger() || k_info->type.is_signed
				    || k_info->type.is_secret || k_info->type.bit_width > 64)
					return std::nullopt;

				auto unwrap_unsigned_widening_cast = [&](const Expr* e) -> const Expr*
				{
					while (e && e->kind == Expr::Kind::Call && e->arguments.size() == 1)
					{
						const ExpressionInfo* ci = m_semantics.Get(e);
						const ExpressionInfo* ai = m_semantics.Get(e->arguments[0].get());
						if (!ci || !ai || !ci->is_type_conversion
						    || !ci->type.IsConcreteInteger() || ci->type.is_signed
						    || !ai->type.IsConcreteInteger() || ai->type.is_signed
						    || ci->type.bit_width < ai->type.bit_width)
							break;
						e = e->arguments[0].get();
					}
					return e;
				};
				auto expr_has_no_calls = [&](auto&& self, const Expr* e) -> bool
				{
					if (!e)
						return true;
					if (e->kind == Expr::Kind::Call)
					{
						const ExpressionInfo* ci = m_semantics.Get(e);
						if (!ci || !ci->is_type_conversion)
							return false;
					}
					if (!self(self, e->first.get()) || !self(self, e->second.get())
					    || !self(self, e->third.get()))
						return false;
					for (const auto& a: e->arguments)
						if (!self(self, a.get()))
							return false;
					for (const auto& it: e->initializers)
						if (!self(self, it.value.get()))
							return false;
					return true;
				};
				// Preserve exact left-to-right evaluation order: never move the `arr[idx]`
				// memory load across a potentially side-effecting shift operand `k_expr`
				// (or index expression).
				if (!expr_has_no_calls(expr_has_no_calls, k_expr)
				    || !expr_has_no_calls(expr_has_no_calls, idx_expr->second.get()))
					return std::nullopt;

				const bool is_be =
					m_target_data && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian;
				LLVMTypeRef i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVMTypeRef i16_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 16);

				auto to_u64 = [&](LLVMValueRef v, const char* nm) -> LLVMValueRef
				{
					if (LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(v)) == 64)
						return v;
					return LLVM().LLVMBuildZExt(m_builder.get(), v, i64_ty, nm);
				};

				// Re-emitting a `const` local's initializer at a later use site is only
				// sound when every leaf is a pure immutable scalar (const local, unmutated
				// non-out parameter, or const global) with zero memory reads or traps.
				auto is_immutable_pure_scalar_expr = [&](auto&& self, const Expr* e) -> bool
				{
					if (!e)
						return false;
					if (e->kind == Expr::Kind::Integer)
						return true;
					if (e->kind == Expr::Kind::Name)
					{
						const ExpressionInfo* ei = m_semantics.Get(e);
						if (!ei || !ei->symbol || !ei->type.IsConcreteInteger()
						    || ei->type.is_secret)
							return false;
						if (const Local* l = LookupLocal(e->text, ei->symbol))
						{
							if (l->is_const)
								return true;
							if (m_current_symbol)
								for (const ParameterSymbol& p: m_current_symbol->parameters)
									if (p.symbol == ei->symbol)
										return !p.out
										    && m_mutated_local_symbols.count(p.symbol) == 0;
							return false;
						}
						if (const auto rg = m_semantics.resolved_globals.find(e);
						    rg != m_semantics.resolved_globals.end())
							return m_const_globals.count(rg->second) != 0;
						return m_const_globals.count(e->text) != 0;
					}
					if (e->kind == Expr::Kind::Unary
					    && (e->text == "+" || e->text == "-" || e->text == "~"))
						return self(self, e->first.get());
					if (e->kind == Expr::Kind::Binary
					    && (e->text == "+" || e->text == "-" || e->text == "*"
					        || e->text == "&" || e->text == "|" || e->text == "^"
					        || e->text == "<<" || e->text == ">>"))
						return self(self, e->first.get()) && self(self, e->second.get());
					if (e->kind == Expr::Kind::Call && e->arguments.size() == 1)
					{
						const ExpressionInfo* ci = m_semantics.Get(e);
						if (ci && ci->is_type_conversion && ci->type.IsConcreteInteger()
						    && !ci->type.is_secret)
							return self(self, e->arguments[0].get());
					}
					return false;
				};

				// Try to match `slot_idx == base + usize((k >> 1) & M)` (tracing only through
				// an immutable `const` local declared outside `wrapping` whose base expression
				// is pure and immutable, and requiring `k` to be an immutable local binding).
				const Expr*   base_expr          = nullptr;
				std::uint64_t mask_m             = 0;
				bool          matched_decomposed = false;
				if (k_expr->kind == Expr::Kind::Name && k_info->symbol != nullptr)
				{
					const Local* k_local = LookupLocal(k_expr->text, k_info->symbol);
					if (k_local && k_local->is_const)
					{
						const Expr* slot_src            = idx_expr->second.get();
						bool        expanded_const_init = false;
						if (slot_src->kind == Expr::Kind::Name)
						{
							const Local* sl = LookupLocal(slot_src->text, slot_idx_info->symbol);
							if (sl && sl->is_const && sl->const_init_expr
							    && !sl->const_init_in_wrapping
							    && expr_has_no_calls(expr_has_no_calls, sl->const_init_expr))
							{
								slot_src            = sl->const_init_expr;
								expanded_const_init = true;
							}
						}
						auto base_ok = [&](const Expr* be) -> bool
						{
							return expanded_const_init
								? is_immutable_pure_scalar_expr(is_immutable_pure_scalar_expr, be)
								: expr_has_no_calls(expr_has_no_calls, be);
						};
						auto match_half_shift = [&](const Expr* term,
						                            std::uint64_t& m_out) -> bool
						{
							term = unwrap_unsigned_widening_cast(term);
							if (!term || term->kind != Expr::Kind::Binary)
								return false;
							const Expr* shr_e = nullptr;
							if (term->text == "&")
							{
								if (auto mv = TryEvalPureUnsignedConst(term->second.get()))
								{
									m_out = *mv;
									shr_e = term->first.get();
								}
								else if (auto mv2 = TryEvalPureUnsignedConst(term->first.get()))
								{
									m_out = *mv2;
									shr_e = term->second.get();
								}
								else
									return false;
							}
							else if (term->text == ">>")
							{
								const std::uint32_t kw = k_info->type.bit_width;
								m_out = (kw >= 64) ? (~std::uint64_t{0} >> 1)
								                   : ((std::uint64_t{1} << (kw - 1)) - 1u);
								shr_e = term;
							}
							else
								return false;
							shr_e = unwrap_unsigned_widening_cast(shr_e);
							if (!shr_e || shr_e->kind != Expr::Kind::Binary || shr_e->text != ">>"
							    || !is_const_u64(shr_e->second.get(), 1u))
								return false;
							const Expr* k2 = unwrap_unsigned_widening_cast(shr_e->first.get());
							if (!k2 || k2->kind != Expr::Kind::Name)
								return false;
							const ExpressionInfo* k2_info = m_semantics.Get(k2);
							return k2_info && k2_info->symbol == k_info->symbol;
						};

						std::uint64_t m_val = 0;
						if (slot_src->kind == Expr::Kind::Binary && slot_src->text == "+")
						{
							if (match_half_shift(slot_src->second.get(), m_val)
							    && base_ok(slot_src->first.get()))
							{
								const ExpressionInfo* bi = m_semantics.Get(slot_src->first.get());
								if (bi && bi->type.IsConcreteInteger() && !bi->type.is_signed
								    && !bi->type.is_secret && bi->type.bit_width <= 64
								    && m_val < (std::uint64_t{1} << 62))
								{
									base_expr          = slot_src->first.get();
									mask_m             = m_val;
									matched_decomposed = true;
								}
							}
							else if (match_half_shift(slot_src->first.get(), m_val)
							         && base_ok(slot_src->second.get()))
							{
								const ExpressionInfo* bi = m_semantics.Get(slot_src->second.get());
								if (bi && bi->type.IsConcreteInteger() && !bi->type.is_signed
								    && !bi->type.is_secret && bi->type.bit_width <= 64
								    && m_val < (std::uint64_t{1} << 62))
								{
									base_expr          = slot_src->second.get();
									mask_m             = m_val;
									matched_decomposed = true;
								}
							}
						}
					}
				}

				// Emit array base pointer cleanly (preserves normal evaluation order).
				Value        seq     = EmitExpression(*idx_expr->first);
				LLVMValueRef arr_ptr = SequencePointer(seq);
				if (!arr_ptr)
					return std::nullopt;

				LLVMValueRef elem_ptr = nullptr;
				if (matched_decomposed)
				{
					Value        base_v   = EmitExpression(*base_expr);
					Value        k_v      = EmitExpression(*k_expr);
					LLVMValueRef base64   = to_u64(base_v.value, "packed16.base64");
					LLVMValueRef base_ptr = BuildInBoundsNUWGEP2(
						i32_ty, arr_ptr, &base64, 1, "packed16.base"
					);
					LLVMValueRef k64    = to_u64(k_v.value, "packed16.k64");
					const std::uint64_t m16 = (mask_m << 1) | 1u;
					LLVMValueRef idx16  = LLVM().LLVMBuildAnd(
                        m_builder.get(),
                        k64,
                        LLVM().LLVMConstInt(i64_ty, m16, false),
                        "packed16.idx"
                    );
					if (is_be)
						idx16 = LLVM().LLVMBuildXor(
							m_builder.get(),
							idx16,
							LLVM().LLVMConstInt(i64_ty, 1u, false),
							"packed16.be"
						);
					elem_ptr = BuildInBoundsNUWGEP2(
						i16_ty, base_ptr, &idx16, 1, "packed16.ptr"
					);
				}
				else
				{
					Value        idx_v = EmitExpression(*idx_expr->second);
					Value        k_v   = EmitExpression(*k_expr);
					LLVMValueRef idx64 = to_u64(idx_v.value, "packed16.slot64");
					LLVMValueRef shl   = LLVM().LLVMBuildShl(
                        m_builder.get(),
                        idx64,
                        LLVM().LLVMConstInt(i64_ty, 1u, false),
                        "packed16.shl"
                    );
					if (LLVM().LLVMIsAInstruction(shl))
						LLVM().LLVMSetNUW(shl, 1);
					LLVMValueRef h64 = LLVM().LLVMBuildAnd(
						m_builder.get(),
						to_u64(k_v.value, "packed16.k64"),
						LLVM().LLVMConstInt(i64_ty, 1u, false),
						"packed16.half"
					);
					if (is_be)
						h64 = LLVM().LLVMBuildXor(
							m_builder.get(),
							h64,
							LLVM().LLVMConstInt(i64_ty, 1u, false),
							"packed16.be"
						);
					LLVMValueRef idx16 =
						LLVM().LLVMBuildOr(m_builder.get(), shl, h64, "packed16.idx");
					elem_ptr = BuildInBoundsNUWGEP2(
						i16_ty, arr_ptr, &idx16, 1, "packed16.ptr"
					);
				}

				LLVMValueRef ld16 =
					LLVM().LLVMBuildLoad2(m_builder.get(), i16_ty, elem_ptr, "packed16.ld");
				LLVM().LLVMSetAlignment(ld16, 2);
				Value result;
				result.type  = type;
				result.value = LLVM().LLVMBuildZExt(m_builder.get(), ld16, i32_ty, "packed16.u32");
				return result;
			}

			// Helper: matches `o + 1` or `1 + o` where `o` is a pure named unsigned local/param.
			const void* MatchPureIndexPlusOne(const Expr* expr, const Expr*& base_name_out) const
			{
				if (!expr || expr->kind != Expr::Kind::Binary || expr->text != "+"
				    || !expr->first || !expr->second)
					return nullptr;
				auto is_one = [&](const Expr* e)
				{
					auto v = TryEvalPureUnsignedConst(e);
					return v.has_value() && *v == 1u;
				};
				const Expr* cand = nullptr;
				if (is_one(expr->second.get()))
					cand = expr->first.get();
				else if (is_one(expr->first.get()))
					cand = expr->second.get();
				else
					return nullptr;
				if (!cand || cand->kind != Expr::Kind::Name)
					return nullptr;
				const ExpressionInfo* ci = m_semantics.Get(cand);
				if (!ci || !ci->symbol || !ci->type.IsConcreteInteger() || ci->type.is_signed
				    || ci->type.is_secret || ci->type.bit_width > 64)
					return nullptr;
				base_name_out = cand;
				return ci->symbol;
			}

			// Paired adjacent `u32` load fusion (little-endian):
			//   `u64(arr[o]) | (u64(arr[o + 1]) << 32u64)`
			// where `arr` is a verified `u32[]`/`u32[N]` (4-byte aligned, non-raw-ptr,
			// non-secret, non-unsafe) and `o` is the exact same pure named index -> single
			// `load i64 align 4` (`movq (%arr, %o, 4)`).
			std::optional<Value> TryEmitPairedU32Load64(
				const Expr& expression,
				const Type& type
			)
			{
				if (expression.text != "|" || m_current_function_has_unsafe
				    || m_wrapping_depth != 0
				    || !type.IsConcreteInteger() || type.is_signed || type.bit_width != 64
				    || type.is_secret || !expression.first || !expression.second)
					return std::nullopt;
				if (m_target_data && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
					return std::nullopt;

				auto match_u64_cast_of_u32_idx = [&](const Expr* e,
				                                     const Expr*& arr_out,
				                                     const Expr*& idx_out) -> bool
				{
					if (!e || e->kind != Expr::Kind::Call || e->arguments.size() != 1)
						return false;
					const ExpressionInfo* ci = m_semantics.Get(e);
					if (!ci || !ci->is_type_conversion || !ci->type.IsConcreteInteger()
					    || ci->type.is_signed || ci->type.bit_width != 64 || ci->type.is_secret)
						return false;
					const Expr* inner = e->arguments[0].get();
					if (!inner || inner->kind != Expr::Kind::Index || !inner->first
					    || !inner->second || InvolvesRawPointerDereference(inner->first.get()))
						return false;
					const ExpressionInfo* ai = m_semantics.Get(inner->first.get());
					if (!ai
					    || (ai->type.kind != Type::Kind::Slice
					        && ai->type.kind != Type::Kind::Array)
					    || !ai->type.element || !ai->type.element->IsConcreteInteger()
					    || ai->type.element->is_signed || ai->type.element->bit_width != 32
					    || ai->type.is_secret || ai->type.element->is_secret)
						return false;
					if (inner->first->kind != Expr::Kind::Name)
						return false;
					arr_out = inner->first.get();
					idx_out = inner->second.get();
					return true;
				};

				auto try_pair = [&](const Expr* lo_side, const Expr* hi_side) -> std::optional<Value>
				{
					if (!hi_side || hi_side->kind != Expr::Kind::Binary || hi_side->text != "<<"
					    || !hi_side->first || !hi_side->second)
						return std::nullopt;
					auto sh = TryEvalPureUnsignedConst(hi_side->second.get());
					if (!sh.has_value() || *sh != 32u)
						return std::nullopt;
					const Expr* lo_arr = nullptr;
					const Expr* lo_idx = nullptr;
					const Expr* hi_arr = nullptr;
					const Expr* hi_idx = nullptr;
					if (!match_u64_cast_of_u32_idx(lo_side, lo_arr, lo_idx)
					    || !match_u64_cast_of_u32_idx(hi_side->first.get(), hi_arr, hi_idx))
						return std::nullopt;
					const ExpressionInfo* lai = m_semantics.Get(lo_arr);
					const ExpressionInfo* hai = m_semantics.Get(hi_arr);
					if (!lai || !hai || !lai->symbol || lai->symbol != hai->symbol)
						return std::nullopt;
					if (lo_idx->kind != Expr::Kind::Name)
						return std::nullopt;
					const ExpressionInfo* lii = m_semantics.Get(lo_idx);
					const Expr*           hi_base = nullptr;
					const void*           hi_sym  = MatchPureIndexPlusOne(hi_idx, hi_base);
					if (!lii || !lii->symbol || !hi_sym || lii->symbol != hi_sym)
						return std::nullopt;
					Value        seq     = EmitExpression(*lo_arr);
					LLVMValueRef arr_ptr = SequencePointer(seq);
					if (!arr_ptr)
						return std::nullopt;
					Value        iv     = EmitExpression(*lo_idx);
					LLVMTypeRef  i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
					LLVMTypeRef  i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
					LLVMValueRef idx64  = iv.value;
					if (LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(idx64)) != 64)
						idx64 = LLVM().LLVMBuildZExt(m_builder.get(), idx64, i64_ty, "u32pair.i64");
					LLVMValueRef base_ptr =
						BuildInBoundsNUWGEP2(i32_ty, arr_ptr, &idx64, 1, "u32pair.ld.ptr");
					LLVMValueRef ld64 =
						LLVM().LLVMBuildLoad2(m_builder.get(), i64_ty, base_ptr, "u32pair.ld64");
					LLVM().LLVMSetAlignment(ld64, 4);
					Value res;
					res.type  = type;
					res.value = ld64;
					return res;
				};

				if (auto r = try_pair(expression.first.get(), expression.second.get()))
					return r;
				return try_pair(expression.second.get(), expression.first.get());
			}

			// Paired adjacent `u32` store fusion (little-endian):
			//   `arr[o] = u32(v [& 0xffffffffu64]); arr[o + 1] = u32(v >> 32u64);`
			// (in either order) where `arr` is a verified `u32[]`/`u32[N]` and `o`, `v` are
			// non-escaped pure named locals/params -> single `store i64 align 4` (`movq`).
			bool TryEmitPairedU32Store64(const Stmt& s0, const Stmt& s1)
			{
				if (m_current_function_has_unsafe || m_wrapping_depth != 0
				    || s0.kind != Stmt::Kind::Assignment
				    || s1.kind != Stmt::Kind::Assignment || s0.operation != "="
				    || s1.operation != "=" || !s0.condition || !s0.expression || !s1.condition
				    || !s1.expression)
					return false;
				if (m_target_data && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
					return false;

				auto is_unaliased_local_or_val_param = [&](const void* sym) -> bool
				{
					if (!sym || m_escaped_local_symbols.count(sym) != 0)
						return false;
					if (m_current_symbol)
						for (const ParameterSymbol& p: m_current_symbol->parameters)
							if (p.symbol == sym)
								return !p.out;
					return m_local_var_symbols.count(sym) != 0;
				};

				struct SplitStore
				{
					const Expr* arr      = nullptr;
					const void* arr_sym  = nullptr;
					const Expr* idx      = nullptr;
					const Expr* val_name = nullptr;
					const void* val_sym  = nullptr;
					bool        is_hi    = false;
				};

				auto parse_split_store = [&](const Stmt& st, SplitStore& out) -> bool
				{
					const Expr* lhs = st.condition.get();
					const Expr* rhs = st.expression.get();
					if (!lhs || lhs->kind != Expr::Kind::Index || !lhs->first || !lhs->second
					    || lhs->first->kind != Expr::Kind::Name
					    || InvolvesRawPointerDereference(lhs->first.get()))
						return false;
					const ExpressionInfo* ai = m_semantics.Get(lhs->first.get());
					if (!ai || !ai->symbol
					    || (ai->type.kind != Type::Kind::Slice
					        && ai->type.kind != Type::Kind::Array)
					    || !ai->type.element || !ai->type.element->IsConcreteInteger()
					    || ai->type.element->is_signed || ai->type.element->bit_width != 32
					    || ai->type.is_secret || ai->type.element->is_secret)
						return false;
					if (!rhs || rhs->kind != Expr::Kind::Call || rhs->arguments.size() != 1)
						return false;
					const ExpressionInfo* ci = m_semantics.Get(rhs);
					if (!ci || !ci->is_type_conversion || !ci->type.IsConcreteInteger()
					    || ci->type.is_signed || ci->type.bit_width != 32 || ci->type.is_secret)
						return false;
					const Expr* arg = rhs->arguments[0].get();
					if (!arg)
						return false;
					const Expr* v_expr = nullptr;
					bool        hi     = false;
					if (arg->kind == Expr::Kind::Name)
					{
						v_expr = arg;
						hi     = false;
					}
					else if (arg->kind == Expr::Kind::Binary && arg->text == "&" && arg->first
					         && arg->second)
					{
						auto m0 = TryEvalPureUnsignedConst(arg->second.get());
						auto m1 = TryEvalPureUnsignedConst(arg->first.get());
						if (m0.has_value() && *m0 == 0xffff'ffffu && arg->first->kind == Expr::Kind::Name)
							v_expr = arg->first.get();
						else if (m1.has_value() && *m1 == 0xffff'ffffu
						         && arg->second->kind == Expr::Kind::Name)
							v_expr = arg->second.get();
						else
							return false;
						hi = false;
					}
					else if (arg->kind == Expr::Kind::Binary && arg->text == ">>" && arg->first
					         && arg->second && arg->first->kind == Expr::Kind::Name)
					{
						auto sh = TryEvalPureUnsignedConst(arg->second.get());
						if (!sh.has_value() || *sh != 32u)
							return false;
						v_expr = arg->first.get();
						hi     = true;
					}
					else
						return false;
					const ExpressionInfo* vi = m_semantics.Get(v_expr);
					if (!vi || !vi->symbol || !vi->type.IsConcreteInteger() || vi->type.is_signed
					    || vi->type.bit_width != 64 || vi->type.is_secret
					    || !is_unaliased_local_or_val_param(vi->symbol))
						return false;
					out.arr      = lhs->first.get();
					out.arr_sym  = ai->symbol;
					out.idx      = lhs->second.get();
					out.val_name = v_expr;
					out.val_sym  = vi->symbol;
					out.is_hi    = hi;
					return true;
				};

				SplitStore a, b;
				if (!parse_split_store(s0, a) || !parse_split_store(s1, b))
					return false;
				if (a.arr_sym != b.arr_sym || a.val_sym != b.val_sym || a.is_hi == b.is_hi)
					return false;
				const SplitStore& lo = a.is_hi ? b : a;
				const SplitStore& hi = a.is_hi ? a : b;
				if (lo.idx->kind != Expr::Kind::Name)
					return false;
				const ExpressionInfo* lii = m_semantics.Get(lo.idx);
				const Expr*           hi_base = nullptr;
				const void*           hi_sym  = MatchPureIndexPlusOne(hi.idx, hi_base);
				if (!lii || !lii->symbol || !hi_sym || lii->symbol != hi_sym
				    || !is_unaliased_local_or_val_param(lii->symbol))
					return false;

				Value        seq     = EmitExpression(*lo.arr);
				LLVMValueRef arr_ptr = SequencePointer(seq);
				if (!arr_ptr)
					return false;
				Value        iv     = EmitExpression(*lo.idx);
				Value        vv     = EmitExpression(*lo.val_name);
				LLVMTypeRef  i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef  i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
				LLVMValueRef idx64  = iv.value;
				if (LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(idx64)) != 64)
					idx64 = LLVM().LLVMBuildZExt(m_builder.get(), idx64, i64_ty, "u32pair.i64");
				LLVMValueRef base_ptr =
					BuildInBoundsNUWGEP2(i32_ty, arr_ptr, &idx64, 1, "u32pair.st.ptr");
				LLVMValueRef st = LLVM().LLVMBuildStore(m_builder.get(), vv.value, base_ptr);
				LLVM().LLVMSetAlignment(st, 4);
				return true;
			}

			LLVMValueRef LoadIndexCursorPtr(const Local& local)
			{
				if (local.index_cursor_is_const)
					return local.pointer;
				LLVMTypeRef ptr_ty = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
				return LLVM().LLVMBuildLoad2(
					m_builder.get(), ptr_ty, local.address, "idxcur.dp"
				);
			}

			const Local* LookupIndexCursorLocal(
				const Expr* expr,
				const void* required_slice_sym
			) const
			{
				if (!expr || expr->kind != Expr::Kind::Name)
					return nullptr;
				const ExpressionInfo* ei = m_semantics.Get(expr);
				if (!ei || !ei->symbol)
					return nullptr;
				const Local* local = LookupLocal(expr->text, ei->symbol);
				if (!local || !local->is_index_cursor
				    || local->index_cursor_slice_sym != required_slice_sym)
					return nullptr;
				return local;
			}

			// Emits a plain modular `gep i8` (NO `inbounds`, NO `nuw`) for `cur`,
			// `cur + delta`, `delta + cur`, or `cur - delta` relative to `slice_sym`.
			LLVMValueRef TryEmitIndexCursorPtrExpr(const Expr& expr, const void* slice_sym)
			{
				if (const Local* direct = LookupIndexCursorLocal(&expr, slice_sym))
					return LoadIndexCursorPtr(*direct);
				if (expr.kind != Expr::Kind::Binary
				    || (expr.text != "+" && expr.text != "-") || !expr.first || !expr.second)
					return nullptr;
				LLVMTypeRef i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
				LLVMTypeRef i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				auto to_i64 = [&](Value v) -> LLVMValueRef
				{
					LLVMValueRef val = v.value;
					if (val && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(val)) == LLVMIntegerTypeKind
					    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(val)) != 64)
						val = LLVM().LLVMBuildIntCast2(
							m_builder.get(), val, i64_ty, v.type.is_signed, "idxcur.off"
						);
					return val;
				};
				if (const Local* lhs = LookupIndexCursorLocal(expr.first.get(), slice_sym))
				{
					LLVMValueRef dp    = LoadIndexCursorPtr(*lhs);
					LLVMValueRef delta = to_i64(EmitExpression(*expr.second));
					if (!delta)
						return nullptr;
					if (expr.text == "-")
						delta = LLVM().LLVMBuildNeg(m_builder.get(), delta, "idxcur.neg");
					return LLVM().LLVMBuildGEP2(
						m_builder.get(), i8_ty, dp, &delta, 1, "idxcur.derived"
					);
				}
				if (expr.text == "+")
				{
					if (const Local* rhs = LookupIndexCursorLocal(expr.second.get(), slice_sym))
					{
						LLVMValueRef delta = to_i64(EmitExpression(*expr.first));
						LLVMValueRef dp    = LoadIndexCursorPtr(*rhs);
						if (!delta)
							return nullptr;
						return LLVM().LLVMBuildGEP2(
							m_builder.get(), i8_ty, dp, &delta, 1, "idxcur.derived"
						);
					}
				}
				return nullptr;
			}

			// Emits an element pointer directly from a D10 slice-index cursor for `S[idx]`:
			//   - `S[cur]`     -> `%dp` directly (0 GEPs)
			//   - `S[cur + k]` -> `inbounds nuw gep i8 %dp, k` when `allow_inbounds && m_wrapping_depth == 0`
			//                     (verifier proved non-overflowing `cur + k < S.len`, so `0 <= cur <= cur + k <= S.len`),
			//                     else plain `gep i8`
			//   - `S[cur - d]` -> ALWAYS plain `gep i8 %dp, -d` (NO `inbounds`, closing wrap/OOB-cursor corner case).
			LLVMValueRef TryEmitIndexCursorElementPtr(
				const Expr* slice_expr,
				const Expr* idx_expr,
				bool        allow_inbounds,
				const char* name
			)
			{
				if (!slice_expr || !idx_expr || slice_expr->kind != Expr::Kind::Name
				    || m_index_cursor_vars.empty())
					return nullptr;
				const ExpressionInfo* si = m_semantics.Get(slice_expr);
				if (!si || !si->symbol || si->type.kind != Type::Kind::Slice || !si->type.element
				    || si->type.element->kind != Type::Kind::Integer
				    || si->type.element->bit_width != 8)
					return nullptr;
				const void* slice_sym = si->symbol;
				if (const Local* direct = LookupIndexCursorLocal(idx_expr, slice_sym))
					return LoadIndexCursorPtr(*direct);
				if (idx_expr->kind != Expr::Kind::Binary
				    || (idx_expr->text != "+" && idx_expr->text != "-") || !idx_expr->first
				    || !idx_expr->second)
					return nullptr;
				LLVMTypeRef i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
				LLVMTypeRef i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				auto to_i64 = [&](const Value& v) -> LLVMValueRef
				{
					LLVMValueRef val = v.value;
					if (val && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(val)) == LLVMIntegerTypeKind
					    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(val)) != 64)
						val = LLVM().LLVMBuildIntCast2(
							m_builder.get(), val, i64_ty, v.type.is_signed, "idxcur.off"
						);
					return val;
				};
				if (const Local* lhs = LookupIndexCursorLocal(idx_expr->first.get(), slice_sym))
				{
					LLVMValueRef dp    = LoadIndexCursorPtr(*lhs);
					Value        off_v = EmitExpression(*idx_expr->second);
					LLVMValueRef delta = to_i64(off_v);
					if (!delta)
						return nullptr;
					if (idx_expr->text == "+")
					{
						if (allow_inbounds && m_wrapping_depth == 0 && !off_v.type.is_signed)
							return BuildInBoundsNUWGEP2(i8_ty, dp, &delta, 1, name, true);
						return LLVM().LLVMBuildGEP2(m_builder.get(), i8_ty, dp, &delta, 1, name);
					}
					LLVMValueRef neg_delta =
						LLVM().LLVMBuildNeg(m_builder.get(), delta, "idxcur.neg");
					return LLVM().LLVMBuildGEP2(m_builder.get(), i8_ty, dp, &neg_delta, 1, name);
				}
				if (idx_expr->text == "+")
				{
					if (const Local* rhs =
					        LookupIndexCursorLocal(idx_expr->second.get(), slice_sym))
					{
						Value        off_v = EmitExpression(*idx_expr->first);
						LLVMValueRef delta = to_i64(off_v);
						LLVMValueRef dp    = LoadIndexCursorPtr(*rhs);
						if (!delta)
							return nullptr;
						if (allow_inbounds && m_wrapping_depth == 0 && !off_v.type.is_signed)
							return BuildInBoundsNUWGEP2(i8_ty, dp, &delta, 1, name, true);
						return LLVM().LLVMBuildGEP2(m_builder.get(), i8_ty, dp, &delta, 1, name);
					}
				}
				return nullptr;
			}

			std::optional<Value> TryEmitIndexCursorCompare(
				const Expr& expression,
				const Type& type
			)
			{
				if (type != Type::Bool() || !expression.first || !expression.second)
					return std::nullopt;
				const auto cmp_it = m_index_cursor_ptr_cmps.find(&expression);
				if (cmp_it == m_index_cursor_ptr_cmps.end())
					return std::nullopt;
				const void*  slice_sym = cmp_it->second;
				const Local* cur_local = nullptr;
				const Expr*  lim_expr  = nullptr;
				std::string  op        = expression.text;
				if ((cur_local = LookupIndexCursorLocal(expression.first.get(), slice_sym))
				    != nullptr)
					lim_expr = expression.second.get();
				else if ((cur_local = LookupIndexCursorLocal(expression.second.get(), slice_sym))
				         != nullptr)
				{
					lim_expr = expression.first.get();
					if (op == "<")
						op = ">";
					else if (op == "<=")
						op = ">=";
					else if (op == ">")
						op = "<";
					else if (op == ">=")
						op = "<=";
				}
				if (!cur_local || !lim_expr || !cur_local->index_cursor_base_ptr)
					return std::nullopt;
				LLVMValueRef dp     = LoadIndexCursorPtr(*cur_local);
				Value        lim_v  = EmitExpression(*lim_expr);
				LLVMTypeRef  i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
				LLVMTypeRef  i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
				LLVMValueRef lim64  = lim_v.value;
				if (!lim64)
					return std::nullopt;
				if (LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(lim64)) == LLVMIntegerTypeKind
				    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(lim64)) != 64)
					lim64 = LLVM().LLVMBuildIntCast2(
						m_builder.get(), lim64, i64_ty, false, "idxcur.lim64"
					);
				LLVMValueRef dp_lim = BuildInBoundsNUWGEP2(
					i8_ty, cur_local->index_cursor_base_ptr, &lim64, 1, "idxcur.lim", true
				);
				LLVMIntPredicate pred = LLVMIntULT;
				if (op == "<")
					pred = LLVMIntULT;
				else if (op == "<=")
					pred = LLVMIntULE;
				else if (op == ">")
					pred = LLVMIntUGT;
				else if (op == ">=")
					pred = LLVMIntUGE;
				else
					return std::nullopt;
				Value res;
				res.type  = type;
				res.value = LLVM().LLVMBuildICmp(
					m_builder.get(), pred, dp, dp_lim, "idxcur.cmp"
				);
				return res;
			}

			Value EmitBinary(const Expr& expression, const Type& type)
			{
				if (expression.text == "&&" || expression.text == "||")
					return EmitShortCircuit(expression);
				if (auto tail_cmp = TryEmitTailSliceLenCompare(expression, type))
					return *tail_cmp;
				if (auto idx_cmp = TryEmitIndexCursorCompare(expression, type))
					return *idx_cmp;
				if (auto packed16 = TryEmitPackedU16Load(expression, type))
					return *packed16;
				if (auto paired64 = TryEmitPairedU32Load64(expression, type))
					return *paired64;
				Value left  = EmitExpression(*expression.first);
				Value right = EmitExpression(*expression.second);
				Value result;
				result.type = type;
				if (left.type.IsConcreteFloat() || left.type.IsFloatVector())
				{
					result.value =
						EmitFloatingOperation(expression.text, left.value, right.value, "floating");
					return result;
				}
				if (expression.text == "==")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntEQ,
						left.value,
						right.value,
						"eq"
					);
				else if (expression.text == "!=")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						LLVMIntNE,
						left.value,
						right.value,
						"ne"
					);
				else if (expression.text == "<")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSLT : LLVMIntULT,
						left.value,
						right.value,
						"lt"
					);
				else if (expression.text == "<=")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSLE : LLVMIntULE,
						left.value,
						right.value,
						"le"
					);
				else if (expression.text == ">")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSGT : LLVMIntUGT,
						left.value,
						right.value,
						"gt"
					);
				else if (expression.text == ">=")
					result.value = LLVM().LLVMBuildICmp(
						m_builder.get(),
						left.type.is_signed ? LLVMIntSGE : LLVMIntUGE,
						left.value,
						right.value,
						"ge"
					);
				else
				{
					if (expression.text == "/" && m_wrapping_depth == 0
					    && !m_current_function_has_unsafe && left.type.IsConcreteInteger()
					    && !left.type.is_signed && !left.type.is_secret
					    && (left.type.bit_width == 8 || left.type.bit_width == 16
					        || left.type.bit_width == 32 || left.type.bit_width == 64))
					{
						if (auto d_val = EvaluateConstPredicateInt128(*expression.second))
						{
							const UInt128 max_u =
								left.type.bit_width == 64
									? ~std::uint64_t{0}
									: ((std::uint64_t{1} << left.type.bit_width) - 1);
							if (*d_val > 1
							    && static_cast<UInt128>(*d_val) <= max_u
							    && IsExactDivisibleExpr(
									*expression.first,
									left.type,
									static_cast<std::uint64_t>(*d_val)
								))
							{
								result.value = LLVM().LLVMBuildExactUDiv(
									m_builder.get(),
									left.value,
									right.value,
									"udiv.exact"
								);
								return result;
							}
						}
					}
					result.value = EmitIntegerOperation(
						expression.text,
						left.value,
						right.value,
						left.type,
						"binary"
					);
				}
				return result;
			}

			std::optional<Int128> EvaluateConstPredicateInt128(const Expr& expr) const
			{
				if (expr.kind == Expr::Kind::Integer)
				{
					if (expr.integer_value > static_cast<UInt128>(
												 std::numeric_limits<std::uint64_t>::max()))
						return std::nullopt;
					return static_cast<Int128>(expr.integer_value);
				}
				if (expr.kind == Expr::Kind::Unary && expr.first)
				{
					auto inner = EvaluateConstPredicateInt128(*expr.first);
					if (!inner)
						return std::nullopt;
					if (expr.text == "+")
						return *inner;
					if (expr.text == "-")
						return -(*inner);
					return std::nullopt;
				}
				if (expr.kind == Expr::Kind::Name || expr.kind == Expr::Kind::Member)
				{
					// Resolve module-scoped global constants strictly via resolved_globals
					// (never bare text lookup across .rhi imports).
					const auto rg = m_semantics.resolved_globals.find(&expr);
					if (rg == m_semantics.resolved_globals.end())
						return std::nullopt;
					const auto git = m_global_int_values.find(rg->second);
					const auto sym = m_semantics.globals.find(rg->second);
					if (git == m_global_int_values.end() || sym == m_semantics.globals.end()
					    || !sym->second.type.IsConcreteInteger()
					    || sym->second.type.bit_width > 64)
						return std::nullopt;
					if (sym->second.type.is_signed)
						return static_cast<Int128>(
							SignExtendBits(git->second, sym->second.type.bit_width)
						);
					return static_cast<Int128>(
						MaskBits(git->second, sym->second.type.bit_width)
					);
				}
				return std::nullopt;
			}

			bool IsSelfRefExpr(const Expr& expr) const
			{
				return expr.kind == Expr::Kind::Name && expr.text == "self"
				    && m_semantics.resolved_globals.count(&expr) == 0;
			}

			static std::pair<Int128, Int128> IntTypeBounds128(const Type& type)
			{
				const std::uint32_t w = type.bit_width;
				if (type.is_signed)
				{
					const UInt128 mag = static_cast<UInt128>(1) << (w - 1);
					return {-static_cast<Int128>(mag), static_cast<Int128>(mag - 1)};
				}
				const UInt128 max_u =
					(w == 64) ? static_cast<UInt128>(~std::uint64_t{0})
					          : ((static_cast<UInt128>(1) << w) - 1);
				return {0, static_cast<Int128>(max_u)};
			}

			std::optional<std::pair<Int128, Int128>> ComputeRefinementClosedRange(
				const Type& type
			) const
			{
				if (type.refinement.empty() || !type.IsConcreteInteger()
				    || !(type.bit_width == 8 || type.bit_width == 16 || type.bit_width == 32
				         || type.bit_width == 64))
					return std::nullopt;
				const auto [type_min, type_max] = IntTypeBounds128(type);
				Int128 lo                       = type_min;
				Int128 hi                       = type_max;
				bool   tightened                = false;

				auto apply_conjunct = [&](const auto& self, const Expr* pred) -> void
				{
					if (!pred)
						return;
					if (pred->kind == Expr::Kind::Binary && pred->text == "&&" && pred->first
					    && pred->second)
					{
						self(self, pred->first.get());
						self(self, pred->second.get());
						return;
					}
					if (pred->kind == Expr::Kind::Range && pred->first && pred->second)
					{
						auto rlo = EvaluateConstPredicateInt128(*pred->first);
						auto rhi = EvaluateConstPredicateInt128(*pred->second);
						if (!rlo || !rhi)
							return;
						const Int128 c_lo = *rlo;
						const Int128 c_hi = (pred->text == "..") ? (*rhi - 1) : *rhi;
						if (c_lo > lo)
							lo = c_lo;
						if (c_hi < hi)
							hi = c_hi;
						tightened = true;
						return;
					}
					if (pred->kind == Expr::Kind::Binary && pred->first && pred->second)
					{
						auto tighten = [&](const std::string& op, Int128 c)
						{
							if (op == ">=")
							{
								if (c > lo)
									lo = c;
								tightened = true;
							}
							else if (op == ">")
							{
								if (c + 1 > lo)
									lo = c + 1;
								tightened = true;
							}
							else if (op == "<=")
							{
								if (c < hi)
									hi = c;
								tightened = true;
							}
							else if (op == "<")
							{
								if (c - 1 < hi)
									hi = c - 1;
								tightened = true;
							}
							else if (op == "==")
							{
								if (c > lo)
									lo = c;
								if (c < hi)
									hi = c;
								tightened = true;
							}
						};
						if (IsSelfRefExpr(*pred->first))
						{
							if (auto c = EvaluateConstPredicateInt128(*pred->second))
								tighten(pred->text, *c);
						}
						else if (IsSelfRefExpr(*pred->second))
						{
							if (auto c = EvaluateConstPredicateInt128(*pred->first))
							{
								if (pred->text == "<=")
									tighten(">=", *c);
								else if (pred->text == "<")
									tighten(">", *c);
								else if (pred->text == ">=")
									tighten("<=", *c);
								else if (pred->text == ">")
									tighten("<", *c);
								else if (pred->text == "==")
									tighten("==", *c);
							}
						}
					}
				};

				std::unordered_set<std::string> visited;
				std::string                     cur = type.refinement;
				while (!cur.empty() && visited.insert(cur).second)
				{
					const auto it = m_semantics.type_aliases.find(cur);
					if (it == m_semantics.type_aliases.end())
						break;
					if (it->second.declaration && it->second.declaration->predicate)
						apply_conjunct(apply_conjunct, it->second.declaration->predicate.get());
					cur = it->second.parent_refinement;
				}
				if (!tightened || lo > hi || (lo == type_min && hi == type_max))
					return std::nullopt;
				return std::pair{lo, hi};
			}

			void AttachLoadRangeMetadata(
				LLVMValueRef       load_inst,
				const Type&        elem_type,
				const std::string& direct_const_global_key
			)
			{
				if (!load_inst || !LLVM().LLVMIsAInstruction(load_inst)
				    || m_current_function_has_unsafe || !elem_type.IsConcreteInteger()
				    || elem_type.is_secret
				    || !(elem_type.bit_width == 8 || elem_type.bit_width == 16
				         || elem_type.bit_width == 32 || elem_type.bit_width == 64))
					return;
				const auto [type_min, type_max] = IntTypeBounds128(elem_type);
				Int128 lo                       = type_min;
				Int128 hi                       = type_max;
				bool   have_bound               = false;

				if (!direct_const_global_key.empty())
				{
					const auto cit = m_const_array_info.find(direct_const_global_key);
					if (cit != m_const_array_info.end()
					    && cit->second.is_signed == elem_type.is_signed
					    && cit->second.bit_width == elem_type.bit_width)
					{
						// For definitive internal `const` arrays, the scanned LLVM initializer
						// is the exact finite set of runtime values; never emit a narrower
						// range that contradicts actual constant bytes in memory.
						lo         = cit->second.min_val;
						hi         = cit->second.max_val;
						have_bound = true;
					}
				}
				if (!have_bound)
				{
					if (auto rr = ComputeRefinementClosedRange(elem_type))
					{
						if (rr->first > lo)
							lo = rr->first;
						if (rr->second < hi)
							hi = rr->second;
						have_bound = true;
					}
				}
				if (!have_bound || lo > hi || (lo == type_min && hi == type_max))
					return;
				const std::uint32_t w    = elem_type.bit_width;
				const std::uint64_t mask = (w == 64) ? ~std::uint64_t{0}
				                                     : ((std::uint64_t{1} << w) - 1);
				// Compute half-open modular upper bound `(hi + 1) mod 2^w` in unsigned 128-bit
				// arithmetic (zero C++ signed-overflow UB even at INT64_MAX).
				const std::uint64_t lo_bits =
					static_cast<std::uint64_t>(static_cast<UInt128>(lo)) & mask;
				const std::uint64_t hi_excl_bits =
					static_cast<std::uint64_t>(static_cast<UInt128>(hi) + static_cast<UInt128>(1))
					& mask;
				if (lo_bits == hi_excl_bits)
					return;
				LLVMTypeRef load_ty = LLVM().LLVMTypeOf(load_inst);
				if (!load_ty || LLVM().LLVMGetTypeKind(load_ty) != LLVMIntegerTypeKind
				    || LLVM().LLVMGetIntTypeWidth(load_ty) != w)
					return;
				LLVMValueRef    lo_const = LLVM().LLVMConstInt(load_ty, lo_bits, 0);
				LLVMValueRef    hi_const = LLVM().LLVMConstInt(load_ty, hi_excl_bits, 0);
				LLVMMetadataRef ops[2]   = {
                    LLVM().LLVMValueAsMetadata(lo_const),
                    LLVM().LLVMValueAsMetadata(hi_const),
                };
				LLVMMetadataRef md_node =
					LLVM().LLVMMDNodeInContext2(m_context.get(), ops, 2);
				LLVMValueRef md_val = LLVM().LLVMMetadataAsValue(m_context.get(), md_node);
				const unsigned range_kind =
					LLVM().LLVMGetMDKindIDInContext(m_context.get(), "range", 5);
				LLVM().LLVMSetMetadata(load_inst, range_kind, md_val);
			}

			bool RefinementProvesDivisibleBy(const Type& type, std::uint64_t divisor) const
			{
				if (type.refinement.empty() || divisor <= 1 || !type.IsConcreteInteger()
				    || type.is_signed || type.bit_width > 64)
					return false;
				const UInt128 max_u =
					type.bit_width == 64
						? ~std::uint64_t{0}
						: ((std::uint64_t{1} << type.bit_width) - 1);
				bool proved = false;
				auto scan_pred = [&](const auto& self, const Expr* pred) -> void
				{
					if (!pred || proved)
						return;
					if (pred->kind == Expr::Kind::Binary && pred->text == "&&" && pred->first
					    && pred->second)
					{
						self(self, pred->first.get());
						self(self, pred->second.get());
						return;
					}
					if (pred->kind == Expr::Kind::Binary && pred->text == "==" && pred->first
					    && pred->second)
					{
						auto check_mod_eq_zero = [&](const Expr& mod_expr, const Expr& zero_expr)
						{
							auto z = EvaluateConstPredicateInt128(zero_expr);
							if (!z || *z != 0)
								return;
							if (mod_expr.kind != Expr::Kind::Binary || mod_expr.text != "%"
							    || !mod_expr.first || !mod_expr.second)
								return;
							if (!IsSelfRefExpr(*mod_expr.first))
								return;
							auto k = EvaluateConstPredicateInt128(*mod_expr.second);
							if (!k || *k <= 0 || static_cast<UInt128>(*k) > max_u)
								return;
							if ((static_cast<UInt128>(*k) % static_cast<UInt128>(divisor)) == 0)
								proved = true;
						};
						check_mod_eq_zero(*pred->first, *pred->second);
						check_mod_eq_zero(*pred->second, *pred->first);
					}
				};
				std::unordered_set<std::string> visited;
				std::string                     cur = type.refinement;
				while (!cur.empty() && visited.insert(cur).second && !proved)
				{
					const auto it = m_semantics.type_aliases.find(cur);
					if (it == m_semantics.type_aliases.end())
						break;
					if (it->second.declaration && it->second.declaration->predicate)
						scan_pred(scan_pred, it->second.declaration->predicate.get());
					cur = it->second.parent_refinement;
				}
				return proved;
			}

			bool IsExactDivisibleExpr(
				const Expr&   lhs_expr,
				const Type&   lhs_type,
				std::uint64_t divisor
			) const
			{
				if (divisor <= 1 || m_current_function_has_unsafe || m_wrapping_depth != 0
				    || !lhs_type.IsConcreteInteger() || lhs_type.is_signed || lhs_type.is_secret)
					return false;
				// Gate strictly on direct provenance (index, field, or named binding);
				// never look through casts, wrapping arithmetic, or ternaries.
				if (lhs_expr.kind != Expr::Kind::Index && lhs_expr.kind != Expr::Kind::Member
				    && lhs_expr.kind != Expr::Kind::Name)
					return false;
				if (InvolvesRawPointerDereference(&lhs_expr))
					return false;
				if (lhs_expr.kind == Expr::Kind::Member)
				{
					const ExpressionInfo* bi = m_semantics.Get(lhs_expr.first.get());
					if (!bi || bi->type.kind != Type::Kind::Struct)
						return false;
				}
				if (lhs_expr.kind == Expr::Kind::Index)
				{
					const ExpressionInfo* bi = m_semantics.Get(lhs_expr.first.get());
					if (!bi || bi->type.kind == Type::Kind::Pointer)
						return false;
				}
				// For definitive internal `const` arrays, verify divisibility directly on
				// the actual lowered LLVM initializer rather than trusting an alias alone.
				if (lhs_expr.kind == Expr::Kind::Index && lhs_expr.first
				    && lhs_expr.first->kind == Expr::Kind::Name
				    && !LookupLocal(lhs_expr.first->text))
				{
					const auto cit = m_const_array_info.find(lhs_expr.first->text);
					if (cit != m_const_array_info.end() && !cit->second.is_signed
					    && cit->second.bit_width == lhs_type.bit_width
					    && !cit->second.u64_values.empty())
					{
						for (std::uint64_t v: cit->second.u64_values)
							if (v % divisor != 0)
								return false;
						return true;
					}
				}
				if (RefinementProvesDivisibleBy(lhs_type, divisor))
					return true;
				return false;
			}

			LLVMValueRef EmitFloatingOperation(
				const std::string& operation,
				LLVMValueRef       left,
				LLVMValueRef       right,
				const char*        name
			)
			{
				if (operation == "+")
					return LLVM().LLVMBuildFAdd(m_builder.get(), left, right, name);
				if (operation == "-")
					return LLVM().LLVMBuildFSub(m_builder.get(), left, right, name);
				if (operation == "*")
					return LLVM().LLVMBuildFMul(m_builder.get(), left, right, name);
				if (operation == "/")
					return LLVM().LLVMBuildFDiv(m_builder.get(), left, right, name);
				LLVMRealPredicate predicate;
				if (operation == "==")
					predicate = LLVMRealOEQ;
				else if (operation == "!=")
					predicate = LLVMRealUNE;
				else if (operation == "<")
					predicate = LLVMRealOLT;
				else if (operation == "<=")
					predicate = LLVMRealOLE;
				else if (operation == ">")
					predicate = LLVMRealOGT;
				else if (operation == ">=")
					predicate = LLVMRealOGE;
				else
					return nullptr;
				return LLVM().LLVMBuildFCmp(m_builder.get(), predicate, left, right, name);
			}

			LLVMValueRef MarkNoWrap(LLVMValueRef instruction, const Type& type)
			{
				// LLVM's builder may fold constant arithmetic immediately. No-wrap
				// flags belong to instructions, never to the resulting ConstantInt.
				if (instruction && LLVM().LLVMIsAInstruction(instruction) && m_wrapping_depth == 0)
				{
					if (type.is_signed)
						LLVM().LLVMSetNSW(instruction, 1);
					else
						LLVM().LLVMSetNUW(instruction, 1);
				}
				return instruction;
			}

			LLVMValueRef EmitGuardedSignedDivision(
				bool         is_remainder,
				LLVMValueRef left,
				LLVMValueRef right,
				const Type&  type,
				const char*  name
			)
			{
				LLVMTypeRef  integer_type = LowerType(type);
				LLVMValueRef minus_one =
					LLVM().LLVMConstInt(integer_type, ~std::uint64_t{0}, true);
				LLVMValueRef is_neg_one = LLVM().LLVMBuildICmp(
					m_builder.get(),
					LLVMIntEQ,
					right,
					minus_one,
					is_remainder ? "srem.is_neg_one" : "sdiv.is_neg_one"
				);
				LLVMBasicBlockRef neg_one_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					is_remainder ? "srem.neg_one" : "sdiv.neg_one"
				);
				LLVMBasicBlockRef regular_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					is_remainder ? "srem.regular" : "sdiv.regular"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					is_remainder ? "srem.end" : "sdiv.end"
				);
				LLVM().LLVMBuildCondBr(m_builder.get(), is_neg_one, neg_one_block, regular_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), neg_one_block);
				LLVMValueRef special = is_remainder
				                         ? LLVM().LLVMConstNull(integer_type)
				                         : LLVM().LLVMBuildNeg(m_builder.get(), left, "sdiv.neg");
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), regular_block);
				LLVMValueRef regular =
					is_remainder
						? LLVM().LLVMBuildSRem(m_builder.get(), left, right, "srem.value")
						: LLVM().LLVMBuildSDiv(m_builder.get(), left, right, "sdiv.value");
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);

				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef      phi      = LLVM().LLVMBuildPhi(m_builder.get(), integer_type, name);
				LLVMValueRef      values[] = {special, regular};
				LLVMBasicBlockRef blocks[] = {neg_one_block, regular_block};
				LLVM().LLVMAddIncoming(phi, values, blocks, 2);
				return phi;
			}

			LLVMValueRef EmitIntegerOperation(
				const std::string& operation,
				LLVMValueRef       left,
				LLVMValueRef       right,
				const Type&        type,
				const char*        name
			)
			{
				if (operation == "+")
					return MarkNoWrap(
						LLVM().LLVMBuildAdd(m_builder.get(), left, right, name),
						type
					);
				if (operation == "-")
					return MarkNoWrap(
						LLVM().LLVMBuildSub(m_builder.get(), left, right, name),
						type
					);
				if (operation == "*")
					return MarkNoWrap(
						LLVM().LLVMBuildMul(m_builder.get(), left, right, name),
						type
					);
				if (operation == "/")
				{
					if (!type.is_signed)
						return LLVM().LLVMBuildUDiv(m_builder.get(), left, right, name);
					if (m_wrapping_depth == 0)
						return LLVM().LLVMBuildSDiv(m_builder.get(), left, right, name);
					return EmitGuardedSignedDivision(false, left, right, type, name);
				}
				if (operation == "%")
				{
					if (!type.is_signed)
						return LLVM().LLVMBuildURem(m_builder.get(), left, right, name);
					return EmitGuardedSignedDivision(true, left, right, type, name);
				}
				if (operation == "&")
					return LLVM().LLVMBuildAnd(m_builder.get(), left, right, name);
				if (operation == "|")
					return LLVM().LLVMBuildOr(m_builder.get(), left, right, name);
				if (operation == "^")
					return LLVM().LLVMBuildXor(m_builder.get(), left, right, name);
				if (operation == "<<" || operation == ">>")
				{
					LLVMTypeRef target_ty = LowerType(type);
					if (type.IsIntegerVector() && type.element)
					{
						LLVMTypeRef elem_ty = LowerType(*type.element);
						if (LLVM().LLVMTypeOf(right) != target_ty)
						{
							LLVMValueRef scalar = right;
							if (LLVM().LLVMTypeOf(scalar) != elem_ty)
								scalar = LLVM().LLVMBuildIntCast2(
									m_builder.get(),
									scalar,
									elem_ty,
									false,
									"vec.shift.scalar"
								);
							LLVMTypeRef  i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
							LLVMValueRef v0     = LLVM().LLVMBuildInsertElement(
                                m_builder.get(),
                                LLVM().LLVMGetUndef(target_ty),
                                scalar,
                                LLVM().LLVMConstInt(i32_ty, 0, false),
                                "vec.shift.ins"
                            );
							std::vector<LLVMValueRef> zeros(
								static_cast<std::size_t>(type.array_length),
								LLVM().LLVMConstInt(i32_ty, 0, false)
							);
							LLVMValueRef mask = LLVM().LLVMConstVector(
								zeros.data(),
								static_cast<unsigned>(zeros.size())
							);
							right = LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								v0,
								LLVM().LLVMGetUndef(target_ty),
								mask,
								"vec.shift.splat"
							);
						}
					}
					else if (LLVM().LLVMTypeOf(right) != target_ty)
					{
						right = LLVM().LLVMBuildIntCast2(
							m_builder.get(),
							right,
							target_ty,
							false,
							"shift.amount"
						);
					}
					if (operation == "<<")
						return MarkNoWrap(
							LLVM().LLVMBuildShl(m_builder.get(), left, right, name),
							type
						);
					return type.is_signed
					         ? LLVM().LLVMBuildAShr(m_builder.get(), left, right, name)
					         : LLVM().LLVMBuildLShr(m_builder.get(), left, right, name);
				}
				return nullptr;
			}

			void EmitBranchOnBool(
				const Expr&       expr,
				LLVMBasicBlockRef true_bb,
				LLVMBasicBlockRef false_bb,
				BranchHint        inherited_hint
			)
			{
				if (const auto static_cond = TryEvalStaticTargetBool(&expr))
				{
					LLVM().LLVMBuildBr(m_builder.get(), *static_cond ? true_bb : false_bb);
					return;
				}
				BranchHint effective = ExtractExprBranchHint(&expr);
				if (effective == BranchHint::None)
					effective = inherited_hint;
				if (const ExpressionInfo* info = m_semantics.Get(&expr);
				    info && info->type.is_secret)
					effective = BranchHint::None;
				if (IsHintCall(&expr, "likely") || IsHintCall(&expr, "unlikely"))
				{
					EmitBranchOnBool(*expr.arguments[0], true_bb, false_bb, effective);
					return;
				}
				if (expr.kind == Expr::Kind::Unary && expr.text == "!" && expr.first)
				{
					EmitBranchOnBool(*expr.first, false_bb, true_bb, FlipBranchHint(effective));
					return;
				}
				if (expr.kind == Expr::Kind::Binary && expr.first && expr.second
				    && (expr.text == "&&" || expr.text == "||"))
				{
					const bool is_and = (expr.text == "&&");
					if (const auto lhs_static = TryEvalStaticTargetBool(expr.first.get()))
					{
						if (is_and && !*lhs_static)
						{
							LLVM().LLVMBuildBr(m_builder.get(), false_bb);
							return;
						}
						if (!is_and && *lhs_static)
						{
							LLVM().LLVMBuildBr(m_builder.get(), true_bb);
							return;
						}
						EmitBranchOnBool(*expr.second, true_bb, false_bb, effective);
						return;
					}
					LLVMBasicBlockRef rhs_bb = LLVM().LLVMAppendBasicBlockInContext(
						m_context.get(),
						m_current_function,
						is_and ? "and.rhs" : "or.rhs"
					);
					BranchHint lhs_hint = BranchHint::None;
					if (is_and && effective == BranchHint::Likely)
						lhs_hint = BranchHint::Likely;
					else if (!is_and && effective == BranchHint::Unlikely)
						lhs_hint = BranchHint::Unlikely;
					if (is_and)
						EmitBranchOnBool(*expr.first, rhs_bb, false_bb, lhs_hint);
					else
						EmitBranchOnBool(*expr.first, true_bb, rhs_bb, lhs_hint);
					LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), rhs_bb);
					EmitBranchOnBool(*expr.second, true_bb, false_bb, effective);
					return;
				}
				Value        cond = EmitExpression(expr);
				LLVMValueRef br =
					LLVM().LLVMBuildCondBr(m_builder.get(), cond.value, true_bb, false_bb);
				ApplyBranchHint(br, effective);
			}

			Value EmitBoolCondition(const Expr& expr, BranchHint inherited_hint)
			{
				BranchHint effective = ExtractExprBranchHint(&expr);
				if (effective == BranchHint::None)
					effective = inherited_hint;
				if (const ExpressionInfo* info = m_semantics.Get(&expr);
				    info && info->type.is_secret)
					effective = BranchHint::None;
				if (IsHintCall(&expr, "likely") || IsHintCall(&expr, "unlikely"))
					return EmitBoolCondition(*expr.arguments[0], effective);
				if (expr.kind == Expr::Kind::Unary && expr.text == "!" && expr.first)
				{
					Value inner = EmitBoolCondition(*expr.first, FlipBranchHint(effective));
					return Value{
						inner.type,
						LLVM().LLVMBuildNot(m_builder.get(), inner.value, "not"),
						nullptr,
						nullptr,
						nullptr,
					};
				}
				if (expr.kind == Expr::Kind::Binary && expr.first && expr.second
				    && (expr.text == "&&" || expr.text == "||"))
					return EmitShortCircuit(expr, effective);
				return EmitExpression(expr);
			}

			Value EmitShortCircuit(const Expr& expression, BranchHint hint = BranchHint::None)
			{
				const bool is_and = expression.text == "&&";
				if (const auto lhs_static = TryEvalStaticTargetBool(expression.first.get()))
				{
					if (is_and && !*lhs_static)
						return Value{
							Type::Bool(),
							LLVM().LLVMConstInt(LLVM().LLVMInt1TypeInContext(m_context.get()), 0, false),
							nullptr,
							nullptr,
							nullptr,
						};
					if (!is_and && *lhs_static)
						return Value{
							Type::Bool(),
							LLVM().LLVMConstInt(LLVM().LLVMInt1TypeInContext(m_context.get()), 1, false),
							nullptr,
							nullptr,
							nullptr,
						};
					return EmitBoolCondition(*expression.second, hint);
				}
				BranchHint child_hint = BranchHint::None;
				if (is_and && hint == BranchHint::Likely)
					child_hint = BranchHint::Likely;
				else if (!is_and && hint == BranchHint::Unlikely)
					child_hint = BranchHint::Unlikely;
				BranchHint left_hint = ExtractExprBranchHint(expression.first.get());
				if (left_hint == BranchHint::None)
					left_hint = child_hint;
				Value             left      = EmitBoolCondition(*expression.first, left_hint);
				LLVMBasicBlockRef origin    = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVMBasicBlockRef rhs_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"logic.rhs"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"logic.end"
				);
				LLVMValueRef br = nullptr;
				if (is_and)
					br = LLVM().LLVMBuildCondBr(m_builder.get(), left.value, rhs_block, merge_block);
				else
					br = LLVM().LLVMBuildCondBr(m_builder.get(), left.value, merge_block, rhs_block);
				ApplyBranchHint(br, left_hint);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), rhs_block);
				BranchHint right_hint = ExtractExprBranchHint(expression.second.get());
				if (right_hint == BranchHint::None)
					right_hint = child_hint;
				Value             right   = EmitBoolCondition(*expression.second, right_hint);
				LLVMBasicBlockRef rhs_end = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef phi = LLVM().LLVMBuildPhi(
					m_builder.get(),
					LLVM().LLVMInt1TypeInContext(m_context.get()),
					"logic"
				);
				LLVMValueRef shortcut = LLVM().LLVMConstInt(
					LLVM().LLVMInt1TypeInContext(m_context.get()),
					is_and ? 0 : 1,
					false
				);
				LLVMValueRef      values[] = {shortcut, right.value};
				LLVMBasicBlockRef blocks[] = {origin, rhs_end};
				LLVM().LLVMAddIncoming(phi, values, blocks, 2);
				return Value{Type::Bool(), phi, nullptr, nullptr, nullptr};
			}

			Value EmitConditional(const Expr& expression, const Type& type)
			{
				if (const auto static_cond = TryEvalStaticTargetBool(expression.first.get()))
				{
					return EmitExpression(*static_cond ? *expression.second : *expression.third);
				}
				LLVMBasicBlockRef then_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.then"
				);
				LLVMBasicBlockRef else_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.else"
				);
				LLVMBasicBlockRef merge_block = LLVM().LLVMAppendBasicBlockInContext(
					m_context.get(),
					m_current_function,
					"select.end"
				);
				EmitBranchOnBool(*expression.first, then_block, else_block, BranchHint::None);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), then_block);
				Value             then_value = EmitExpression(*expression.second);
				LLVMValueRef      then_val =
					MaterializeValue(then_value, type, expression.second->span);
				LLVMBasicBlockRef then_end = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), else_block);
				Value             else_value = EmitExpression(*expression.third);
				LLVMValueRef      else_val =
					MaterializeValue(else_value, type, expression.third->span);
				LLVMBasicBlockRef else_end = LLVM().LLVMGetInsertBlock(m_builder.get());
				LLVM().LLVMBuildBr(m_builder.get(), merge_block);
				LLVM().LLVMPositionBuilderAtEnd(m_builder.get(), merge_block);
				LLVMValueRef      phi      = LLVM().LLVMBuildPhi(m_builder.get(), LowerType(type), "select");
				LLVMValueRef      values[] = {then_val, else_val};
				LLVMBasicBlockRef blocks[] = {then_end, else_end};
				LLVM().LLVMAddIncoming(phi, values, blocks, 2);
				return Value{type, phi, nullptr, nullptr, nullptr};
			}

			Value EmitCall(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				const auto resolved_call = m_semantics.resolved_calls.find(&expression);
				if (type.kind == Type::Kind::Union && expression.arguments.size() == 1
				    && resolved_call == m_semantics.resolved_calls.end() && expression.first
				    && (expression.first->kind == Expr::Kind::EnumShorthand
				        || expression.first->kind == Expr::Kind::Member))
				{
					const auto            union_it = m_semantics.unions.find(type.name);
					const ExpressionInfo* info     = m_semantics.Get(&expression);
					if (union_it != m_semantics.unions.end() && info && info->interval.known)
						return EmitUnionConstruction(
							union_it->second,
							static_cast<std::uint32_t>(info->interval.lower),
							expression.arguments[0].get()
						);
					return result;
				}
				const bool            is_resolved_fn = resolved_call != m_semantics.resolved_calls.end();
				const ExpressionInfo* call_info      = m_semantics.Get(&expression);
				const bool            is_builtin     = call_info && call_info->is_builtin_call;
				const bool            is_type_conv   = call_info && call_info->is_type_conversion;
				const bool            is_member_conv =
					!is_resolved_fn && !is_builtin
					&& (!expression.first || expression.first->kind != Expr::Kind::Name);
				const bool            is_local_type_conv =
					!is_resolved_fn && !is_builtin && !is_member_conv
					&& (is_type_conv
					    || m_semantics.type_aliases.count(expression.first->text) != 0
					    || m_semantics.enums.count(expression.first->text) != 0);
				const std::string name =
					is_resolved_fn
						? resolved_call->second
						: ((!is_member_conv && !is_local_type_conv) ? expression.first->text
						                                            : std::string{});
				if (!is_resolved_fn && !is_member_conv && !is_local_type_conv
				    && IsHostedIOFunction(name))
					return EmitHostedIOCall(expression, type);
				if (!is_resolved_fn || m_semantics.functions.count(name) == 0)
				{
					auto emit_bswap = [&](LLVMValueRef val, std::uint32_t bits) -> LLVMValueRef
					{
						LLVMTypeRef       ity = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						const std::string iname = "llvm.bswap.i" + std::to_string(bits);
						LLVMTypeRef       ptys[1] = {ity};
						LLVMTypeRef       fty     = LLVM().LLVMFunctionType(ity, ptys, 1, 0);
						LLVMValueRef      fn =
							LLVM().LLVMGetNamedFunction(m_module.get(), iname.c_str());
						if (!fn)
							fn = LLVM().LLVMAddFunction(m_module.get(), iname.c_str(), fty);
						LLVMValueRef args[1] = {val};
						return LLVM().LLVMBuildCall2(m_builder.get(), fty, fn, args, 1, "bswap");
					};
					auto emit_bit_count = [&](const std::string& intr, LLVMValueRef val,
					                          std::uint32_t bits) -> LLVMValueRef
					{
						LLVMTypeRef       ity     = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMTypeRef       i1ty    = LLVM().LLVMInt1TypeInContext(m_context.get());
						const std::string iname   = "llvm." + intr + ".i" + std::to_string(bits);
						LLVMTypeRef       ptys[2] = {ity, i1ty};
						LLVMTypeRef       fty     = LLVM().LLVMFunctionType(ity, ptys, 2, 0);
						LLVMValueRef      fn =
							LLVM().LLVMGetNamedFunction(m_module.get(), iname.c_str());
						if (!fn)
							fn = LLVM().LLVMAddFunction(m_module.get(), iname.c_str(), fty);
						LLVMValueRef args[2] = {val, LLVM().LLVMConstInt(i1ty, 0, false)};
						LLVMValueRef cnt =
							LLVM().LLVMBuildCall2(m_builder.get(), fty, fn, args, 2, intr.c_str());
						if (bits != 32)
							cnt = LLVM().LLVMBuildTrunc(
								m_builder.get(),
								cnt,
								LLVM().LLVMIntTypeInContext(m_context.get(), 32),
								"bitcnt.u32"
							);
						return cnt;
					};
					auto to_i64_index = [&](const Value& idx_val) -> LLVMValueRef
					{
						LLVMTypeRef i64ty = LLVM().LLVMInt64TypeInContext(m_context.get());
						if (LLVM().LLVMTypeOf(idx_val.value) == i64ty)
							return idx_val.value;
						return LLVM().LLVMBuildIntCast2(
							m_builder.get(),
							idx_val.value,
							i64ty,
							idx_val.type.is_signed,
							"wide.idx"
						);
					};

					if ((name == "load_le16" || name == "load_le32" || name == "load_le64"
					     || name == "load_be16" || name == "load_be32" || name == "load_be64")
					    && expression.arguments.size() == 2)
					{
						const bool is_be =
							(name == "load_be16" || name == "load_be32" || name == "load_be64");
						const std::uint32_t bits =
							(name == "load_le64" || name == "load_be64") ? 64
							: (name == "load_le32" || name == "load_be32") ? 32
							                                               : 16;
						LLVMValueRef gep = TryEmitIndexCursorElementPtr(
							expression.arguments[0].get(),
							expression.arguments[1].get(),
							!InvolvesRawPointerDereference(expression.arguments[0].get()),
							"load.wide.ptr"
						);
						if (!gep)
						{
							Value        seq  = EmitExpression(*expression.arguments[0]);
							Value        off  = EmitExpression(*expression.arguments[1]);
							LLVMValueRef base = SequencePointer(seq);
							LLVMValueRef idx  = to_i64_index(off);
							LLVMTypeRef  i8ty = LLVM().LLVMInt8TypeInContext(m_context.get());
							gep               = (seq.type.kind != Type::Kind::Pointer
							                     && !InvolvesRawPointerDereference(
													 expression.arguments[0].get()
												 ))
							                      ? BuildInBoundsNUWGEP2(
														i8ty,
														base,
														&idx,
														1,
														"load.wide.ptr",
														!off.type.is_signed
													)
							                      : LLVM().LLVMBuildGEP2(
														m_builder.get(),
														i8ty,
														base,
														&idx,
														1,
														"load.wide.ptr"
													);
						}
						LLVMTypeRef  ity = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMValueRef ld =
							LLVM().LLVMBuildLoad2(m_builder.get(), ity, gep, "load.wide");
						LLVM().LLVMSetAlignment(ld, 1);
						const bool target_be =
							m_target_data
							&& LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian;
						if (is_be != target_be)
							ld = emit_bswap(ld, bits);
						result.value = ld;
						return result;
					}
					if ((name == "store_le16" || name == "store_le32" || name == "store_le64"
					     || name == "store_be16" || name == "store_be32" || name == "store_be64")
					    && expression.arguments.size() == 3)
					{
						const bool is_be =
							(name == "store_be16" || name == "store_be32" || name == "store_be64");
						const std::uint32_t bits =
							(name == "store_le64" || name == "store_be64") ? 64
							: (name == "store_le32" || name == "store_be32") ? 32
							                                                 : 16;
						LLVMValueRef gep = TryEmitIndexCursorElementPtr(
							expression.arguments[0].get(),
							expression.arguments[1].get(),
							!InvolvesRawPointerDereference(expression.arguments[0].get()),
							"store.wide.ptr"
						);
						Value val;
						if (gep)
						{
							val = EmitExpression(*expression.arguments[2]);
						}
						else
						{
							Value        seq  = EmitExpression(*expression.arguments[0]);
							Value        off  = EmitExpression(*expression.arguments[1]);
							val               = EmitExpression(*expression.arguments[2]);
							LLVMValueRef base = SequencePointer(seq);
							LLVMValueRef idx  = to_i64_index(off);
							LLVMTypeRef  i8ty = LLVM().LLVMInt8TypeInContext(m_context.get());
							gep               = (seq.type.kind != Type::Kind::Pointer
							                     && !InvolvesRawPointerDereference(
													 expression.arguments[0].get()
												 ))
							                      ? BuildInBoundsNUWGEP2(
														i8ty,
														base,
														&idx,
														1,
														"store.wide.ptr",
														!off.type.is_signed
													)
							                      : LLVM().LLVMBuildGEP2(
														m_builder.get(),
														i8ty,
														base,
														&idx,
														1,
														"store.wide.ptr"
													);
						}
						LLVMValueRef stored_val = val.value;
						const bool   target_be =
							m_target_data
							&& LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian;
						if (is_be != target_be)
							stored_val = emit_bswap(stored_val, bits);
						LLVMValueRef st = LLVM().LLVMBuildStore(m_builder.get(), stored_val, gep);
						LLVM().LLVMSetAlignment(st, 1);
						return result;
					}
					// =========================================================================
					// Pass 9b: First-class portable assembly builtin lowering
					// =========================================================================
					if ((name == "addc_u32" || name == "addc_u64" || name == "subb_u32"
					     || name == "subb_u64")
					    && expression.arguments.size() == 4)
					{
						const bool          is_sub = (name == "subb_u32" || name == "subb_u64");
						const std::uint32_t bits =
							(name == "addc_u64" || name == "subb_u64") ? 64 : 32;
						Value        a        = EmitExpression(*expression.arguments[0]);
						Value        b        = EmitExpression(*expression.arguments[1]);
						Value        cin      = EmitExpression(*expression.arguments[2]);
						LLVMValueRef out_addr = EmitAddress(*expression.arguments[3]);
						LLVMTypeRef  ity      = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMTypeRef  i1_ty    = LLVM().LLVMInt1TypeInContext(m_context.get());
						LLVMTypeRef  flds[2]  = {ity, i1_ty};
						LLVMTypeRef  ov_ty    = LLVM().LLVMStructTypeInContext(m_context.get(), flds, 2, 0);
						const std::string iname =
							(is_sub ? "llvm.usub.with.overflow.i" : "llvm.uadd.with.overflow.i")
							+ std::to_string(bits);
						LLVMValueRef cin_bit = LLVM().LLVMBuildAnd(
							m_builder.get(),
							cin.value,
							LLVM().LLVMConstInt(ity, 1, false),
							"cin.bit"
						);
						LLVMValueRef r1 = EmitIntrinsicCall(
							iname,
							ov_ty,
							{ity, ity},
							{a.value, b.value},
							"adc.1"
						);
						LLVMValueRef s1 = LLVM().LLVMBuildExtractValue(m_builder.get(), r1, 0, "adc.s1");
						LLVMValueRef c1 = LLVM().LLVMBuildExtractValue(m_builder.get(), r1, 1, "adc.c1");
						LLVMValueRef r2 = EmitIntrinsicCall(
							iname,
							ov_ty,
							{ity, ity},
							{s1, cin_bit},
							"adc.2"
						);
						LLVMValueRef s2 = LLVM().LLVMBuildExtractValue(m_builder.get(), r2, 0, "adc.s2");
						LLVMValueRef c2 = LLVM().LLVMBuildExtractValue(m_builder.get(), r2, 1, "adc.c2");
						LLVMValueRef cout_b = LLVM().LLVMBuildOr(m_builder.get(), c1, c2, "adc.co1");
						LLVMValueRef cout_i =
							LLVM().LLVMBuildZExt(m_builder.get(), cout_b, ity, "adc.co");
						if (out_addr)
							LLVM().LLVMBuildStore(m_builder.get(), cout_i, out_addr);
						result.value = s2;
						return result;
					}
					if ((name == "mul_wide_u32" || name == "mul_wide_u64" || name == "mul_wide_i64")
					    && expression.arguments.size() == 3)
					{
						const bool          is_signed = (name == "mul_wide_i64");
						const std::uint32_t bits      = (name == "mul_wide_u32") ? 32 : 64;
						Value               a         = EmitExpression(*expression.arguments[0]);
						Value               b         = EmitExpression(*expression.arguments[1]);
						LLVMValueRef        hi_addr   = EmitAddress(*expression.arguments[2]);
						LLVMTypeRef         ity       = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMTypeRef         wty       = LLVM().LLVMIntTypeInContext(m_context.get(), bits * 2);
						LLVMValueRef        ae        = is_signed
						                                  ? LLVM().LLVMBuildSExt(m_builder.get(), a.value, wty, "mulw.a")
						                                  : LLVM().LLVMBuildZExt(m_builder.get(), a.value, wty, "mulw.a");
						LLVMValueRef        be        = is_signed
						                                  ? LLVM().LLVMBuildSExt(m_builder.get(), b.value, wty, "mulw.b")
						                                  : LLVM().LLVMBuildZExt(m_builder.get(), b.value, wty, "mulw.b");
						LLVMValueRef        prod      = LLVM().LLVMBuildMul(m_builder.get(), ae, be, "mulw.p");
						LLVMValueRef        lo        = LLVM().LLVMBuildTrunc(m_builder.get(), prod, ity, "mulw.lo");
						LLVMValueRef        hi_sh     = LLVM().LLVMBuildLShr(
                            m_builder.get(),
                            prod,
                            LLVM().LLVMConstInt(wty, bits, false),
                            "mulw.hish"
                        );
						LLVMValueRef hi = LLVM().LLVMBuildTrunc(m_builder.get(), hi_sh, ity, "mulw.hi");
						if (hi_addr)
							LLVM().LLVMBuildStore(m_builder.get(), hi, hi_addr);
						result.value = lo;
						return result;
					}
					if ((name == "umulh_u64" || name == "smulh_i64")
					    && expression.arguments.size() == 2)
					{
						const bool   is_signed = (name == "smulh_i64");
						Value        a         = EmitExpression(*expression.arguments[0]);
						Value        b         = EmitExpression(*expression.arguments[1]);
						LLVMTypeRef  i64_ty    = LLVM().LLVMInt64TypeInContext(m_context.get());
						LLVMTypeRef  i128_ty   = LLVM().LLVMIntTypeInContext(m_context.get(), 128);
						LLVMValueRef ae        = is_signed
						                           ? LLVM().LLVMBuildSExt(m_builder.get(), a.value, i128_ty, "mulh.a")
						                           : LLVM().LLVMBuildZExt(m_builder.get(), a.value, i128_ty, "mulh.a");
						LLVMValueRef be        = is_signed
						                           ? LLVM().LLVMBuildSExt(m_builder.get(), b.value, i128_ty, "mulh.b")
						                           : LLVM().LLVMBuildZExt(m_builder.get(), b.value, i128_ty, "mulh.b");
						LLVMValueRef prod      = LLVM().LLVMBuildMul(m_builder.get(), ae, be, "mulh.p");
						LLVMValueRef sh        = LLVM().LLVMBuildLShr(
                            m_builder.get(),
                            prod,
                            LLVM().LLVMConstInt(i128_ty, 64, false),
                            "mulh.sh"
                        );
						result.value = LLVM().LLVMBuildTrunc(m_builder.get(), sh, i64_ty, "mulh");
						return result;
					}
					if ((name == "rotl32" || name == "rotr32" || name == "rotl64"
					     || name == "rotr64")
					    && expression.arguments.size() == 2)
					{
						const bool          is_left = (name == "rotl32" || name == "rotl64");
						const std::uint32_t bits    = (name == "rotl64" || name == "rotr64") ? 64 : 32;
						Value               x       = EmitExpression(*expression.arguments[0]);
						Value               k       = EmitExpression(*expression.arguments[1]);
						LLVMTypeRef         ity     = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMValueRef        kv      = bits == 64
						                                ? LLVM().LLVMBuildZExt(m_builder.get(), k.value, ity, "rot.k")
						                                : k.value;
						const std::string   iname =
							(is_left ? "llvm.fshl.i" : "llvm.fshr.i") + std::to_string(bits);
						result.value = EmitIntrinsicCall(
							iname,
							ity,
							{ity, ity, ity},
							{x.value, x.value, kv},
							name.c_str()
						);
						return result;
					}
					if ((name == "pext32" || name == "pext64" || name == "pdep32"
					     || name == "pdep64")
					    && expression.arguments.size() == 2)
					{
						const bool          is_pext = (name == "pext32" || name == "pext64");
						const std::uint32_t bits    = (name == "pext64" || name == "pdep64") ? 64 : 32;
						Value               x       = EmitExpression(*expression.arguments[0]);
						Value               mask    = EmitExpression(*expression.arguments[1]);
						LLVMTypeRef         ity     = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						if (IsX86Target() && HasTargetFeature("bmi2"))
						{
							const std::string iname =
								std::string(is_pext ? "llvm.x86.bmi.pext." : "llvm.x86.bmi.pdep.")
								+ std::to_string(bits);
							result.value = EmitIntrinsicCall(
								iname,
								ity,
								{ity, ity},
								{x.value, mask.value},
								name.c_str()
							);
							return result;
						}
						// Portable exact constant-time software helper (emitted once per module).
						result.value = EmitPortablePextPdepCall(is_pext, bits, x.value, mask.value);
						return result;
					}
					if ((name == "bzhi32" || name == "bzhi64") && expression.arguments.size() == 2)
					{
						const std::uint32_t bits = (name == "bzhi64") ? 64 : 32;
						Value               x    = EmitExpression(*expression.arguments[0]);
						Value               idx  = EmitExpression(*expression.arguments[1]);
						LLVMTypeRef         ity  = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						// Constant index folds directly to a plain `and` mask (avoids `mov + bzhi`).
						if (idx.value && LLVM().LLVMIsAConstantInt(idx.value) != nullptr)
						{
							const std::uint64_t n =
								LLVM().LLVMConstIntGetZExtValue(idx.value) & 0xffu;
							if (n >= bits)
							{
								result.value = x.value;
								return result;
							}
							const std::uint64_t m =
								(n == 0) ? 0u : ((std::uint64_t{1} << n) - 1u);
							result.value = LLVM().LLVMBuildAnd(
								m_builder.get(),
								x.value,
								LLVM().LLVMConstInt(ity, m, false),
								"bzhi.const"
							);
							return result;
						}
						if (IsX86Target() && HasTargetFeature("bmi2"))
						{
							const std::string iname =
								std::string("llvm.x86.bmi.bzhi.") + std::to_string(bits);
							result.value = EmitIntrinsicCall(
								iname,
								ity,
								{ity, ity},
								{x.value, idx.value},
								name.c_str()
							);
							return result;
						}
						// Portable total branchless lowering:
						//   ((idx & 255) >= W) ? x : (x & ((1 << (idx & (W - 1))) - 1))
						LLVMValueRef low8 = LLVM().LLVMBuildAnd(
							m_builder.get(),
							idx.value,
							LLVM().LLVMConstInt(ity, 255u, false),
							"bzhi.low8"
						);
						LLVMValueRef ge_w = LLVM().LLVMBuildICmp(
							m_builder.get(),
							LLVMIntUGE,
							low8,
							LLVM().LLVMConstInt(ity, bits, false),
							"bzhi.ge"
						);
						LLVMValueRef sh = LLVM().LLVMBuildAnd(
							m_builder.get(),
							idx.value,
							LLVM().LLVMConstInt(ity, bits - 1u, false),
							"bzhi.sh"
						);
						LLVMValueRef one  = LLVM().LLVMConstInt(ity, 1u, false);
						LLVMValueRef pow2 = LLVM().LLVMBuildShl(m_builder.get(), one, sh, "bzhi.pow2");
						LLVMValueRef m    = LLVM().LLVMBuildSub(m_builder.get(), pow2, one, "bzhi.mask");
						LLVMValueRef masked =
							LLVM().LLVMBuildAnd(m_builder.get(), x.value, m, "bzhi.and");
						result.value = LLVM().LLVMBuildSelect(
							m_builder.get(), ge_w, x.value, masked, name.c_str()
						);
						return result;
					}
					if (name == "clmul_u64" && expression.arguments.size() == 3)
					{
						Value        a       = EmitExpression(*expression.arguments[0]);
						Value        b       = EmitExpression(*expression.arguments[1]);
						LLVMValueRef hi_addr = EmitAddress(*expression.arguments[2]);
						LLVMTypeRef  i64_ty  = LLVM().LLVMInt64TypeInContext(m_context.get());
						LLVMTypeRef  i32_ty  = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						LLVMValueRef lo      = nullptr;
						LLVMValueRef hi      = nullptr;
						if (IsX86Target() && HasTargetFeature("pclmul"))
						{
							LLVMTypeRef  v2i64 = LLVM().LLVMVectorType(i64_ty, 2);
							LLVMTypeRef  i8_ty = LLVM().LLVMInt8TypeInContext(m_context.get());
							LLVMValueRef va = LLVM().LLVMBuildInsertElement(
								m_builder.get(),
								LLVM().LLVMConstNull(v2i64),
								a.value,
								LLVM().LLVMConstInt(i32_ty, 0, false),
								"clmul.va"
							);
							LLVMValueRef vb = LLVM().LLVMBuildInsertElement(
								m_builder.get(),
								LLVM().LLVMConstNull(v2i64),
								b.value,
								LLVM().LLVMConstInt(i32_ty, 0, false),
								"clmul.vb"
							);
							LLVMValueRef prod = EmitIntrinsicCall(
								"llvm.x86.pclmulqdq",
								v2i64,
								{v2i64, v2i64, i8_ty},
								{va, vb, LLVM().LLVMConstInt(i8_ty, 0, false)},
								"pclmul"
							);
							lo = LLVM().LLVMBuildExtractElement(
								m_builder.get(),
								prod,
								LLVM().LLVMConstInt(i32_ty, 0, false),
								"clmul.lo"
							);
							hi = LLVM().LLVMBuildExtractElement(
								m_builder.get(),
								prod,
								LLVM().LLVMConstInt(i32_ty, 1, false),
								"clmul.hi"
							);
						}
						else if (IsAArch64Target() && HasTargetFeature("pmull"))
						{
							LLVMTypeRef i8_ty   = LLVM().LLVMInt8TypeInContext(m_context.get());
							LLVMTypeRef v16i8   = LLVM().LLVMVectorType(i8_ty, 16);
							LLVMTypeRef i128_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 128);
							LLVMValueRef prod_v = EmitIntrinsicCall(
								"llvm.aarch64.neon.pmull64",
								v16i8,
								{i64_ty, i64_ty},
								{a.value, b.value},
								"pmull64"
							);
							LLVMValueRef prod =
								LLVM().LLVMBuildBitCast(m_builder.get(), prod_v, i128_ty, "pmull.i128");
							lo = LLVM().LLVMBuildTrunc(m_builder.get(), prod, i64_ty, "clmul.lo");
							LLVMValueRef sh = LLVM().LLVMBuildLShr(
								m_builder.get(),
								prod,
								LLVM().LLVMConstInt(i128_ty, 64, false),
								"clmul.sh"
							);
							hi = LLVM().LLVMBuildTrunc(m_builder.get(), sh, i64_ty, "clmul.hi");
						}
						else
						{
							LLVMValueRef prod128 = EmitPortableClmul64Call(a.value, b.value);
							LLVMTypeRef  i128_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 128);
							lo = LLVM().LLVMBuildTrunc(m_builder.get(), prod128, i64_ty, "clmul.lo");
							LLVMValueRef sh = LLVM().LLVMBuildLShr(
								m_builder.get(),
								prod128,
								LLVM().LLVMConstInt(i128_ty, 64, false),
								"clmul.sh"
							);
							hi = LLVM().LLVMBuildTrunc(m_builder.get(), sh, i64_ty, "clmul.hi");
						}
						if (hi_addr)
							LLVM().LLVMBuildStore(m_builder.get(), hi, hi_addr);
						result.value = lo;
						return result;
					}
					if (name == "clmul_u64x2" && expression.arguments.size() == 3)
					{
						Value                 a   = EmitExpression(*expression.arguments[0]);
						Value                 b   = EmitExpression(*expression.arguments[1]);
						const ExpressionInfo* ii  = m_semantics.Get(expression.arguments[2].get());
						const std::uint64_t   imm = (ii && ii->interval.known) ? ii->interval.lower : 0;
						LLVMTypeRef           i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
						LLVMTypeRef           v2i64  = LLVM().LLVMVectorType(i64_ty, 2);
						if (IsX86Target() && HasTargetFeature("pclmul"))
						{
							LLVMTypeRef i8_ty = LLVM().LLVMInt8TypeInContext(m_context.get());
							result.value      = EmitIntrinsicCall(
                                "llvm.x86.pclmulqdq",
                                v2i64,
                                {v2i64, v2i64, i8_ty},
                                {a.value, b.value, LLVM().LLVMConstInt(i8_ty, imm, false)},
                                "pclmulqdq"
                            );
							return result;
						}
						LLVMTypeRef    i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						const unsigned a_lane = (imm & 0x01u) ? 1u : 0u;
						const unsigned b_lane = (imm & 0x10u) ? 1u : 0u;
						LLVMValueRef   al     = LLVM().LLVMBuildExtractElement(
                            m_builder.get(),
                            a.value,
                            LLVM().LLVMConstInt(i32_ty, a_lane, false),
                            "clmul.al"
                        );
						LLVMValueRef bl = LLVM().LLVMBuildExtractElement(
							m_builder.get(),
							b.value,
							LLVM().LLVMConstInt(i32_ty, b_lane, false),
							"clmul.bl"
						);
						LLVMTypeRef i8_ty = LLVM().LLVMInt8TypeInContext(m_context.get());
						LLVMTypeRef v16i8 = LLVM().LLVMVectorType(i8_ty, 16);
						LLVMValueRef prod_raw =
							(IsAArch64Target() && HasTargetFeature("pmull"))
								? EmitIntrinsicCall(
									  "llvm.aarch64.neon.pmull64",
									  v16i8,
									  {i64_ty, i64_ty},
									  {al, bl},
									  "pmull64"
								  )
								: EmitPortableClmul64Call(al, bl);
						result.value =
							LLVM().LLVMBuildBitCast(m_builder.get(), prod_raw, v2i64, "clmul.v2");
						return result;
					}
					if (name == "ct_select" && expression.arguments.size() == 3)
					{
						Value cond = EmitExpression(*expression.arguments[0]);
						Value a    = EmitExpression(*expression.arguments[1]);
						Value b    = EmitExpression(*expression.arguments[2]);
						if (type.IsConcreteInteger()
						    && (cond.type.is_secret || type.is_secret))
						{
							// Constant-time branchless mask with inline-asm optimizer barrier so
							// LLVM `-O2` cannot turn a secret select back into a branch (`je`).
							LLVMTypeRef  ity = LowerType(type);
							LLVMValueRef mask = nullptr;
							if (type.bit_width <= 64)
							{
								mask = LLVM().LLVMBuildSExt(
									m_builder.get(),
									cond.value,
									ity,
									"ct.mask"
								);
								LLVMTypeRef  ptys[1] = {ity};
								LLVMTypeRef  asm_fty = LLVM().LLVMFunctionType(ity, ptys, 1, 0);
								LLVMValueRef barrier = LLVM().LLVMGetInlineAsm(
									asm_fty,
									"",
									0,
									"=r,0",
									4,
									1,  // has_side_effects = true (opaque barrier!)
									0,
									LLVMInlineAsmDialectATT,
									0
								);
								LLVMValueRef args[1] = {mask};
								mask = LLVM().LLVMBuildCall2(
									m_builder.get(),
									asm_fty,
									barrier,
									args,
									1,
									"ct.mask.barrier"
								);
							}
							else
							{
								LLVMTypeRef  i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
								LLVMValueRef mask64 = LLVM().LLVMBuildSExt(
									m_builder.get(),
									cond.value,
									i64_ty,
									"ct.mask64"
								);
								LLVMTypeRef  ptys[1] = {i64_ty};
								LLVMTypeRef  asm_fty = LLVM().LLVMFunctionType(i64_ty, ptys, 1, 0);
								LLVMValueRef barrier = LLVM().LLVMGetInlineAsm(
									asm_fty,
									"",
									0,
									"=r,0",
									4,
									1,  // has_side_effects = true (opaque barrier!)
									0,
									LLVMInlineAsmDialectATT,
									0
								);
								LLVMValueRef args[1] = {mask64};
								mask64 = LLVM().LLVMBuildCall2(
									m_builder.get(),
									asm_fty,
									barrier,
									args,
									1,
									"ct.mask64.barrier"
								);
								mask = LLVM().LLVMBuildSExt(
									m_builder.get(),
									mask64,
									ity,
									"ct.mask"
								);
							}
							LLVMValueRef inv = LLVM().LLVMBuildNot(m_builder.get(), mask, "ct.inv");
							LLVMValueRef lhs =
								LLVM().LLVMBuildAnd(m_builder.get(), a.value, mask, "ct.a");
							LLVMValueRef rhs =
								LLVM().LLVMBuildAnd(m_builder.get(), b.value, inv, "ct.b");
							result.value = LLVM().LLVMBuildOr(m_builder.get(), lhs, rhs, "ct.sel");
							return result;
						}
						if (type.WithoutSecret() == Type::Bool()
						    && (cond.type.is_secret || type.is_secret))
						{
							LLVMTypeRef  i8_ty = LLVM().LLVMInt8TypeInContext(m_context.get());
							LLVMValueRef mask  = LLVM().LLVMBuildSExt(
                                m_builder.get(),
                                cond.value,
                                i8_ty,
                                "ct.bmask"
                            );
							LLVMTypeRef  ptys[1] = {i8_ty};
							LLVMTypeRef  asm_fty = LLVM().LLVMFunctionType(i8_ty, ptys, 1, 0);
							LLVMValueRef barrier = LLVM().LLVMGetInlineAsm(
								asm_fty,
								"",
								0,
								"=r,0",
								4,
								1,
								0,
								LLVMInlineAsmDialectATT,
								0
							);
							LLVMValueRef args[1] = {mask};
							mask = LLVM().LLVMBuildCall2(
								m_builder.get(),
								asm_fty,
								barrier,
								args,
								1,
								"ct.bmask.barrier"
							);
							LLVMValueRef av  = LLVM().LLVMBuildZExt(m_builder.get(), a.value, i8_ty, "ct.ba");
							LLVMValueRef bv  = LLVM().LLVMBuildZExt(m_builder.get(), b.value, i8_ty, "ct.bb");
							LLVMValueRef inv = LLVM().LLVMBuildNot(m_builder.get(), mask, "ct.binv");
							LLVMValueRef sel = LLVM().LLVMBuildOr(
								m_builder.get(),
								LLVM().LLVMBuildAnd(m_builder.get(), av, mask, "ct.ba1"),
								LLVM().LLVMBuildAnd(m_builder.get(), bv, inv, "ct.bb1"),
								"ct.bsel8"
							);
							result.value = LLVM().LLVMBuildTrunc(
								m_builder.get(),
								sel,
								LLVM().LLVMInt1TypeInContext(m_context.get()),
								"ct.bsel"
							);
							return result;
						}
						if (type.IsVector() && (cond.type.is_secret || type.is_secret))
						{
							// Branchless masked vector select `(a & splat(mask)) | (b & ~splat(mask))`
							// with an inline-asm barrier on `mask` so LLVM -O2 cannot convert to branch.
							const unsigned lanes = static_cast<unsigned>(type.array_length);
							const unsigned bits  = type.element ? type.element->bit_width : 8;
							LLVMTypeRef    el_ty = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
							LLVMValueRef   mask  = LLVM().LLVMBuildSExt(
                                m_builder.get(),
                                cond.value,
                                el_ty,
                                "ct.vmask"
                            );
							LLVMTypeRef  ptys[1] = {el_ty};
							LLVMTypeRef  asm_fty = LLVM().LLVMFunctionType(el_ty, ptys, 1, 0);
							LLVMValueRef barrier = LLVM().LLVMGetInlineAsm(
								asm_fty,
								"",
								0,
								"=r,0",
								4,
								1,
								0,
								LLVMInlineAsmDialectATT,
								0
							);
							LLVMValueRef args[1] = {mask};
							mask                 = LLVM().LLVMBuildCall2(
                                m_builder.get(),
                                asm_fty,
                                barrier,
                                args,
                                1,
                                "ct.vmask.b"
                            );
							LLVMValueRef vmask = EmitVecSplat(mask, lanes, "ct.vmask.v");
							LLVMTypeRef  iv_ty = LLVM().LLVMVectorType(el_ty, lanes);
							LLVMValueRef ai    = type.IsFloatVector()
							                       ? LLVM().LLVMBuildBitCast(m_builder.get(), a.value, iv_ty, "ct.va")
							                       : a.value;
							LLVMValueRef bi    = type.IsFloatVector()
							                       ? LLVM().LLVMBuildBitCast(m_builder.get(), b.value, iv_ty, "ct.vb")
							                       : b.value;
							LLVMValueRef not_m = LLVM().LLVMBuildNot(m_builder.get(), vmask, "ct.vnotm");
							LLVMValueRef res_i = LLVM().LLVMBuildOr(
								m_builder.get(),
								LLVM().LLVMBuildAnd(m_builder.get(), ai, vmask, "ct.va.m"),
								LLVM().LLVMBuildAnd(m_builder.get(), bi, not_m, "ct.vb.m"),
								"ct.vsel"
							);
							result.value = type.IsFloatVector()
							                 ? LLVM().LLVMBuildBitCast(
												   m_builder.get(),
												   res_i,
												   LowerType(type),
												   "ct.vsel.f"
											   )
							                 : res_i;
							return result;
						}
						result.value = LLVM().LLVMBuildSelect(
							m_builder.get(),
							cond.value,
							a.value,
							b.value,
							"ct.sel"
						);
						return result;
					}
					if (name == "declassify" && expression.arguments.size() == 1)
					{
						Value inner = EmitExpression(*expression.arguments[0]);
						inner.type  = type;
						return inner;
					}
					if ((IsUnshadowedBuiltinCall(m_semantics, &expression, "likely")
					     || IsUnshadowedBuiltinCall(m_semantics, &expression, "unlikely"))
					    && expression.arguments.size() == 1)
					{
						return EmitExpression(*expression.arguments[0]);
					}
					if (IsUnshadowedBuiltinCall(m_semantics, &expression, "cpu_has")
					    && expression.arguments.size() == 1
					    && expression.arguments[0]->kind == Expr::Kind::String)
					{
						result.value = EmitCpuHasCall(expression.arguments[0]->text);
						return result;
					}
					if (IsUnshadowedBuiltinCall(m_semantics, &expression, "target_has")
					    && expression.arguments.size() == 1
					    && expression.arguments[0]->kind == Expr::Kind::String)
					{
						result.value = LLVM().LLVMConstInt(
							LLVM().LLVMInt1TypeInContext(m_context.get()),
							EvalTargetHasLiteral(expression.arguments[0]->text) ? 1 : 0,
							false
						);
						return result;
					}
					if ((name == "prefetch_read" || name == "prefetch_write")
					    && expression.arguments.size() == 2)
					{
						LLVMValueRef ptr = TryEmitIndexCursorElementPtr(
							expression.arguments[0].get(),
							expression.arguments[1].get(),
							!InvolvesRawPointerDereference(expression.arguments[0].get()),
							"prefetch.ptr"
						);
						if (!ptr)
						{
							Value        seq   = EmitExpression(*expression.arguments[0]);
							Value        off   = EmitExpression(*expression.arguments[1]);
							LLVMValueRef idx   = to_i64_index(off);
							LLVMTypeRef  el_ty = seq.type.element
							                       ? LowerType(*seq.type.element)
							                       : LLVM().LLVMInt8TypeInContext(m_context.get());
							const bool use_ib =
								CanUseInboundsSeqGep(expression.arguments[0].get(), seq.type);
							ptr = use_ib ? BuildInBoundsNUWGEP2(
								               el_ty,
								               SequencePointer(seq),
								               &idx,
								               1,
								               "prefetch.ptr",
								               !off.type.is_signed
								           )
							             : LLVM().LLVMBuildGEP2(
								               m_builder.get(),
								               el_ty,
								               SequencePointer(seq),
								               &idx,
								               1,
								               "prefetch.ptr"
								           );
						}
						LLVMTypeRef ptr_ty = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
						LLVMTypeRef i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						EmitIntrinsicCall(
							"llvm.prefetch.p0",
							LLVM().LLVMVoidTypeInContext(m_context.get()),
							{ptr_ty, i32_ty, i32_ty, i32_ty},
							{
								ptr,
								LLVM().LLVMConstInt(i32_ty, name == "prefetch_write" ? 1 : 0, false),
								LLVM().LLVMConstInt(i32_ty, 3, false),
								LLVM().LLVMConstInt(i32_ty, 1, false),
							},
							""
						);
						return result;
					}
					if ((IsUnshadowedBuiltinCall(m_semantics, &expression, "simd_mismatch_u8x16")
					     || IsUnshadowedBuiltinCall(m_semantics, &expression, "simd_mismatch_u8x32"))
					    && expression.arguments.size() == 4)
					{
						const bool   is_32 = (name == "simd_mismatch_u8x32");
						LLVMTypeRef  i8ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
						bool         a_ib =
							!InvolvesRawPointerDereference(expression.arguments[0].get());
						LLVMValueRef a_ptr = TryEmitIndexCursorElementPtr(
							expression.arguments[0].get(),
							expression.arguments[1].get(),
							a_ib,
							"simd.a.ptr"
						);
						if (!a_ptr)
						{
							Value        a_seq = EmitExpression(*expression.arguments[0]);
							Value        a_off = EmitExpression(*expression.arguments[1]);
							LLVMValueRef a_idx = to_i64_index(a_off);
							a_ib =
								CanUseInboundsSeqGep(expression.arguments[0].get(), a_seq.type);
							a_ptr = a_ib ? BuildInBoundsNUWGEP2(
								               i8ty,
								               SequencePointer(a_seq),
								               &a_idx,
								               1,
								               "simd.a.ptr",
								               !a_off.type.is_signed
								           )
							             : LLVM().LLVMBuildGEP2(
								               m_builder.get(),
								               i8ty,
								               SequencePointer(a_seq),
								               &a_idx,
								               1,
								               "simd.a.ptr"
								           );
						}
						bool b_ib =
							!InvolvesRawPointerDereference(expression.arguments[2].get());
						LLVMValueRef b_ptr = TryEmitIndexCursorElementPtr(
							expression.arguments[2].get(),
							expression.arguments[3].get(),
							b_ib,
							"simd.b.ptr"
						);
						if (!b_ptr)
						{
							Value        b_seq = EmitExpression(*expression.arguments[2]);
							Value        b_off = EmitExpression(*expression.arguments[3]);
							LLVMValueRef b_idx = to_i64_index(b_off);
							b_ib =
								CanUseInboundsSeqGep(expression.arguments[2].get(), b_seq.type);
							b_ptr = b_ib ? BuildInBoundsNUWGEP2(
								               i8ty,
								               SequencePointer(b_seq),
								               &b_idx,
								               1,
								               "simd.b.ptr",
								               !b_off.type.is_signed
								           )
							             : LLVM().LLVMBuildGEP2(
								               m_builder.get(),
								               i8ty,
								               SequencePointer(b_seq),
								               &b_idx,
								               1,
								               "simd.b.ptr"
								           );
						}
						if (!is_32)
						{
							LLVMTypeRef  v16i8 = LLVM().LLVMVectorType(i8ty, 16);
							LLVMValueRef va =
								LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, a_ptr, "simd.va");
							LLVM().LLVMSetAlignment(va, 1);
							LLVMValueRef vb =
								LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, b_ptr, "simd.vb");
							LLVM().LLVMSetAlignment(vb, 1);
							result.value = EmitSimdMismatch16Core(va, vb, type.is_secret);
							return result;
						}
						const bool is_big_endian =
							m_target_data
							&& LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian;
						if (IsAArch64Target() && !is_big_endian)
						{
							LLVMTypeRef  v16i8 = LLVM().LLVMVectorType(i8ty, 16);
							LLVMTypeRef  i64ty = LLVM().LLVMInt64TypeInContext(m_context.get());
							LLVMTypeRef  i32ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
							LLVMValueRef va0 =
								LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, a_ptr, "simd.va0");
							LLVM().LLVMSetAlignment(va0, 1);
							LLVMValueRef vb0 =
								LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, b_ptr, "simd.vb0");
							LLVM().LLVMSetAlignment(vb0, 1);
							LLVMValueRef c0  = EmitSimdMismatch16Core(va0, vb0);
							LLVMValueRef off16 = LLVM().LLVMConstInt(i64ty, 16, false);
							LLVMValueRef a_hi  = a_ib
							                       ? BuildInBoundsNUWGEP2(
														 i8ty,
														 a_ptr,
														 &off16,
														 1,
														 "simd.a.hi"
													 )
							                       : LLVM().LLVMBuildGEP2(
														 m_builder.get(),
														 i8ty,
														 a_ptr,
														 &off16,
														 1,
														 "simd.a.hi"
													 );
							LLVMValueRef b_hi  = b_ib
							                       ? BuildInBoundsNUWGEP2(
														 i8ty,
														 b_ptr,
														 &off16,
														 1,
														 "simd.b.hi"
													 )
							                       : LLVM().LLVMBuildGEP2(
														 m_builder.get(),
														 i8ty,
														 b_ptr,
														 &off16,
														 1,
														 "simd.b.hi"
													 );
							LLVMValueRef va1 =
								LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, a_hi, "simd.va1");
							LLVM().LLVMSetAlignment(va1, 1);
							LLVMValueRef vb1 =
								LLVM().LLVMBuildLoad2(m_builder.get(), v16i8, b_hi, "simd.vb1");
							LLVM().LLVMSetAlignment(vb1, 1);
							LLVMValueRef c1 = EmitSimdMismatch16Core(va1, vb1);
							LLVMValueRef c16 = LLVM().LLVMConstInt(i32ty, 16, false);
							LLVMValueRef eq16 =
								LLVM().LLVMBuildICmp(m_builder.get(), LLVMIntEQ, c0, c16, "simd.eq16");
							LLVMValueRef hi_idx =
								LLVM().LLVMBuildAdd(m_builder.get(), c1, c16, "simd.hi.idx");
							if (type.is_secret)
							{
								LLVMValueRef mask =
									LLVM().LLVMBuildSExt(m_builder.get(), eq16, i32ty, "simd.ct.m");
								LLVMTypeRef  ptys[1] = {i32ty};
								LLVMTypeRef  asm_fty = LLVM().LLVMFunctionType(i32ty, ptys, 1, 0);
								LLVMValueRef barrier = LLVM().LLVMGetInlineAsm(
									asm_fty,
									"",
									0,
									"=r,0",
									4,
									1,
									0,
									LLVMInlineAsmDialectATT,
									0
								);
								LLVMValueRef args[1] = {mask};
								mask = LLVM().LLVMBuildCall2(
									m_builder.get(),
									asm_fty,
									barrier,
									args,
									1,
									"simd.ct.mb"
								);
								LLVMValueRef inv =
									LLVM().LLVMBuildNot(m_builder.get(), mask, "simd.ct.inv");
								result.value = LLVM().LLVMBuildOr(
									m_builder.get(),
									LLVM().LLVMBuildAnd(m_builder.get(), hi_idx, mask, "simd.ct.h"),
									LLVM().LLVMBuildAnd(m_builder.get(), c0, inv, "simd.ct.l"),
									"simd.mismatch32"
								);
							}
							else
							{
								result.value = LLVM().LLVMBuildSelect(
									m_builder.get(),
									eq16,
									hi_idx,
									c0,
									"simd.mismatch32"
								);
							}
							return result;
						}
						LLVMTypeRef  v32i8 = LLVM().LLVMVectorType(i8ty, 32);
						LLVMTypeRef  i32ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						LLVMTypeRef  i1ty  = LLVM().LLVMInt1TypeInContext(m_context.get());
						LLVMValueRef va =
							LLVM().LLVMBuildLoad2(m_builder.get(), v32i8, a_ptr, "simd.va32");
						LLVM().LLVMSetAlignment(va, 1);
						LLVMValueRef vb =
							LLVM().LLVMBuildLoad2(m_builder.get(), v32i8, b_ptr, "simd.vb32");
						LLVM().LLVMSetAlignment(vb, 1);
						LLVMValueRef neq =
							LLVM().LLVMBuildICmp(m_builder.get(), LLVMIntNE, va, vb, "simd.neq32");
						LLVMValueRef mask =
							LLVM().LLVMBuildBitCast(m_builder.get(), neq, i32ty, "simd.mask32");
						if (type.is_secret)
						{
							// Constant-time lowering across all LLVM versions (including LLVM 19
							// on x86-64 without BMI, where `cttz.i32(..., false)` can emit a
							// zero-check `je` branch): embed a guaranteed-nonzero sentinel bit
							// in `i64` and use `is_zero_poison = true` (`bsfq`/`tzcntq`, 0 branches).
							LLVMTypeRef  i64ty  = LLVM().LLVMInt64TypeInContext(m_context.get());
							LLVMValueRef mask64 = LLVM().LLVMBuildZExt(
								m_builder.get(),
								mask,
								i64ty,
								"simd.m64"
							);
							LLVMValueRef cnt64 = nullptr;
							if (is_big_endian)
							{
								LLVMValueRef hi = LLVM().LLVMBuildShl(
									m_builder.get(),
									mask64,
									LLVM().LLVMConstInt(i64ty, 32, false),
									"simd.m64.hi"
								);
								LLVMValueRef sent = LLVM().LLVMBuildOr(
									m_builder.get(),
									hi,
									LLVM().LLVMConstInt(i64ty, std::uint64_t{1} << 31, false),
									"simd.m64.nz"
								);
								cnt64 = EmitIntrinsicCall(
									"llvm.ctlz.i64",
									i64ty,
									{i64ty, i1ty},
									{sent, LLVM().LLVMConstInt(i1ty, 1, false)},
									"simd.clz64.ct"
								);
							}
							else
							{
								LLVMValueRef sent = LLVM().LLVMBuildOr(
									m_builder.get(),
									mask64,
									LLVM().LLVMConstInt(i64ty, std::uint64_t{1} << 32, false),
									"simd.m64.nz"
								);
								cnt64 = EmitIntrinsicCall(
									"llvm.cttz.i64",
									i64ty,
									{i64ty, i1ty},
									{sent, LLVM().LLVMConstInt(i1ty, 1, false)},
									"simd.ctz64.ct"
								);
							}
							result.value = LLVM().LLVMBuildTrunc(
								m_builder.get(),
								cnt64,
								i32ty,
								"simd.mismatch32"
							);
							return result;
						}
						const char* intrinsic_name =
							is_big_endian ? "llvm.ctlz.i32" : "llvm.cttz.i32";
						result.value = EmitIntrinsicCall(
							intrinsic_name,
							i32ty,
							{i32ty, i1ty},
							{mask, LLVM().LLVMConstInt(i1ty, 0, false)},
							is_big_endian ? "simd.clz32" : "simd.ctz32"
						);
						return result;
					}
					if (IsUnshadowedBuiltinCall(m_semantics, &expression, "cfg")
					    && expression.arguments.size() == 1)
					{
						const ExpressionInfo* info = m_semantics.Get(&expression);
						const bool            val  = info && info->comptime_bool.value_or(false);
						result.value               = LLVM().LLVMConstInt(
                            LLVM().LLVMInt1TypeInContext(m_context.get()),
                            val ? 1 : 0,
                            false
                        );
						return result;
					}
					// =========================================================================
					// Pass 9a: Verified portable SIMD builtin lowering
					// =========================================================================
					if ((name == "vload" || name == "vload_bytes" || name == "vload_partial")
					    && expression.arguments.size() >= 3)
					{
						const bool   is_bytes   = (name == "vload_bytes");
						const bool   is_partial = (name == "vload_partial");
						const bool   byte_step =
							is_bytes
							|| (type.element && type.element->kind == Type::Kind::Integer
							    && type.element->bit_width == 8);
						LLVMValueRef ptr =
							byte_step
								? TryEmitIndexCursorElementPtr(
									  expression.arguments[1].get(),
									  expression.arguments[2].get(),
									  !is_partial
										  && !InvolvesRawPointerDereference(
											  expression.arguments[1].get()
										  ),
									  "vload.ptr"
								  )
								: nullptr;
						if (!ptr)
						{
							Value        seq     = EmitExpression(*expression.arguments[1]);
							Value        off     = EmitExpression(*expression.arguments[2]);
							LLVMValueRef idx     = to_i64_index(off);
							LLVMTypeRef  step_ty = is_bytes
							                         ? LLVM().LLVMInt8TypeInContext(m_context.get())
							                         : LowerType(*type.element);
							const bool use_inbounds =
								!is_partial
								&& CanUseInboundsSeqGep(expression.arguments[1].get(), seq.type);
							ptr = use_inbounds ? BuildInBoundsNUWGEP2(
								                     step_ty,
								                     SequencePointer(seq),
								                     &idx,
								                     1,
								                     "vload.ptr",
								                     !off.type.is_signed
								                 )
							                   : LLVM().LLVMBuildGEP2(
								                     m_builder.get(),
								                     step_ty,
								                     SequencePointer(seq),
								                     &idx,
								                     1,
								                     "vload.ptr"
								                 );
						}
						LLVMTypeRef vec_ty = LowerType(type);
						if (is_partial && expression.arguments.size() == 4)
						{
							Value        cnt  = EmitExpression(*expression.arguments[3]);
							LLVMValueRef mask = EmitVecActiveLaneMask(
								to_i64_index(cnt),
								static_cast<unsigned>(type.array_length)
							);
							LLVMTypeRef ptr_ty = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
							LLVMTypeRef mask_ty = LLVM().LLVMVectorType(
								LLVM().LLVMInt1TypeInContext(m_context.get()),
								static_cast<unsigned>(type.array_length)
							);
							const std::string iname =
								"llvm.masked.load." + VectorIntrinsicSuffix(type) + ".p0";
							LLVMValueRef call = nullptr;
							if (RuntimeLlvmMajorVersion() >= 22)
							{
								call = EmitIntrinsicCall(
									iname,
									vec_ty,
									{ptr_ty, mask_ty, vec_ty},
									{ptr, mask, LLVM().LLVMConstNull(vec_ty)},
									"vload.part"
								);
								const unsigned align_kind =
									LLVM().LLVMGetEnumAttributeKindForName("align", 5);
								if (align_kind != 0)
									LLVM().LLVMAddCallSiteAttribute(
										call,
										1,
										LLVM().LLVMCreateEnumAttribute(m_context.get(), align_kind, 1)
									);
							}
							else
							{
								LLVMTypeRef i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
								call               = EmitIntrinsicCall(
                                    iname,
                                    vec_ty,
                                    {ptr_ty, i32_ty, mask_ty, vec_ty},
                                    {ptr,
                                     LLVM().LLVMConstInt(i32_ty, 1, false),
                                     mask,
                                     LLVM().LLVMConstNull(vec_ty)},
                                    "vload.part"
                                );
							}
							result.value = call;
						}
						else
						{
							LLVMValueRef ld =
								LLVM().LLVMBuildLoad2(m_builder.get(), vec_ty, ptr, "vload");
							LLVM().LLVMSetAlignment(ld, 1);
							if (is_bytes && type.IsIntegerVector() && type.element->bit_width > 8
							    && m_target_data
							    && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
							{
								ld = EmitIntrinsicCall(
									"llvm.bswap." + VectorIntrinsicSuffix(type),
									vec_ty,
									{vec_ty},
									{ld},
									"vload.bswap"
								);
							}
							result.value = ld;
						}
						return result;
					}
					if ((name == "vstore" || name == "vstore_bytes" || name == "vstore_stream"
					     || name == "vstore_partial")
					    && expression.arguments.size() >= 3)
					{
						const bool   is_bytes   = (name == "vstore_bytes");
						const bool   is_stream  = (name == "vstore_stream");
						const bool   is_partial = (name == "vstore_partial");
						const ExpressionInfo* vec_ei =
							m_semantics.Get(expression.arguments[is_partial ? 3 : 2].get());
						const bool byte_step =
							is_bytes
							|| (vec_ei && vec_ei->type.element
							    && vec_ei->type.element->kind == Type::Kind::Integer
							    && vec_ei->type.element->bit_width == 8);
						LLVMValueRef ptr =
							byte_step
								? TryEmitIndexCursorElementPtr(
									  expression.arguments[0].get(),
									  expression.arguments[1].get(),
									  !is_partial
										  && !InvolvesRawPointerDereference(
											  expression.arguments[0].get()
										  ),
									  "vstore.ptr"
								  )
								: nullptr;
						std::optional<Value> cnt_val;
						Value                vec;
						if (ptr)
						{
							if (is_partial && expression.arguments.size() == 4)
								cnt_val = EmitExpression(*expression.arguments[2]);
							vec = EmitExpression(*expression.arguments[is_partial ? 3 : 2]);
						}
						else
						{
							Value        seq = EmitExpression(*expression.arguments[0]);
							Value        off = EmitExpression(*expression.arguments[1]);
							if (is_partial && expression.arguments.size() == 4)
								cnt_val = EmitExpression(*expression.arguments[2]);
							vec                  = EmitExpression(
                                *expression.arguments[is_partial ? 3 : 2]
                            );
							LLVMValueRef idx     = to_i64_index(off);
							LLVMTypeRef  step_ty = is_bytes
							                         ? LLVM().LLVMInt8TypeInContext(m_context.get())
							                         : LowerType(*vec.type.element);
							const bool use_inbounds =
								!is_partial
								&& CanUseInboundsSeqGep(expression.arguments[0].get(), seq.type);
							ptr = use_inbounds ? BuildInBoundsNUWGEP2(
								                     step_ty,
								                     SequencePointer(seq),
								                     &idx,
								                     1,
								                     "vstore.ptr",
								                     !off.type.is_signed
								                 )
							                   : LLVM().LLVMBuildGEP2(
								                     m_builder.get(),
								                     step_ty,
								                     SequencePointer(seq),
								                     &idx,
								                     1,
								                     "vstore.ptr"
								                 );
						}
						LLVMTypeRef  vec_ty = LowerType(vec.type);
						LLVMValueRef val    = vec.value;
						if (is_bytes && vec.type.IsIntegerVector()
						    && vec.type.element->bit_width > 8 && m_target_data
						    && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
						{
							val = EmitIntrinsicCall(
								"llvm.bswap." + VectorIntrinsicSuffix(vec.type),
								vec_ty,
								{vec_ty},
								{val},
								"vstore.bswap"
							);
						}
						if (is_partial && cnt_val)
						{
							LLVMValueRef mask = EmitVecActiveLaneMask(
								to_i64_index(*cnt_val),
								static_cast<unsigned>(vec.type.array_length)
							);
							LLVMTypeRef ptr_ty = LLVM().LLVMPointerTypeInContext(m_context.get(), 0);
							LLVMTypeRef mask_ty = LLVM().LLVMVectorType(
								LLVM().LLVMInt1TypeInContext(m_context.get()),
								static_cast<unsigned>(vec.type.array_length)
							);
							const std::string iname =
								"llvm.masked.store." + VectorIntrinsicSuffix(vec.type) + ".p0";
							if (RuntimeLlvmMajorVersion() >= 22)
							{
								LLVMValueRef call = EmitIntrinsicCall(
									iname,
									LLVM().LLVMVoidTypeInContext(m_context.get()),
									{vec_ty, ptr_ty, mask_ty},
									{val, ptr, mask},
									""
								);
								const unsigned align_kind =
									LLVM().LLVMGetEnumAttributeKindForName("align", 5);
								if (align_kind != 0)
									LLVM().LLVMAddCallSiteAttribute(
										call,
										2,
										LLVM().LLVMCreateEnumAttribute(m_context.get(), align_kind, 1)
									);
							}
							else
							{
								LLVMTypeRef i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
								(void)EmitIntrinsicCall(
									iname,
									LLVM().LLVMVoidTypeInContext(m_context.get()),
									{vec_ty, ptr_ty, i32_ty, mask_ty},
									{val, ptr, LLVM().LLVMConstInt(i32_ty, 1, false), mask},
									""
								);
							}
						}
						else
						{
							LLVMValueRef st = LLVM().LLVMBuildStore(m_builder.get(), val, ptr);
							LLVM().LLVMSetAlignment(st, 1);
							if (is_stream)
							{
								const unsigned nt_kind = LLVM().LLVMGetMDKindIDInContext(
									m_context.get(),
									"nontemporal",
									11
								);
								LLVMMetadataRef one_md = LLVM().LLVMValueAsMetadata(
									LLVM().LLVMConstInt(
										LLVM().LLVMIntTypeInContext(m_context.get(), 32),
										1,
										false
									)
								);
								LLVMMetadataRef node =
									LLVM().LLVMMDNodeInContext2(m_context.get(), &one_md, 1);
								LLVM().LLVMSetMetadata(
									st,
									nt_kind,
									LLVM().LLVMMetadataAsValue(m_context.get(), node)
								);
							}
						}
						return result;
					}
					if ((name == "vadd_sat" || name == "vsub_sat" || name == "vmin"
					     || name == "vmax")
					    && expression.arguments.size() == 2)
					{
						Value       a      = EmitExpression(*expression.arguments[0]);
						Value       b      = EmitExpression(*expression.arguments[1]);
						LLVMTypeRef vec_ty = LowerType(type);
						std::string base;
						if (name == "vadd_sat")
							base = type.is_signed ? "llvm.sadd.sat." : "llvm.uadd.sat.";
						else if (name == "vsub_sat")
							base = type.is_signed ? "llvm.ssub.sat." : "llvm.usub.sat.";
						else if (name == "vmin")
							base = type.IsFloatVector() ? "llvm.minnum."
							     : type.is_signed       ? "llvm.smin."
							                            : "llvm.umin.";
						else
							base = type.IsFloatVector() ? "llvm.maxnum."
							     : type.is_signed       ? "llvm.smax."
							                            : "llvm.umax.";
						result.value = EmitIntrinsicCall(
							base + VectorIntrinsicSuffix(type),
							vec_ty,
							{vec_ty, vec_ty},
							{a.value, b.value},
							name.c_str()
						);
						return result;
					}
					if (name == "vabs" && expression.arguments.size() == 1)
					{
						Value       a      = EmitExpression(*expression.arguments[0]);
						LLVMTypeRef vec_ty = LowerType(type);
						if (type.IsFloatVector())
						{
							result.value = EmitIntrinsicCall(
								"llvm.fabs." + VectorIntrinsicSuffix(type),
								vec_ty,
								{vec_ty},
								{a.value},
								"vfabs"
							);
						}
						else
						{
							LLVMTypeRef i1_ty = LLVM().LLVMInt1TypeInContext(m_context.get());
							result.value      = EmitIntrinsicCall(
                                "llvm.abs." + VectorIntrinsicSuffix(type),
                                vec_ty,
                                {vec_ty, i1_ty},
                                {a.value, LLVM().LLVMConstInt(i1_ty, 0, false)},
                                "vabs"
                            );
						}
						return result;
					}
					if (name == "vabs_diff" && expression.arguments.size() == 2)
					{
						Value        a      = EmitExpression(*expression.arguments[0]);
						Value        b      = EmitExpression(*expression.arguments[1]);
						LLVMTypeRef  vec_ty = LowerType(type);
						const std::string suf = VectorIntrinsicSuffix(type);
						LLVMValueRef mx = EmitIntrinsicCall(
							"llvm.umax." + suf,
							vec_ty,
							{vec_ty, vec_ty},
							{a.value, b.value},
							"vabd.max"
						);
						LLVMValueRef mn = EmitIntrinsicCall(
							"llvm.umin." + suf,
							vec_ty,
							{vec_ty, vec_ty},
							{a.value, b.value},
							"vabd.min"
						);
						result.value = LLVM().LLVMBuildSub(m_builder.get(), mx, mn, "vabd");
						return result;
					}
					if ((name == "vavg" || name == "vavg_round")
					    && expression.arguments.size() == 2)
					{
						Value        a      = EmitExpression(*expression.arguments[0]);
						Value        b      = EmitExpression(*expression.arguments[1]);
						LLVMValueRef ones   = EmitVecSplat(
                            LLVM().LLVMConstInt(LowerType(*type.element), 1, false),
                            static_cast<unsigned>(type.array_length),
                            "vavg.one"
                        );
						LLVMValueRef xr     = LLVM().LLVMBuildXor(m_builder.get(), a.value, b.value, "vavg.xor");
						LLVMValueRef half_x = LLVM().LLVMBuildLShr(m_builder.get(), xr, ones, "vavg.shr");
						if (name == "vavg")
						{
							LLVMValueRef an =
								LLVM().LLVMBuildAnd(m_builder.get(), a.value, b.value, "vavg.and");
							result.value = LLVM().LLVMBuildAdd(m_builder.get(), an, half_x, "vavg");
						}
						else
						{
							LLVMValueRef o =
								LLVM().LLVMBuildOr(m_builder.get(), a.value, b.value, "vavg.or");
							result.value =
								LLVM().LLVMBuildSub(m_builder.get(), o, half_x, "vavg.rnd");
						}
						return result;
					}
					if (name == "vfma" && expression.arguments.size() == 3)
					{
						Value       a      = EmitExpression(*expression.arguments[0]);
						Value       b      = EmitExpression(*expression.arguments[1]);
						Value       c      = EmitExpression(*expression.arguments[2]);
						LLVMTypeRef vec_ty = LowerType(type);
						result.value       = EmitIntrinsicCall(
                            "llvm.fma." + VectorIntrinsicSuffix(type),
                            vec_ty,
                            {vec_ty, vec_ty, vec_ty},
                            {a.value, b.value, c.value},
                            "vfma"
                        );
						return result;
					}
					if (name == "vcast" && expression.arguments.size() == 2)
					{
						Value       src    = EmitExpression(*expression.arguments[1]);
						LLVMTypeRef dst_ty = LowerType(type);
						if (src.type.IsIntegerVector() && type.IsIntegerVector())
						{
							const std::uint32_t sw = src.type.element->bit_width;
							const std::uint32_t dw = type.element->bit_width;
							if (dw == sw)
								result.value = src.value;
							else if (dw < sw)
								result.value = LLVM().LLVMBuildTrunc(
									m_builder.get(),
									src.value,
									dst_ty,
									"vcast.trunc"
								);
							else if (src.type.is_signed)
								result.value = LLVM().LLVMBuildSExt(
									m_builder.get(),
									src.value,
									dst_ty,
									"vcast.sext"
								);
							else
								result.value = LLVM().LLVMBuildZExt(
									m_builder.get(),
									src.value,
									dst_ty,
									"vcast.zext"
								);
						}
						else if (src.type.IsIntegerVector() && type.IsFloatVector())
						{
							result.value = src.type.is_signed
							                 ? LLVM().LLVMBuildSIToFP(
												   m_builder.get(),
												   src.value,
												   dst_ty,
												   "vcast.sitofp"
											   )
							                 : LLVM().LLVMBuildUIToFP(
												   m_builder.get(),
												   src.value,
												   dst_ty,
												   "vcast.uitofp"
											   );
						}
						else if (src.type.IsFloatVector() && type.IsIntegerVector())
						{
							result.value = type.is_signed
							                 ? LLVM().LLVMBuildFPToSI(
												   m_builder.get(),
												   src.value,
												   dst_ty,
												   "vcast.fptosi"
											   )
							                 : LLVM().LLVMBuildFPToUI(
												   m_builder.get(),
												   src.value,
												   dst_ty,
												   "vcast.fptoui"
											   );
						}
						else if (src.type.IsFloatVector() && type.IsFloatVector())
						{
							const std::uint32_t sw = src.type.element->bit_width;
							const std::uint32_t dw = type.element->bit_width;
							if (dw == sw)
								result.value = src.value;
							else if (dw > sw)
								result.value = LLVM().LLVMBuildFPExt(
									m_builder.get(),
									src.value,
									dst_ty,
									"vcast.fpext"
								);
							else
								result.value = LLVM().LLVMBuildFPTrunc(
									m_builder.get(),
									src.value,
									dst_ty,
									"vcast.fptrunc"
								);
						}
						return result;
					}
					if ((name == "vwiden_lo" || name == "vwiden_hi")
					    && expression.arguments.size() == 1)
					{
						Value       src  = EmitExpression(*expression.arguments[0]);
						const unsigned half = static_cast<unsigned>(type.array_length);
						const unsigned base = (name == "vwiden_hi") ? half : 0;
						LLVMTypeRef    i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						std::vector<LLVMValueRef> idxs(half);
						for (unsigned i = 0; i < half; ++i)
							idxs[i] = LLVM().LLVMConstInt(i32_ty, base + i, false);
						LLVMValueRef sub = LLVM().LLVMBuildShuffleVector(
							m_builder.get(),
							src.value,
							LLVM().LLVMGetUndef(LowerType(src.type)),
							LLVM().LLVMConstVector(idxs.data(), half),
							"vwiden.half"
						);
						result.value = type.is_signed
						                 ? LLVM().LLVMBuildSExt(
											   m_builder.get(),
											   sub,
											   LowerType(type),
											   "vwiden.sext"
										   )
						                 : LLVM().LLVMBuildZExt(
											   m_builder.get(),
											   sub,
											   LowerType(type),
											   "vwiden.zext"
										   );
						return result;
					}
					if ((name == "vnarrow_sat" || name == "vnarrow_trunc")
					    && expression.arguments.size() == 2)
					{
						Value          lo   = EmitExpression(*expression.arguments[0]);
						Value          hi   = EmitExpression(*expression.arguments[1]);
						const unsigned half = static_cast<unsigned>(lo.type.array_length);
						const unsigned full = half * 2;
						LLVMTypeRef    i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						std::vector<LLVMValueRef> idxs(full);
						for (unsigned i = 0; i < full; ++i)
							idxs[i] = LLVM().LLVMConstInt(i32_ty, i, false);
						LLVMValueRef wide = LLVM().LLVMBuildShuffleVector(
							m_builder.get(),
							lo.value,
							hi.value,
							LLVM().LLVMConstVector(idxs.data(), full),
							"vnarrow.concat"
						);
						if (name == "vnarrow_sat")
						{
							LLVMTypeRef wide_ty   = LLVM().LLVMTypeOf(wide);
							LLVMTypeRef src_el_ty = LowerType(*lo.type.element);
							const Type  wide_vec_type =
								Type::Vector(*lo.type.element, full);
							const std::string wsuf = VectorIntrinsicSuffix(wide_vec_type);
							const std::uint32_t dbits = type.element->bit_width;
							if (type.is_signed)
							{
								const std::int64_t dmin = -(std::int64_t{1} << (dbits - 1));
								const std::int64_t dmax = (std::int64_t{1} << (dbits - 1)) - 1;
								LLVMValueRef vmin_v = EmitVecSplat(
									LLVM().LLVMConstInt(src_el_ty, static_cast<std::uint64_t>(dmin), true),
									full,
									"vnarrow.min"
								);
								LLVMValueRef vmax_v = EmitVecSplat(
									LLVM().LLVMConstInt(src_el_ty, static_cast<std::uint64_t>(dmax), true),
									full,
									"vnarrow.max"
								);
								wide = EmitIntrinsicCall(
									"llvm.smax." + wsuf,
									wide_ty,
									{wide_ty, wide_ty},
									{wide, vmin_v},
									"vnarrow.cllo"
								);
								wide = EmitIntrinsicCall(
									"llvm.smin." + wsuf,
									wide_ty,
									{wide_ty, wide_ty},
									{wide, vmax_v},
									"vnarrow.clhi"
								);
							}
							else
							{
								const std::uint64_t dmax =
									dbits >= 64 ? ~std::uint64_t{0} : ((std::uint64_t{1} << dbits) - 1);
								LLVMValueRef vmax_v = EmitVecSplat(
									LLVM().LLVMConstInt(src_el_ty, dmax, false),
									full,
									"vnarrow.umax"
								);
								wide = EmitIntrinsicCall(
									"llvm.umin." + wsuf,
									wide_ty,
									{wide_ty, wide_ty},
									{wide, vmax_v},
									"vnarrow.clhi"
								);
							}
						}
						result.value = LLVM().LLVMBuildTrunc(
							m_builder.get(),
							wide,
							LowerType(type),
							"vnarrow"
						);
						return result;
					}
					if (name == "vbitcast" && expression.arguments.size() == 2)
					{
						Value src    = EmitExpression(*expression.arguments[1]);
						result.value = LLVM().LLVMBuildBitCast(
							m_builder.get(),
							src.value,
							LowerType(type),
							"vbitcast"
						);
						return result;
					}
					if (name == "vselect" && expression.arguments.size() == 3)
					{
						Value m      = EmitExpression(*expression.arguments[0]);
						Value a      = EmitExpression(*expression.arguments[1]);
						Value b      = EmitExpression(*expression.arguments[2]);
						result.value = LLVM().LLVMBuildSelect(
							m_builder.get(),
							m.value,
							a.value,
							b.value,
							"vselect"
						);
						return result;
					}
					if (name == "vmovemask" && expression.arguments.size() == 1)
					{
						Value        m     = EmitExpression(*expression.arguments[0]);
						const unsigned lanes = static_cast<unsigned>(m.type.array_length);
						LLVMTypeRef  im_ty = LLVM().LLVMIntTypeInContext(m_context.get(), lanes);
						LLVMValueRef bits =
							LLVM().LLVMBuildBitCast(m_builder.get(), m.value, im_ty, "vmask.bits");
						if (m_target_data
						    && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
						{
							bits = EmitIntrinsicCall(
								"llvm.bitreverse.i" + std::to_string(lanes),
								im_ty,
								{im_ty},
								{bits},
								"vmask.be"
							);
						}
						LLVMTypeRef i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
						result.value = lanes == 64 ? bits
						                           : LLVM().LLVMBuildZExt(
														 m_builder.get(),
														 bits,
														 i64_ty,
														 "vmovemask"
													 );
						return result;
					}
					if ((name == "vany" || name == "vall") && expression.arguments.size() == 1)
					{
						Value       m      = EmitExpression(*expression.arguments[0]);
						LLVMTypeRef m_ty   = LowerType(m.type);
						LLVMTypeRef i1_ty  = LLVM().LLVMInt1TypeInContext(m_context.get());
						const std::string op = (name == "vany") ? "or" : "and";
						result.value = EmitIntrinsicCall(
							"llvm.vector.reduce." + op + "." + VectorIntrinsicSuffix(m.type),
							i1_ty,
							{m_ty},
							{m.value},
							name.c_str()
						);
						return result;
					}
					if (name == "vmask_first" && expression.arguments.size() == 2)
					{
						Value cnt    = EmitExpression(*expression.arguments[1]);
						result.value = EmitVecActiveLaneMask(
							to_i64_index(cnt),
							static_cast<unsigned>(type.array_length)
						);
						return result;
					}
					if (name == "vmask_from_bits" && expression.arguments.size() == 2)
					{
						Value          bits  = EmitExpression(*expression.arguments[1]);
						const unsigned lanes = static_cast<unsigned>(type.array_length);
						LLVMTypeRef    im_ty = LLVM().LLVMIntTypeInContext(m_context.get(), lanes);
						LLVMValueRef   v     = lanes == 64 ? bits.value
						                                   : LLVM().LLVMBuildTrunc(
																 m_builder.get(),
																 bits.value,
																 im_ty,
																 "vmask.tr"
															 );
						if (m_target_data
						    && LLVM().LLVMByteOrder(m_target_data.get()) == LLVMBigEndian)
							v = EmitIntrinsicCall(
								"llvm.bitreverse.i" + std::to_string(lanes),
								im_ty,
								{im_ty},
								{v},
								"vmask.be"
							);
						result.value = LLVM().LLVMBuildBitCast(
							m_builder.get(),
							v,
							LowerType(type),
							"vmask.from_bits"
						);
						return result;
					}
					if (name == "vshuffle" && expression.arguments.size() >= 4)
					{
						const std::size_t lanes = expression.arguments.size() - 2;
						LLVMTypeRef       i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						std::vector<std::uint64_t> mask_vals;
						mask_vals.reserve(lanes);
						std::size_t b_use_count = 0;
						std::size_t b_dst_lane  = 0;
						for (std::size_t i = 2; i < expression.arguments.size(); ++i)
						{
							const ExpressionInfo* ii = m_semantics.Get(expression.arguments[i].get());
							const std::uint64_t   k  = (ii && ii->interval.known) ? ii->interval.lower : 0;
							mask_vals.push_back(k);
							if (k >= lanes)
							{
								++b_use_count;
								b_dst_lane = i - 2;
							}
						}
						// D6: When `b` is a non-constant splat `T(scalar)` and exactly one
						// output lane selects from `b`, lower to `shufflevector(a, poison, ...)`
						// + `insertelement(shuf, scalar, dst_lane)` -> `vpslldq + vpinsrb/w`
						// instead of `vmovd + vpslldq + vpshufb + vpor` (saves a vector reg!).
						const Expr*           b_arg  = expression.arguments[1].get();
						const ExpressionInfo* b_info = m_semantics.Get(b_arg);
						const std::uint32_t   elem_bits =
							(type.IsVector() && type.element) ? type.element->bit_width : 0u;
						const std::uint64_t   total_bits =
							static_cast<std::uint64_t>(lanes) * elem_bits;
						const ExpressionInfo* b_scalar_arg_info =
							(b_arg->kind == Expr::Kind::Call && b_arg->arguments.size() == 1)
								? m_semantics.Get(b_arg->arguments[0].get())
								: nullptr;
						const bool b_is_vec_splat =
							b_arg->kind == Expr::Kind::Call && b_arg->arguments.size() == 1
							&& b_info && b_info->type.WithoutSecret() == type.WithoutSecret()
							&& b_scalar_arg_info && type.element
							&& b_scalar_arg_info->type.WithoutSecret()
							       == type.element->WithoutSecret()
							&& m_semantics.resolved_calls.count(b_arg) == 0
							&& ((b_info->is_type_conversion)
							    || (b_arg->first && b_arg->first->kind == Expr::Kind::Name
							        && Type::ParseBuiltinVectorTypeName(b_arg->first->text)
							               .has_value()));
						const bool splat_insert_profitable =
							b_use_count == 1 && type.IsVector() && type.element && b_is_vec_splat
							&& !TryEvalPureUnsignedConst(b_arg->arguments[0].get()).has_value()
							&& (elem_bits >= 16 || !IsX86Target() || HasTargetFeature("sse4.1"))
							&& !(IsAArch64Target() && total_bits > 128);
						if (splat_insert_profitable)
						{
							Value a          = EmitExpression(*expression.arguments[0]);
							Value scalar_src = EmitExpression(*b_arg->arguments[0]);
							LLVMValueRef scalar_val = MaterializeValue(
								scalar_src, *type.element, b_arg->arguments[0]->span
							);
							LLVMTypeRef               vec_ty = LowerType(type);
							std::vector<LLVMValueRef> idxs;
							idxs.reserve(lanes);
							for (std::size_t lane = 0; lane < lanes; ++lane)
							{
								if (lane == b_dst_lane)
									idxs.push_back(LLVM().LLVMGetUndef(i32_ty));
								else
									idxs.push_back(LLVM().LLVMConstInt(i32_ty, mask_vals[lane], false));
							}
							LLVMValueRef shuf = LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								a.value,
								LLVM().LLVMGetPoison(vec_ty),
								LLVM().LLVMConstVector(idxs.data(), static_cast<unsigned>(idxs.size())),
								"vshuffle.shift"
							);
							result.value = LLVM().LLVMBuildInsertElement(
								m_builder.get(),
								shuf,
								scalar_val,
								LLVM().LLVMConstInt(i32_ty, b_dst_lane, false),
								"vshuffle.ins"
							);
							return result;
						}
						Value                     a = EmitExpression(*expression.arguments[0]);
						Value                     b = EmitExpression(*expression.arguments[1]);
						std::vector<LLVMValueRef> idxs;
						idxs.reserve(lanes);
						for (std::uint64_t k: mask_vals)
							idxs.push_back(LLVM().LLVMConstInt(i32_ty, k, false));
						result.value = LLVM().LLVMBuildShuffleVector(
							m_builder.get(),
							a.value,
							b.value,
							LLVM().LLVMConstVector(idxs.data(), static_cast<unsigned>(idxs.size())),
							"vshuffle"
						);
						return result;
					}
					if (name == "vpshufb" && expression.arguments.size() == 2)
					{
						Value          tbl   = EmitExpression(*expression.arguments[0]);
						Value          idx   = EmitExpression(*expression.arguments[1]);
						const unsigned lanes = static_cast<unsigned>(type.array_length);
						LLVMTypeRef    v_ty  = LowerType(type);
						if (IsX86Target() && lanes == 16 && HasTargetFeature("ssse3"))
						{
							result.value = EmitIntrinsicCall(
								"llvm.x86.ssse3.pshuf.b.128",
								v_ty,
								{v_ty, v_ty},
								{tbl.value, idx.value},
								"pshufb"
							);
							return result;
						}
						if (IsX86Target() && lanes == 32 && HasTargetFeature("avx2"))
						{
							result.value = EmitIntrinsicCall(
								"llvm.x86.avx2.pshuf.b",
								v_ty,
								{v_ty, v_ty},
								{tbl.value, idx.value},
								"vpshufb"
							);
							return result;
						}
						if (IsX86Target() && lanes == 64 && HasTargetFeature("avx512bw"))
						{
							result.value = EmitIntrinsicCall(
								"llvm.x86.avx512.pshuf.b.512",
								v_ty,
								{v_ty, v_ty},
								{tbl.value, idx.value},
								"vpshufb512"
							);
							return result;
						}
						if (IsAArch64Target() && HasTargetFeature("neon"))
						{
							LLVMTypeRef i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
							LLVMTypeRef i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
							LLVMTypeRef v16    = LLVM().LLVMVectorType(i8_ty, 16);
							auto emit_neon_block = [&](LLVMValueRef t16, LLVMValueRef i16)
							{
								LLVMValueRef hi_bit = LLVM().LLVMBuildICmp(
									m_builder.get(),
									LLVMIntSLT,
									i16,
									LLVM().LLVMConstNull(v16),
									"tbl.hib"
								);
								LLVMValueRef low4 = LLVM().LLVMBuildAnd(
									m_builder.get(),
									i16,
									EmitVecSplat(LLVM().LLVMConstInt(i8_ty, 15, false), 16, "m15"),
									"tbl.low4"
								);
								LLVMValueRef adj = LLVM().LLVMBuildSelect(
									m_builder.get(),
									hi_bit,
									EmitVecSplat(LLVM().LLVMConstInt(i8_ty, 128, false), 16, "m128"),
									low4,
									"tbl.idx"
								);
								return EmitIntrinsicCall(
									"llvm.aarch64.neon.tbl1.v16i8",
									v16,
									{v16, v16},
									{t16, adj},
									"vtbl1"
								);
							};
							if (lanes == 16)
							{
								result.value = emit_neon_block(tbl.value, idx.value);
								return result;
							}
							const unsigned blocks = lanes / 16;
							LLVMValueRef   out_v  = LLVM().LLVMGetUndef(v_ty);
							for (unsigned b = 0; b < blocks; ++b)
							{
								std::vector<LLVMValueRef> sub_m(16);
								for (unsigned j = 0; j < 16; ++j)
									sub_m[j] = LLVM().LLVMConstInt(i32_ty, b * 16 + j, false);
								LLVMValueRef m16 = LLVM().LLVMConstVector(sub_m.data(), 16);
								LLVMValueRef t16 = LLVM().LLVMBuildShuffleVector(
									m_builder.get(),
									tbl.value,
									LLVM().LLVMGetUndef(v_ty),
									m16,
									"tbl.t16"
								);
								LLVMValueRef i16 = LLVM().LLVMBuildShuffleVector(
									m_builder.get(),
									idx.value,
									LLVM().LLVMGetUndef(v_ty),
									m16,
									"tbl.i16"
								);
								LLVMValueRef r16 = emit_neon_block(t16, i16);
								for (unsigned j = 0; j < 16; ++j)
								{
									LLVMValueRef lane = LLVM().LLVMBuildExtractElement(
										m_builder.get(),
										r16,
										LLVM().LLVMConstInt(i32_ty, j, false),
										"tbl.e"
									);
									out_v = LLVM().LLVMBuildInsertElement(
										m_builder.get(),
										out_v,
										lane,
										LLVM().LLVMConstInt(i32_ty, b * 16 + j, false),
										"tbl.ins"
									);
								}
							}
							result.value = out_v;
							return result;
						}
						// Portable constant-time 16-byte in-lane fallback (works on baseline x86-64).
						LLVMTypeRef  i8_ty  = LLVM().LLVMInt8TypeInContext(m_context.get());
						LLVMTypeRef  i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						LLVMValueRef zero_v = LLVM().LLVMConstNull(v_ty);
						LLVMValueRef m15    = EmitVecSplat(
                            LLVM().LLVMConstInt(i8_ty, 15, false),
                            lanes,
                            "pshuf.m15"
                        );
						LLVMValueRef idx4 = LLVM().LLVMBuildAnd(
							m_builder.get(),
							idx.value,
							m15,
							"pshuf.low4"
						);
						LLVMValueRef acc = zero_v;
						for (unsigned k = 0; k < 16; ++k)
						{
							std::vector<LLVMValueRef> sh(lanes);
							for (unsigned j = 0; j < lanes; ++j)
								sh[j] = LLVM().LLVMConstInt(i32_ty, (j & ~15u) + k, false);
							LLVMValueRef broadcast_k = LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								tbl.value,
								LLVM().LLVMGetUndef(v_ty),
								LLVM().LLVMConstVector(sh.data(), lanes),
								"pshuf.bk"
							);
							LLVMValueRef kv = EmitVecSplat(
								LLVM().LLVMConstInt(i8_ty, k, false),
								lanes,
								"pshuf.kv"
							);
							LLVMValueRef eq = LLVM().LLVMBuildICmp(
								m_builder.get(),
								LLVMIntEQ,
								idx4,
								kv,
								"pshuf.eq"
							);
							acc = LLVM().LLVMBuildSelect(
								m_builder.get(),
								eq,
								broadcast_k,
								acc,
								"pshuf.sel"
							);
						}
						LLVMValueRef neg = LLVM().LLVMBuildICmp(
							m_builder.get(),
							LLVMIntSLT,
							idx.value,
							zero_v,
							"pshuf.neg"
						);
						result.value =
							LLVM().LLVMBuildSelect(m_builder.get(), neg, zero_v, acc, "vpshufb.sw");
						return result;
					}
					if ((name == "vzip_lo" || name == "vzip_hi" || name == "vunzip_lo"
					     || name == "vunzip_hi")
					    && expression.arguments.size() == 2)
					{
						Value                     a      = EmitExpression(*expression.arguments[0]);
						Value                     b      = EmitExpression(*expression.arguments[1]);
						const unsigned            lanes  = static_cast<unsigned>(type.array_length);
						const unsigned            half   = lanes / 2;
						LLVMTypeRef               i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						std::vector<LLVMValueRef> idxs(lanes);
						if (name == "vzip_lo")
						{
							for (unsigned i = 0; i < half; ++i)
							{
								idxs[2 * i]     = LLVM().LLVMConstInt(i32_ty, i, false);
								idxs[2 * i + 1] = LLVM().LLVMConstInt(i32_ty, lanes + i, false);
							}
						}
						else if (name == "vzip_hi")
						{
							for (unsigned i = 0; i < half; ++i)
							{
								idxs[2 * i]     = LLVM().LLVMConstInt(i32_ty, half + i, false);
								idxs[2 * i + 1] = LLVM().LLVMConstInt(i32_ty, lanes + half + i, false);
							}
						}
						else if (name == "vunzip_lo")
						{
							for (unsigned i = 0; i < lanes; ++i)
								idxs[i] = LLVM().LLVMConstInt(i32_ty, 2 * i, false);
						}
						else
						{
							for (unsigned i = 0; i < lanes; ++i)
								idxs[i] = LLVM().LLVMConstInt(i32_ty, 2 * i + 1, false);
						}
						result.value = LLVM().LLVMBuildShuffleVector(
							m_builder.get(),
							a.value,
							b.value,
							LLVM().LLVMConstVector(idxs.data(), lanes),
							name.c_str()
						);
						return result;
					}
					if ((name == "vshift_lanes_left" || name == "vshift_lanes_right")
					    && expression.arguments.size() == 2)
					{
						Value                 v  = EmitExpression(*expression.arguments[0]);
						const ExpressionInfo* ki = m_semantics.Get(expression.arguments[1].get());
						const unsigned        k =
							static_cast<unsigned>((ki && ki->interval.known) ? ki->interval.lower : 0);
						const unsigned            lanes  = static_cast<unsigned>(type.array_length);
						LLVMTypeRef               i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						LLVMValueRef              zero_v = LLVM().LLVMConstNull(LowerType(type));
						std::vector<LLVMValueRef> idxs(lanes);
						if (name == "vshift_lanes_left")
						{
							// Shift lanes toward higher indices (lane 0..k-1 become 0, lane i gets old i-k).
							for (unsigned i = 0; i < lanes; ++i)
								idxs[i] = LLVM().LLVMConstInt(
									i32_ty,
									i < k ? lanes : (i - k),
									false
								);
						}
						else
						{
							// Shift lanes toward lower indices (lane i gets old i+k, top k become 0).
							for (unsigned i = 0; i < lanes; ++i)
								idxs[i] = LLVM().LLVMConstInt(
									i32_ty,
									i + k >= lanes ? lanes : (i + k),
									false
								);
						}
						result.value = LLVM().LLVMBuildShuffleVector(
							m_builder.get(),
							v.value,
							zero_v,
							LLVM().LLVMConstVector(idxs.data(), lanes),
							name.c_str()
						);
						return result;
					}
					if ((name == "vhsum" || name == "vhsum_wide" || name == "vhmin"
					     || name == "vhmax")
					    && expression.arguments.size() == 1)
					{
						Value src = EmitExpression(*expression.arguments[0]);
						if (name == "vhsum_wide")
						{
							const unsigned lanes  = static_cast<unsigned>(src.type.array_length);
							LLVMTypeRef    i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
							LLVMTypeRef    v64_ty = LLVM().LLVMVectorType(i64_ty, lanes);
							LLVMValueRef   wide   = src.type.element->bit_width == 64
							                          ? src.value
							                          : (src.type.is_signed
							                                 ? LLVM().LLVMBuildSExt(
																   m_builder.get(),
																   src.value,
																   v64_ty,
																   "vhsum.sext"
															   )
							                                 : LLVM().LLVMBuildZExt(
																   m_builder.get(),
																   src.value,
																   v64_ty,
																   "vhsum.zext"
															   ));
							result.value = EmitIntrinsicCall(
								"llvm.vector.reduce.add.v" + std::to_string(lanes) + "i64",
								i64_ty,
								{v64_ty},
								{wide},
								"vhsum.wide"
							);
							return result;
						}
						LLVMTypeRef       vec_ty = LowerType(src.type);
						LLVMTypeRef       el_ty  = LowerType(type);
						const std::string suf    = VectorIntrinsicSuffix(src.type);
						if (name == "vhsum")
						{
							if (src.type.IsFloatVector())
								result.value = EmitIntrinsicCall(
									"llvm.vector.reduce.fadd." + suf,
									el_ty,
									{el_ty, vec_ty},
									{LLVM().LLVMConstNull(el_ty), src.value},
									"vhsum.f"
								);
							else
								result.value = EmitIntrinsicCall(
									"llvm.vector.reduce.add." + suf,
									el_ty,
									{vec_ty},
									{src.value},
									"vhsum"
								);
						}
						else if (name == "vhmin")
						{
							const std::string op = src.type.IsFloatVector() ? "fmin"
							                     : src.type.is_signed       ? "smin"
							                                                : "umin";
							result.value = EmitIntrinsicCall(
								"llvm.vector.reduce." + op + "." + suf,
								el_ty,
								{vec_ty},
								{src.value},
								"vhmin"
							);
						}
						else
						{
							const std::string op = src.type.IsFloatVector() ? "fmax"
							                     : src.type.is_signed       ? "smax"
							                                                : "umax";
							result.value = EmitIntrinsicCall(
								"llvm.vector.reduce." + op + "." + suf,
								el_ty,
								{vec_ty},
								{src.value},
								"vhmax"
							);
						}
						return result;
					}
					if (name == "vsad" && expression.arguments.size() == 2)
					{
						Value          a      = EmitExpression(*expression.arguments[0]);
						Value          b      = EmitExpression(*expression.arguments[1]);
						const unsigned lanes  = static_cast<unsigned>(a.type.array_length);
						LLVMTypeRef    v_ty   = LowerType(a.type);
						LLVMTypeRef    i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
						if (IsX86Target() && lanes == 16 && HasTargetFeature("sse2"))
						{
							LLVMTypeRef  v2i64 = LLVM().LLVMVectorType(i64_ty, 2);
							LLVMValueRef p = EmitIntrinsicCall(
								"llvm.x86.sse2.psad.bw",
								v2i64,
								{v_ty, v_ty},
								{a.value, b.value},
								"psad16"
							);
							result.value = EmitIntrinsicCall(
								"llvm.vector.reduce.add.v2i64",
								i64_ty,
								{v2i64},
								{p},
								"vsad"
							);
							return result;
						}
						if (IsX86Target() && lanes == 32 && HasTargetFeature("avx2"))
						{
							LLVMTypeRef  v4i64 = LLVM().LLVMVectorType(i64_ty, 4);
							LLVMValueRef p = EmitIntrinsicCall(
								"llvm.x86.avx2.psad.bw",
								v4i64,
								{v_ty, v_ty},
								{a.value, b.value},
								"psad32"
							);
							result.value = EmitIntrinsicCall(
								"llvm.vector.reduce.add.v4i64",
								i64_ty,
								{v4i64},
								{p},
								"vsad"
							);
							return result;
						}
						if (IsX86Target() && lanes == 64 && HasTargetFeature("avx512bw"))
						{
							LLVMTypeRef  v8i64 = LLVM().LLVMVectorType(i64_ty, 8);
							LLVMValueRef p = EmitIntrinsicCall(
								"llvm.x86.avx512.psad.bw.512",
								v8i64,
								{v_ty, v_ty},
								{a.value, b.value},
								"psad64"
							);
							result.value = EmitIntrinsicCall(
								"llvm.vector.reduce.add.v8i64",
								i64_ty,
								{v8i64},
								{p},
								"vsad"
							);
							return result;
						}
						// Portable / AArch64 NEON path: zext(umax(a, b) - umin(a, b)) + reduce.add
						const std::string suf = VectorIntrinsicSuffix(a.type);
						LLVMValueRef      mx =
							EmitIntrinsicCall("llvm.umax." + suf, v_ty, {v_ty, v_ty}, {a.value, b.value}, "sad.mx");
						LLVMValueRef mn =
							EmitIntrinsicCall("llvm.umin." + suf, v_ty, {v_ty, v_ty}, {a.value, b.value}, "sad.mn");
						LLVMValueRef diff   = LLVM().LLVMBuildSub(m_builder.get(), mx, mn, "sad.d");
						LLVMTypeRef  v32_ty = LLVM().LLVMVectorType(
                            LLVM().LLVMIntTypeInContext(m_context.get(), 32),
                            lanes
                        );
						LLVMValueRef ext = LLVM().LLVMBuildZExt(m_builder.get(), diff, v32_ty, "sad.z");
						LLVMValueRef s32 = EmitIntrinsicCall(
							"llvm.vector.reduce.add.v" + std::to_string(lanes) + "i32",
							LLVM().LLVMIntTypeInContext(m_context.get(), 32),
							{v32_ty},
							{ext},
							"sad.sum"
						);
						result.value = LLVM().LLVMBuildZExt(m_builder.get(), s32, i64_ty, "vsad");
						return result;
					}
					if ((name == "vdot_i16" || name == "vdot_u8_i8" || name == "vdot_u8_u8")
					    && expression.arguments.size() == 2)
					{
						Value          a      = EmitExpression(*expression.arguments[0]);
						Value          b      = EmitExpression(*expression.arguments[1]);
						const unsigned lanes  = static_cast<unsigned>(a.type.array_length);
						LLVMTypeRef    i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						if (name == "vdot_i16")
						{
							if (IsX86Target() && lanes == 8 && HasTargetFeature("sse2"))
							{
								result.value = EmitIntrinsicCall(
									"llvm.x86.sse2.pmadd.wd",
									LowerType(type),
									{LowerType(a.type), LowerType(b.type)},
									{a.value, b.value},
									"pmaddwd"
								);
								return result;
							}
							if (IsX86Target() && lanes == 16 && HasTargetFeature("avx2"))
							{
								result.value = EmitIntrinsicCall(
									"llvm.x86.avx2.pmadd.wd",
									LowerType(type),
									{LowerType(a.type), LowerType(b.type)},
									{a.value, b.value},
									"vpmaddwd"
								);
								return result;
							}
							const unsigned out_l = lanes / 2;
							LLVMTypeRef    v32_n = LLVM().LLVMVectorType(i32_ty, lanes);
							LLVMValueRef   ae    = LLVM().LLVMBuildSExt(m_builder.get(), a.value, v32_n, "dot.a");
							LLVMValueRef   be    = LLVM().LLVMBuildSExt(m_builder.get(), b.value, v32_n, "dot.b");
							LLVMValueRef   prod  = LLVM().LLVMBuildMul(m_builder.get(), ae, be, "dot.p");
							std::vector<LLVMValueRef> ev(out_l), od(out_l);
							for (unsigned i = 0; i < out_l; ++i)
							{
								ev[i] = LLVM().LLVMConstInt(i32_ty, 2 * i, false);
								od[i] = LLVM().LLVMConstInt(i32_ty, 2 * i + 1, false);
							}
							LLVMValueRef p0 = LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								prod,
								LLVM().LLVMGetUndef(v32_n),
								LLVM().LLVMConstVector(ev.data(), out_l),
								"dot.e"
							);
							LLVMValueRef p1 = LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								prod,
								LLVM().LLVMGetUndef(v32_n),
								LLVM().LLVMConstVector(od.data(), out_l),
								"dot.o"
							);
							result.value = LLVM().LLVMBuildAdd(m_builder.get(), p0, p1, "vdot.i16");
							return result;
						}
						if (name == "vdot_u8_i8")
						{
							if (IsX86Target() && lanes == 16 && HasTargetFeature("ssse3"))
							{
								result.value = EmitIntrinsicCall(
									"llvm.x86.ssse3.pmadd.ub.sw.128",
									LowerType(type),
									{LowerType(a.type), LowerType(b.type)},
									{a.value, b.value},
									"pmaddubsw"
								);
								return result;
							}
							if (IsX86Target() && lanes == 32 && HasTargetFeature("avx2"))
							{
								result.value = EmitIntrinsicCall(
									"llvm.x86.avx2.pmadd.ub.sw",
									LowerType(type),
									{LowerType(a.type), LowerType(b.type)},
									{a.value, b.value},
									"vpmaddubsw"
								);
								return result;
							}
							const unsigned out_l  = lanes / 2;
							LLVMTypeRef    i16_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 16);
							LLVMTypeRef    v16_n  = LLVM().LLVMVectorType(i16_ty, lanes);
							LLVMValueRef   ae     = LLVM().LLVMBuildZExt(m_builder.get(), a.value, v16_n, "dot.a");
							LLVMValueRef   be     = LLVM().LLVMBuildSExt(m_builder.get(), b.value, v16_n, "dot.b");
							LLVMValueRef   prod   = LLVM().LLVMBuildMul(m_builder.get(), ae, be, "dot.p");
							std::vector<LLVMValueRef> ev(out_l), od(out_l);
							for (unsigned i = 0; i < out_l; ++i)
							{
								ev[i] = LLVM().LLVMConstInt(i32_ty, 2 * i, false);
								od[i] = LLVM().LLVMConstInt(i32_ty, 2 * i + 1, false);
							}
							LLVMValueRef p0 = LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								prod,
								LLVM().LLVMGetUndef(v16_n),
								LLVM().LLVMConstVector(ev.data(), out_l),
								"dot.e"
							);
							LLVMValueRef p1 = LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								prod,
								LLVM().LLVMGetUndef(v16_n),
								LLVM().LLVMConstVector(od.data(), out_l),
								"dot.o"
							);
							LLVMTypeRef out_ty = LowerType(type);
							result.value       = EmitIntrinsicCall(
                                "llvm.sadd.sat." + VectorIntrinsicSuffix(type),
                                out_ty,
                                {out_ty, out_ty},
                                {p0, p1},
                                "vdot.u8i8"
                            );
							return result;
						}
						// vdot_u8_u8: 4-way unsigned byte dot product -> u32x(N/4)
						const unsigned out_l = lanes / 4;
						LLVMTypeRef    v32_n = LLVM().LLVMVectorType(i32_ty, lanes);
						LLVMValueRef   ae    = LLVM().LLVMBuildZExt(m_builder.get(), a.value, v32_n, "udot.a");
						LLVMValueRef   be    = LLVM().LLVMBuildZExt(m_builder.get(), b.value, v32_n, "udot.b");
						LLVMValueRef   prod  = LLVM().LLVMBuildMul(m_builder.get(), ae, be, "udot.p");
						auto           pick  = [&](unsigned phase)
						{
							std::vector<LLVMValueRef> m(out_l);
							for (unsigned i = 0; i < out_l; ++i)
								m[i] = LLVM().LLVMConstInt(i32_ty, 4 * i + phase, false);
							return LLVM().LLVMBuildShuffleVector(
								m_builder.get(),
								prod,
								LLVM().LLVMGetUndef(v32_n),
								LLVM().LLVMConstVector(m.data(), out_l),
								"udot.lane"
							);
						};
						LLVMValueRef s01 = LLVM().LLVMBuildAdd(m_builder.get(), pick(0), pick(1), "udot.01");
						LLVMValueRef s23 = LLVM().LLVMBuildAdd(m_builder.get(), pick(2), pick(3), "udot.23");
						result.value     = LLVM().LLVMBuildAdd(m_builder.get(), s01, s23, "vdot.u8u8");
						return result;
					}
					Value source = EmitExpression(*expression.arguments.front());
					if (name == "ctz32" || name == "ctz64")
					{
						result.value =
							emit_bit_count("cttz", source.value, name == "ctz64" ? 64 : 32);
						return result;
					}
					if (name == "clz32" || name == "clz64")
					{
						result.value =
							emit_bit_count("ctlz", source.value, name == "clz64" ? 64 : 32);
						return result;
					}
					if (name == "popcnt32" || name == "popcnt64")
					{
						const std::uint32_t bits = (name == "popcnt64") ? 64 : 32;
						LLVMTypeRef         ity  = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						LLVMValueRef        cnt  = EmitIntrinsicCall(
                            "llvm.ctpop.i" + std::to_string(bits),
                            ity,
                            {ity},
                            {source.value},
                            "popcnt"
                        );
						result.value = bits == 64
						                 ? LLVM().LLVMBuildTrunc(
											   m_builder.get(),
											   cnt,
											   LLVM().LLVMIntTypeInContext(m_context.get(), 32),
											   "popcnt.u32"
										   )
						                 : cnt;
						return result;
					}
					if (name == "bswap16" || name == "bswap32" || name == "bswap64")
					{
						const std::uint32_t bits =
							name == "bswap64" ? 64 : (name == "bswap32" ? 32 : 16);
						result.value = emit_bswap(source.value, bits);
						return result;
					}
					if (name == "bitreverse32" || name == "bitreverse64")
					{
						const std::uint32_t bits = (name == "bitreverse64") ? 64 : 32;
						LLVMTypeRef         ity  = LLVM().LLVMIntTypeInContext(m_context.get(), bits);
						result.value             = EmitIntrinsicCall(
                            "llvm.bitreverse.i" + std::to_string(bits),
                            ity,
                            {ity},
                            {source.value},
                            name.c_str()
                        );
						return result;
					}
					if (name == "finite")
					{
						LLVMTypeRef  fty  = LowerType(source.type);
						LLVMValueRef diff = LLVM().LLVMBuildFSub(
							m_builder.get(),
							source.value,
							source.value,
							"finite.diff"
						);
						LLVMValueRef zero = LLVM().LLVMConstNull(fty);
						result.value      = LLVM().LLVMBuildFCmp(
                            m_builder.get(),
                            LLVMRealOEQ,
                            diff,
                            zero,
                            "is.finite"
                        );
						return result;
					}
					if (name == "trunc" || name == "floor" || name == "ceil" || name == "round")
					{
						LLVMTypeRef fty = LowerType(source.type);
						const std::string intrinsic_name =
							"llvm." + name + ".f" + std::to_string(source.type.bit_width);
						LLVMTypeRef param_types[1] = {fty};
						LLVMTypeRef fn_type        = LLVM().LLVMFunctionType(fty, param_types, 1, 0);
						LLVMValueRef intrinsic =
							LLVM().LLVMGetNamedFunction(m_module.get(), intrinsic_name.c_str());
						if (!intrinsic)
							intrinsic = LLVM().LLVMAddFunction(
								m_module.get(),
								intrinsic_name.c_str(),
								fn_type
							);
						LLVMValueRef args[1] = {source.value};
						result.value         = LLVM().LLVMBuildCall2(
                            m_builder.get(),
                            fn_type,
                            intrinsic,
                            args,
                            1,
                            name.c_str()
                        );
						return result;
					}
					if (name == "raw_ptr" && type.kind == Type::Kind::Pointer)
					{
						result.value = SequencePointer(source);
						return result;
					}
					if ((type.IsVector() || type.IsVectorMask())
					    && !(source.type.IsVector() || source.type.IsVectorMask()))
					{
						LLVMTypeRef  vec_ty = LowerType(type);
						LLVMTypeRef  i32_ty = LLVM().LLVMIntTypeInContext(m_context.get(), 32);
						const Type   lane_type =
							type.IsVectorMask() ? Type::Bool() : *type.element;
						LLVMValueRef lane = MaterializeValue(
							source,
							lane_type,
							expression.arguments[0]->span
						);
						LLVMValueRef v0 = LLVM().LLVMBuildInsertElement(
							m_builder.get(),
							LLVM().LLVMGetUndef(vec_ty),
							lane,
							LLVM().LLVMConstInt(i32_ty, 0, false),
							"vec.splat.ins"
						);
						std::vector<LLVMValueRef> zeros(
							static_cast<std::size_t>(type.array_length),
							LLVM().LLVMConstInt(i32_ty, 0, false)
						);
						LLVMValueRef mask = LLVM().LLVMConstVector(
							zeros.data(),
							static_cast<unsigned>(zeros.size())
						);
						result.value = LLVM().LLVMBuildShuffleVector(
							m_builder.get(),
							v0,
							LLVM().LLVMGetUndef(vec_ty),
							mask,
							"vec.splat"
						);
						return result;
					}
					if (!type.IsConcreteFloat() && !type.IsConcreteInteger()
					    && type.kind != Type::Kind::Enum && type.WithoutSecret() != Type::Bool())
					{
						source.type = type;
						return source;
					}
					if (type.IsConcreteInteger() && source.type.IsConcreteFloat())
					{
						result.value = type.is_signed ? LLVM().LLVMBuildFPToSI(
															m_builder.get(),
															source.value,
															LowerType(type),
															"float.to.sint"
														)
						                              : LLVM().LLVMBuildFPToUI(
															m_builder.get(),
															source.value,
															LowerType(type),
															"float.to.uint"
														);
						return result;
					}
					if (type.IsConcreteFloat())
					{
						if (source.type.IsConcreteFloat())
							result.value = source.type.bit_width == type.bit_width ? source.value
							             : source.type.bit_width < type.bit_width
							                 ? LLVM().LLVMBuildFPExt(
												   m_builder.get(),
												   source.value,
												   LowerType(type),
												   "float.extend"
											   )
							                 : LLVM().LLVMBuildFPTrunc(
												   m_builder.get(),
												   source.value,
												   LowerType(type),
												   "float.truncate"
											   );
						else
							result.value = source.type.is_signed ? LLVM().LLVMBuildSIToFP(
																	   m_builder.get(),
																	   source.value,
																	   LowerType(type),
																	   "signed.to.float"
																   )
							                                     : LLVM().LLVMBuildUIToFP(
																	   m_builder.get(),
																	   source.value,
																	   LowerType(type),
																	   "unsigned.to.float"
																   );
					}
					else if (type.WithoutSecret() == Type::Bool()
					         && source.type.WithoutSecret() != Type::Bool())
					{
						result.value = LLVM().LLVMBuildICmp(
							m_builder.get(),
							LLVMIntNE,
							source.value,
							LLVM().LLVMConstNull(LowerType(source.type)),
							"to.bool"
						);
					}
					else if (source.type.WithoutSecret() == Type::Bool()
					         && type.WithoutSecret() != Type::Bool())
					{
						result.value = LLVM().LLVMBuildZExt(
							m_builder.get(),
							source.value,
							LowerType(type),
							"from.bool"
						);
					}
					else
					{
						result.value = LLVM().LLVMBuildIntCast2(
							m_builder.get(),
							source.value,
							LowerType(type),
							source.type.is_signed,
							"cast"
						);
					}
					return result;
				}
				const FunctionSymbol&     symbol = m_semantics.functions.at(name);
				// Collect roots of any mutable (`out` or non-const pointer/slice) arguments so
				// a `const Struct` passed by pointer never aliases a mutated argument in the same
				// call (e.g. `copy_step(s, s)` keeps exact value semantics via a temp copy).
				std::vector<const void*> mutated_roots;
				bool                     has_unknown_mutated = false;
				for (std::size_t mi = 0; mi < symbol.parameters.size(); ++mi)
				{
					const ParameterSymbol& mp = symbol.parameters[mi];
					if (mp.out
					    || ((mp.type.kind == Type::Kind::Pointer
					         || mp.type.kind == Type::Kind::Slice)
					        && !mp.type.is_const))
					{
						const void* root = CallArgRootSymbol(expression.arguments[mi].get());
						if (root)
							mutated_roots.push_back(root);
						else
							has_unknown_mutated = true;
					}
					else if ((mp.type.kind == Type::Kind::Slice
					          || mp.type.kind == Type::Kind::Pointer)
					             ? (!mp.type.element
					                || TypeContainsPointerOrSlice(*mp.type.element))
					             : TypeContainsPointerOrSlice(mp.type))
					{
						// A by-value aggregate or `const` slice/pointer whose elements contain
						// nested slice/pointer views can reach and mutate memory outside its own
						// stack copy; force snapshot safety while keeping flat `const T[]` fast.
						has_unknown_mutated = true;
					}
				}
				const bool                use_sret  = ReturnBySretPointer(symbol);
				LLVMValueRef              sret_slot = nullptr;
				std::vector<LLVMValueRef> arguments;
				if (use_sret)
				{
					sret_slot = CreateAlloca(symbol.return_type, "sret.tmp");
					arguments.push_back(sret_slot);
				}
				for (std::size_t index = 0; index < symbol.parameters.size(); ++index)
				{
					const ParameterSymbol& parameter = symbol.parameters[index];
					if (parameter.out)
					{
						arguments.push_back(EmitAddress(*expression.arguments[index]));
					}
					else if (PassParamByPointer(symbol, parameter))
					{
						const Expr&           arg_expr = *expression.arguments[index];
						const ExpressionInfo* arg_info = m_semantics.Get(&arg_expr);
						const void*           arg_root = CallArgRootSymbol(&arg_expr);
						const bool            can_borrow_directly =
							PassStructByConstPointer(symbol, parameter);
						// Check whether `arg_expr` accesses memory through a slice or pointer
						// indirection (which could alias another mutable slice/pointer argument
						// even when their syntactic root symbols differ).
						bool arg_through_view_or_ptr = false;
						{
							const Expr* cur = &arg_expr;
							while (cur)
							{
								if (cur->kind == Expr::Kind::Unary && cur->text == "*")
								{
									arg_through_view_or_ptr = true;
									break;
								}
								if (cur->kind == Expr::Kind::Index && cur->first)
								{
									const ExpressionInfo* base_i = m_semantics.Get(cur->first.get());
									if (base_i
									    && (base_i->type.kind == Type::Kind::Slice
									        || base_i->type.kind == Type::Kind::Pointer))
									{
										arg_through_view_or_ptr = true;
										break;
									}
									cur = cur->first.get();
									continue;
								}
								if (cur->kind == Expr::Kind::Member && cur->first)
								{
									cur = cur->first.get();
									continue;
								}
								break;
							}
						}
						// Check whether any later argument expression contains a function call
						// (which could mutate `arg_expr`'s backing storage via `out`/pointer
						// before this call executes, e.g. `read(b, set(b))`).
						auto expr_may_mutate = [&](auto&& self, const Expr* e) -> bool
						{
							if (!e)
								return false;
							if (e->kind == Expr::Kind::Call)
								return true;
							if (self(self, e->first.get()) || self(self, e->second.get())
							    || self(self, e->third.get()))
								return true;
							for (const auto& a: e->arguments)
								if (self(self, a.get()))
									return true;
							for (const auto& it: e->initializers)
								if (self(self, it.value.get()))
									return true;
							return false;
						};
						bool later_arg_may_mutate = false;
						for (std::size_t li = index + 1; li < expression.arguments.size(); ++li)
							if (expr_may_mutate(expr_may_mutate, expression.arguments[li].get()))
							{
								later_arg_may_mutate = true;
								break;
							}
						const bool has_any_mutated =
							has_unknown_mutated || !mutated_roots.empty();
						// A stack local whose address/slice NEVER escaped in this function cannot
						// alias any slice, pointer, or global argument. An immutable `const` global
						// cannot be modified by any valid program. Every other `const Struct` arg
						// (escaped locals, parameters, mutable globals, or slice/ptr dereferences)
						// is snapshot-copied whenever the call can mutate aliasing storage.
						const bool is_unescaped_local =
							arg_root != nullptr
							&& m_local_var_symbols.count(arg_root) != 0
							&& m_escaped_local_symbols.count(arg_root) == 0;
						const bool is_immutable_global =
							arg_root != nullptr
							&& m_local_var_symbols.count(arg_root) == 0
							&& arg_info != nullptr && !arg_info->is_mutable
							&& !arg_through_view_or_ptr
							&& arg_expr.kind == Expr::Kind::Name
							&& m_globals.count(arg_expr.text) != 0
							&& m_const_globals.count(arg_expr.text) != 0;
						const bool is_mutable_global =
							arg_expr.kind == Expr::Kind::Name
							&& m_globals.count(arg_expr.text) != 0
							&& (!arg_info || arg_info->is_mutable);
						const bool callee_may_write_globals =
							m_fn_writes_mutable_global.count(name) != 0;
						const bool may_alias_mutated =
							has_unknown_mutated || later_arg_may_mutate
							|| is_mutable_global
							|| (callee_may_write_globals && !is_unescaped_local
							    && !is_immutable_global)
							|| (arg_root
							    && std::find(
									   mutated_roots.begin(),
									   mutated_roots.end(),
									   arg_root
								   ) != mutated_roots.end())
							|| (has_any_mutated && !is_unescaped_local && !is_immutable_global);
						LLVMValueRef ptr = nullptr;
						if (can_borrow_directly && !may_alias_mutated && arg_info
						    && arg_info->is_lvalue)
							ptr = EmitAddress(arg_expr);
						if (!ptr)
						{
							Value arg_val = EmitExpression(arg_expr);
							ptr = CreateAlloca(
								parameter.type,
								can_borrow_directly ? "const.struct.arg" : "indirect.arg"
							);
							EmitStoreValue(ptr, arg_val, parameter.type, arg_expr.span);
						}
						arguments.push_back(ptr);
					}
					else if (parameter.type.kind == Type::Kind::Slice)
					{
						Value sequence = EmitExpression(*expression.arguments[index]);
						arguments.push_back(SequencePointer(sequence));
						arguments.push_back(SequenceLength(sequence));
					}
					else
					{
						Value arg_val = EmitExpression(*expression.arguments[index]);
						arguments.push_back(MaterializeValue(
							arg_val,
							parameter.type,
							expression.arguments[index]->span
						));
					}
				}
				LLVMValueRef callee_fn = m_functions.at(name);
				LLVMValueRef call_inst = LLVM().LLVMBuildCall2(
					m_builder.get(),
					m_function_types.at(name),
					callee_fn,
					arguments.data(),
					arguments.size(),
					(use_sret || type.kind == Type::Kind::Void) ? "" : "call"
				);
				// Sync call-site calling convention with callee (mandatory for `preserve_mostcc`).
				if (const unsigned callee_cc = LLVM().LLVMGetFunctionCallConv(callee_fn);
				    callee_cc != 0)
					LLVM().LLVMSetInstructionCallConv(call_inst, callee_cc);
				if (!use_sret)
					if (const char* extension = ExtensionAttribute(symbol.return_type))
						AddCallAttribute(call_inst, LLVMAttributeReturnIndex, extension);
				unsigned llvm_index = 0;
				if (use_sret)
				{
					AddCallAttribute(call_inst, llvm_index + 1, "noalias");
					AddCallAttribute(call_inst, llvm_index + 1, "nonnull");
					LLVMTypeRef         sret_ll_ty = LowerType(symbol.return_type);
					const std::uint64_t sret_sz =
						LLVM().LLVMABISizeOfType(m_target_data.get(), sret_ll_ty);
					const std::uint64_t sret_al =
						LLVM().LLVMABIAlignmentOfType(m_target_data.get(), sret_ll_ty);
					if (sret_sz > 0)
					{
						AddCallValueAttribute(call_inst, llvm_index + 1, "dereferenceable", sret_sz);
						if (sret_al > 1)
							AddCallValueAttribute(call_inst, llvm_index + 1, "align", sret_al);
						AddCallAttribute(call_inst, llvm_index + 1, "writable");
					}
					++llvm_index;
				}
				for (const ParameterSymbol& parameter: symbol.parameters)
				{
					if (parameter.out && !symbol.is_extern)
					{
						LLVMTypeRef         out_ll_ty = LowerType(parameter.type);
						const std::uint64_t out_sz =
							LLVM().LLVMABISizeOfType(m_target_data.get(), out_ll_ty);
						const std::uint64_t out_al =
							LLVM().LLVMABIAlignmentOfType(m_target_data.get(), out_ll_ty);
						if (out_sz > 0)
						{
							AddCallAttribute(call_inst, llvm_index + 1, "nonnull");
							if (!symbol.is_unsafe)
							{
								AddCallValueAttribute(
									call_inst, llvm_index + 1, "dereferenceable", out_sz
								);
								if (out_al > 1)
									AddCallValueAttribute(
										call_inst, llvm_index + 1, "align", out_al
									);
							}
						}
					}
					if (PassParamByPointer(symbol, parameter))
					{
						AddCallAttribute(call_inst, llvm_index + 1, "readonly");
						AddCallAttribute(call_inst, llvm_index + 1, "nonnull");
						LLVMTypeRef         p_ll_ty = LowerType(parameter.type);
						const std::uint64_t p_sz =
							LLVM().LLVMABISizeOfType(m_target_data.get(), p_ll_ty);
						const std::uint64_t p_al =
							LLVM().LLVMABIAlignmentOfType(m_target_data.get(), p_ll_ty);
						if (p_sz > 0 && !symbol.is_unsafe)
						{
							AddCallValueAttribute(
								call_inst, llvm_index + 1, "dereferenceable", p_sz
							);
							if (p_al > 1)
								AddCallValueAttribute(call_inst, llvm_index + 1, "align", p_al);
						}
					}
					else if (!parameter.out && parameter.type.kind != Type::Kind::Slice)
						if (const char* extension = ExtensionAttribute(parameter.type))
							AddCallAttribute(call_inst, llvm_index + 1, extension);
					llvm_index +=
						parameter.type.kind == Type::Kind::Slice && !parameter.out ? 2 : 1;
				}
				if (use_sret)
				{
					result.address = sret_slot;
					if (!IsLargeAggregate(symbol.return_type))
						result.value = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							LowerType(symbol.return_type),
							sret_slot,
							"sret.load"
						);
				}
				else
					result.value = call_inst;
				return result;
			}

			Value EmitHostedIOCall(const Expr& expression, const Type& type)
			{
				Value result;
				result.type = type;
				const HostedIOFunction hosted_function =
					ClassifyHostedIOFunction(expression.first->text);
				Value        sequence = EmitExpression(*expression.arguments.front());
				LLVMValueRef pointer  = SequencePointer(sequence);
				LLVMValueRef length   = SequenceLength(sequence);
				if (!m_host_write)
				{
					LLVMTypeRef parameters[] = {
						LLVM().LLVMIntTypeInContext(m_context.get(), 32),
						LLVM().LLVMPointerTypeInContext(m_context.get(), 0),
						LLVM().LLVMInt64TypeInContext(m_context.get()),
					};
					m_host_write_type = LLVM().LLVMFunctionType(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						parameters,
						3,
						false
					);
					m_host_write =
						LLVM().LLVMAddFunction(m_module.get(), "write", m_host_write_type);
					if (const char* fd_ext = ExtensionAttribute(Type::Integer(32, true, "i32")))
						AddAttribute(m_host_write, 1, fd_ext);
				}
				LLVMValueRef arguments[] = {
					LLVM().LLVMConstInt(
						LLVM().LLVMIntTypeInContext(m_context.get(), 32),
						HostedIOWritesToStderr(hosted_function) ? 2 : 1,
						false
					),
					pointer,
					length,
				};
				LLVMValueRef written = LLVM().LLVMBuildCall2(
					m_builder.get(),
					m_host_write_type,
					m_host_write,
					arguments,
					3,
					type.kind == Type::Kind::Void ? "" : "written"
				);
				if (const char* fd_ext = ExtensionAttribute(Type::Integer(32, true, "i32")))
					AddCallAttribute(written, 1, fd_ext);
				if (HostedIOAppendsNewline(hosted_function))
				{
					if (!m_newline)
					{
						LLVMTypeRef  byte_type    = LLVM().LLVMInt8TypeInContext(m_context.get());
						LLVMValueRef newline      = LLVM().LLVMConstInt(byte_type, '\n', false);
						LLVMTypeRef  newline_type = LLVM().LLVMArrayType2(byte_type, 1);
						m_newline =
							LLVM().LLVMAddGlobal(m_module.get(), newline_type, ".rhenium.newline");
						LLVM().LLVMSetInitializer(
							m_newline,
							LLVM().LLVMConstArray2(byte_type, &newline, 1)
						);
						LLVM().LLVMSetGlobalConstant(m_newline, 1);
						LLVM().LLVMSetLinkage(m_newline, LLVMPrivateLinkage);
						LLVM().LLVMSetUnnamedAddress(m_newline, LLVMGlobalUnnamedAddr);
					}
					LLVMValueRef newline_arguments[] = {
						arguments[0],
						m_newline,
						LLVM()
							.LLVMConstInt(LLVM().LLVMInt64TypeInContext(m_context.get()), 1, false),
					};
					LLVMValueRef nl_call = LLVM().LLVMBuildCall2(
						m_builder.get(),
						m_host_write_type,
						m_host_write,
						newline_arguments,
						3,
						""
					);
					if (const char* fd_ext = ExtensionAttribute(Type::Integer(32, true, "i32")))
						AddCallAttribute(nl_call, 1, fd_ext);
					return result;
				}
				result.value = written;
				return result;
			}

			Value EmitBits(const Expr& expression, const Type& type)
			{
				Value               source  = EmitExpression(*expression.first->first);
				const Expr&         range   = *expression.second;
				const ExpressionInfo* begin_info = m_semantics.Get(range.first.get());
				const std::uint64_t   begin      = begin_info && begin_info->interval.known
				                                     ? begin_info->interval.lower
				                                     : range.first->integer_value;
				LLVMValueRef        shifted = source.value;
				if (begin != 0)
					shifted = LLVM().LLVMBuildLShr(
						m_builder.get(),
						source.value,
						LLVM().LLVMConstInt(LowerType(source.type), begin, false),
						"bits.shift"
					);
				Value result;
				result.type = type;
				result.value =
					LLVM().LLVMBuildTrunc(m_builder.get(), shifted, LowerType(type), "bits");
				return result;
			}

			LLVMValueRef EmitAddress(const Expr& expression)
			{
				if (expression.kind == Expr::Kind::Name)
				{
					const ExpressionInfo* name_info = m_semantics.Get(&expression);
					const Local*          local =
						LookupLocal(expression.text, name_info ? name_info->symbol : nullptr);
					if (local)
						return local->is_index_cursor ? nullptr : local->address;
					const auto global = m_globals.find(expression.text);
					return global == m_globals.end() ? nullptr : global->second;
				}
				if (expression.kind == Expr::Kind::Unary && expression.text == "*")
					return EmitExpression(*expression.first).value;
				if (expression.kind == Expr::Kind::Member && expression.first)
				{
					if (const auto rg = m_semantics.resolved_globals.find(&expression);
					    rg != m_semantics.resolved_globals.end())
					{
						const auto global = m_globals.find(rg->second);
						return global == m_globals.end() ? nullptr : global->second;
					}
					const ExpressionInfo* base_info = m_semantics.Get(expression.first.get());
					if (base_info && base_info->type.kind == Type::Kind::Struct)
					{
						LLVMValueRef base_address = EmitAddress(*expression.first);
						if (!base_address)
							return nullptr;
						const auto struct_it = m_semantics.structs.find(base_info->type.name);
						if (struct_it == m_semantics.structs.end())
							return nullptr;
						const auto field_it =
							struct_it->second.field_indices.find(expression.text);
						if (field_it == struct_it->second.field_indices.end())
							return nullptr;
						return LLVM().LLVMBuildStructGEP2(
							m_builder.get(),
							LowerType(base_info->type),
							base_address,
							field_it->second,
							("field." + expression.text).c_str()
						);
					}
				}
				if (expression.kind != Expr::Kind::Index)
					return nullptr;
				const bool allow_inbounds = !InvolvesRawPointerDereference(expression.first.get());
				if (LLVMValueRef cursor_ptr = TryEmitIndexCursorElementPtr(
						expression.first.get(),
						expression.second.get(),
						allow_inbounds,
						"index.address"
					))
					return cursor_ptr;
				Value sequence = EmitExpression(*expression.first);
				Value index    = EmitExpression(*expression.second);
				if (!sequence.type.element)
					return nullptr;
				LLVMValueRef index_value = index.value;
				LLVMTypeRef  usize_type  = LLVM().LLVMInt64TypeInContext(m_context.get());
				if (index_value
				    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(index_value)) == LLVMIntegerTypeKind
				    && LLVM().LLVMGetIntTypeWidth(LLVM().LLVMTypeOf(index_value)) != 64)
					index_value = LLVM().LLVMBuildIntCast2(
						m_builder.get(),
						index_value,
						usize_type,
						false,
						"index.usize"
					);
				if (sequence.type.kind == Type::Kind::Array)
				{
					LLVMValueRef array_address = sequence.address;
					if (!array_address && sequence.value)
					{
						array_address = CreateAlloca(sequence.type, "array.tmp");
						EmitStoreValue(array_address, sequence, sequence.type, expression.span);
					}
					if (!array_address)
						return nullptr;
					LLVMValueRef zero = LLVM().LLVMConstInt(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						0,
						false
					);
					LLVMValueRef indices[] = {zero, index_value};
					return allow_inbounds
					         ? BuildInBoundsNUWGEP2(
								   LowerType(sequence.type),
								   array_address,
								   indices,
								   2,
								   "index.address",
								   !index.type.is_signed
							   )
					         : LLVM().LLVMBuildGEP2(
								   m_builder.get(),
								   LowerType(sequence.type),
								   array_address,
								   indices,
								   2,
								   "index.address"
							   );
				}
				LLVMValueRef pointer = SequencePointer(sequence);
				if (allow_inbounds
				    && (sequence.type.kind == Type::Kind::Slice
				        || sequence.type.kind == Type::Kind::DynamicArray))
					return BuildInBoundsNUWGEP2(
						LowerType(*sequence.type.element),
						pointer,
						&index_value,
						1,
						"index.address",
						!index.type.is_signed
					);
				return LLVM().LLVMBuildGEP2(
					m_builder.get(),
					LowerType(*sequence.type.element),
					pointer,
					&index_value,
					1,
					"index.address"
				);
			}

			LLVMValueRef SequencePointer(const Value& sequence)
			{
				if (sequence.type.kind == Type::Kind::Slice)
				{
					if (sequence.value)
					{
						if (LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(sequence.value))
						    == LLVMStructTypeKind)
							return LLVM().LLVMBuildExtractValue(
								m_builder.get(),
								sequence.value,
								0,
								"slice.ptr"
							);
						return sequence.value;
					}
					if (sequence.address)
					{
						LLVMValueRef loaded = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							SliceStructType(),
							sequence.address,
							"slice.load"
						);
						return LLVM().LLVMBuildExtractValue(
							m_builder.get(),
							loaded,
							0,
							"slice.ptr"
						);
					}
					return nullptr;
				}
				if (sequence.type.kind == Type::Kind::Pointer)
					return sequence.value;
				if (sequence.type.kind == Type::Kind::DynamicArray)
					return sequence.address;
				if (sequence.type.kind == Type::Kind::Array)
				{
					LLVMValueRef array_address = sequence.address;
					if (!array_address && sequence.value)
					{
						array_address = CreateAlloca(sequence.type, "array.tmp");
						LLVM().LLVMBuildStore(m_builder.get(), sequence.value, array_address);
					}
					if (array_address)
					{
						LLVMValueRef zero = LLVM().LLVMConstInt(
							LLVM().LLVMInt64TypeInContext(m_context.get()),
							0,
							false
						);
						LLVMValueRef indices[] = {zero, zero};
						return LLVM().LLVMBuildInBoundsGEP2(
							m_builder.get(),
							LowerType(sequence.type),
							array_address,
							indices,
							2,
							"array.data"
						);
					}
				}
				return nullptr;
			}

			LLVMValueRef SequenceLength(const Value& sequence)
			{
				if (sequence.type.kind == Type::Kind::Array)
					return LLVM().LLVMConstInt(
						LLVM().LLVMInt64TypeInContext(m_context.get()),
						sequence.type.array_length,
						false
					);
				if (sequence.type.kind == Type::Kind::Slice)
				{
					if (sequence.length)
						return sequence.length;
					if (sequence.tail_end_ptr && sequence.value)
					{
						LLVMTypeRef  i64_ty = LLVM().LLVMInt64TypeInContext(m_context.get());
						LLVMValueRef end_i  = LLVM().LLVMBuildPtrToInt(
                            m_builder.get(),
                            sequence.tail_end_ptr,
                            i64_ty,
                            "tail.end.i"
                        );
						LLVMValueRef cur_i = LLVM().LLVMBuildPtrToInt(
							m_builder.get(),
							sequence.value,
							i64_ty,
							"tail.cur.i"
						);
						LLVMValueRef diff = LLVM().LLVMBuildSub(
							m_builder.get(),
							end_i,
							cur_i,
							"tail.len"
						);
						LLVM().LLVMSetNUW(diff, 1);
						return diff;
					}
					if (sequence.value
					    && LLVM().LLVMGetTypeKind(LLVM().LLVMTypeOf(sequence.value))
					           == LLVMStructTypeKind)
						return LLVM().LLVMBuildExtractValue(
							m_builder.get(),
							sequence.value,
							1,
							"slice.len"
						);
					if (sequence.address)
					{
						LLVMValueRef loaded = LLVM().LLVMBuildLoad2(
							m_builder.get(),
							SliceStructType(),
							sequence.address,
							"slice.load"
						);
						return LLVM().LLVMBuildExtractValue(
							m_builder.get(),
							loaded,
							1,
							"slice.len"
						);
					}
					return nullptr;
				}
				return sequence.length;
			}

			Type ResolveStatementType(const Stmt& statement) const
			{
				const auto found = m_semantics.statement_types.find(&statement);
				return found == m_semantics.statement_types.end() ? Type::Error() : found->second;
			}

			void PushScope(SourceSpan span = {}, LLVMMetadataRef explicit_di_scope = nullptr)
			{
				LLVMMetadataRef di_scope = explicit_di_scope;
				if (!di_scope && m_di_builder)
				{
					LLVMMetadataRef parent = CurrentDIScope();
					if (parent)
					{
						const unsigned line =
							span.begin.line > 0 ? static_cast<unsigned>(span.begin.line)
							                    : m_current_function_line;
						const unsigned col =
							span.begin.column > 0 ? static_cast<unsigned>(span.begin.column) : 1u;
						di_scope = LLVM().LLVMDIBuilderCreateLexicalBlock(
							m_di_builder.get(),
							parent,
							m_di_file,
							line,
							col
						);
					}
				}
				m_scopes.push_back(Scope{span, {}, {}, di_scope});
			}
			void PopScope()
			{
				if (m_scopes.empty())
					return;
				std::vector<Cleanup> pending;
				if (!IsTerminated(m_builder.get()))
				{
					const auto& cleanups = m_scopes.back().cleanups;
					pending.assign(cleanups.rbegin(), cleanups.rend());
				}
				m_scopes.back().cleanups.clear();
				for (const Cleanup& cleanup: pending)
					EmitCleanup(cleanup);
				const SourceSpan popped_span = m_scopes.back().span;
				m_scopes.pop_back();
				if (m_di_builder && !m_scopes.empty())
					SetDebugLocation(popped_span);
			}

			Local* LookupLocalMut(const std::string& name, const void* symbol = nullptr)
			{
				if (symbol != nullptr)
				{
					for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
					{
						const auto found = scope->locals.find(name);
						if (found != scope->locals.end() && found->second.symbol == symbol)
							return &found->second;
					}
					return nullptr;
				}
				for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
				{
					const auto found = scope->locals.find(name);
					if (found != scope->locals.end())
						return &found->second;
				}
				return nullptr;
			}

			const Local* LookupLocalBySymbol(const void* symbol) const
			{
				if (!symbol)
					return nullptr;
				for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
					for (const auto& [k, v]: scope->locals)
						if (v.symbol == symbol)
							return &v;
				return nullptr;
			}

			const Local* LookupLocal(const std::string& name, const void* symbol = nullptr) const
			{
				if (symbol != nullptr)
				{
					for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
					{
						const auto found = scope->locals.find(name);
						if (found != scope->locals.end() && found->second.symbol == symbol)
							return &found->second;
					}
					return nullptr;
				}
				for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
				{
					const auto found = scope->locals.find(name);
					if (found != scope->locals.end())
						return &found->second;
				}
				return nullptr;
			}

			void AddError(
				const SourceSpan&  span,
				const std::string& message,
				const std::string& detail = {}
			)
			{
				m_diagnostics.push_back(
					Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::CodeGenerator,
						span,
						message,
						detail,
					}
				);
			}

			const Module&                                      m_ast;
			const SemanticModel&                               m_semantics;
			LLVMCodegenOptions                                 m_options;
			ContextPtr                                         m_context;
			ModulePtr                                          m_module;
			BuilderPtr                                         m_builder;
			DIBuilderPtr                                       m_di_builder;
			LLVMMetadataRef                                    m_di_file               = nullptr;
			LLVMMetadataRef                                    m_di_compile_unit       = nullptr;
			LLVMMetadataRef                                    m_current_subprogram    = nullptr;
			unsigned                                           m_current_function_line = 1;
			std::unordered_map<std::string, LLVMMetadataRef>   m_di_types;
			TargetMachinePtr                                   m_target_machine;
			TargetDataPtr                                      m_target_data;
			std::string                                        m_triple;
			std::string                                        m_target_name;
			std::string                                        m_resolved_cpu;
			std::string                                        m_resolved_features;
			std::vector<Diagnostic>                            m_diagnostics;
			std::unordered_map<std::string, LLVMValueRef>        m_globals;
			std::unordered_set<std::string>                      m_const_globals;
			std::unordered_map<std::string, LLVMValueRef>        m_global_initializers;
			std::unordered_map<std::string, std::uint64_t>       m_global_int_values;
			std::unordered_map<std::string, ConstArrayRangeInfo> m_const_array_info;
			std::unordered_map<std::string, LLVMTypeRef>       m_struct_types;
			std::unordered_map<std::string, LLVMTypeRef>       m_union_types;
			std::unordered_map<std::string, LLVMValueRef>      m_functions;
			std::unordered_map<std::string, LLVMTypeRef>       m_function_types;
			std::unordered_map<std::string, LLVMTypeRef>       m_declared_extern_types;
			std::vector<Scope>                                 m_scopes;
			std::unordered_set<const void*>                    m_local_var_symbols;
			std::unordered_set<const void*>                    m_escaped_local_symbols;
			std::unordered_set<const void*>                    m_mutated_local_symbols;
			struct IndexCursorInfo
			{
				const void* slice_sym        = nullptr;
				bool        is_const_derived = false;
			};

			std::unordered_set<const void*>                    m_tail_slice_vars;
			std::unordered_map<const void*, IndexCursorInfo>   m_index_cursor_vars;
			std::unordered_map<const Expr*, const void*>       m_index_cursor_ptr_cmps;
			std::unordered_set<std::string>                    m_fn_writes_mutable_global;
			std::vector<BranchTarget>                          m_break_targets;
			std::vector<BranchTarget>                          m_continue_targets;
			std::unordered_map<std::string, LLVMBasicBlockRef> m_label_blocks;
			std::unordered_map<std::string, std::size_t>       m_label_offsets;
			std::uint32_t                                      m_wrapping_depth              = 0;
			bool                                               m_current_function_has_unsafe = false;
			const FunctionSymbol*                              m_current_symbol   = nullptr;
			LLVMValueRef                                       m_current_function = nullptr;
			LLVMValueRef                                       m_current_sret     = nullptr;
			LLVMBasicBlockRef                                  m_entry_block      = nullptr;
			LLVMValueRef                                       m_host_write       = nullptr;
			LLVMTypeRef                                        m_host_write_type  = nullptr;
			LLVMValueRef                                       m_newline          = nullptr;
			LLVMValueRef                                       m_calloc           = nullptr;
			LLVMTypeRef                                        m_calloc_type      = nullptr;
			LLVMValueRef                                       m_free             = nullptr;
			LLVMTypeRef                                        m_free_type        = nullptr;
			LLVMValueRef                                       m_abort            = nullptr;
			LLVMTypeRef                                        m_abort_type       = nullptr;
			std::uint64_t                                      m_string_counter   = 0;
		};
	}  // namespace

	CanonicalTargetTriple ParseCanonicalTargetTriple(
		std::string_view raw_triple,
		bool             allow_abi_tag
	)
	{
		CanonicalTargetTriple out;
		if (raw_triple.empty())
			return out;

		std::string_view  base = raw_triple;
		const std::size_t semi = raw_triple.find(';');
		if (semi != std::string_view::npos)
		{
			if (!allow_abi_tag || raw_triple.compare(semi, 5, ";abi=") != 0)
			{
				out.has_delimiter = true;
				return out;
			}
			base        = raw_triple.substr(0, semi);
			out.abi_tag = std::string(raw_triple.substr(semi + 5));
			if (out.abi_tag.find(';') != std::string::npos)
			{
				out.has_delimiter = true;
				return out;
			}
		}

		for (char ch: base)
		{
			if (ch >= 'A' && ch <= 'Z')
			{
				out.has_uppercase = true;
				return out;
			}
		}

		std::vector<std::string_view> parts;
		{
			std::size_t pos = 0;
			while (pos <= base.size())
			{
				const std::size_t dash = base.find('-', pos);
				parts.push_back(
					dash == std::string_view::npos ? base.substr(pos) : base.substr(pos, dash - pos)
				);
				if (dash == std::string_view::npos)
					break;
				pos = dash + 1;
			}
		}
		if (parts.empty() || parts.size() > 5u)
			return out;
		for (std::string_view seg: parts)
			if (seg.empty())
				return out;

		std::string_view arch = parts[0];
		if (arch == "amd64")
			arch = "x86_64";
		else if (arch == "arm64" || arch == "arm64e")
			arch = "aarch64";
		out.arch.assign(arch);

		const bool supported_arch = (out.arch == "x86_64" || out.arch == "x86_64h"
		                             || out.arch == "aarch64" || out.arch == "aarch64_be"
		                             || out.arch == "riscv64" || out.arch == "wasm64");

		auto parse_known_os = [](std::string_view p) -> std::string_view
		{
			if (p == "emscripten")
				return "emscripten";
			if (MatchesPrefixWithOptionalVersion(p, "linux"))
				return "linux";
			if (MatchesPrefixWithOptionalVersion(p, "windows")
			    || MatchesPrefixWithOptionalVersion(p, "win32")
			    || MatchesPrefixWithOptionalVersion(p, "mingw") || p == "mingw32"
			    || MatchesPrefixWithOptionalVersion(p, "cygwin"))
				return "windows";
			if (MatchesPrefixWithOptionalVersion(p, "darwin")
			    || MatchesPrefixWithOptionalVersion(p, "macos")
			    || MatchesPrefixWithOptionalVersion(p, "macosx"))
				return "darwin";
			if (MatchesPrefixWithOptionalVersion(p, "ios"))
				return "ios";
			if (MatchesPrefixWithOptionalVersion(p, "tvos"))
				return "tvos";
			if (MatchesPrefixWithOptionalVersion(p, "watchos"))
				return "watchos";
			if (MatchesPrefixWithOptionalVersion(p, "xros")
			    || MatchesPrefixWithOptionalVersion(p, "visionos"))
				return "xros";
			if (MatchesPrefixWithOptionalVersion(p, "freebsd"))
				return "freebsd";
			if (MatchesPrefixWithOptionalVersion(p, "netbsd"))
				return "netbsd";
			if (MatchesPrefixWithOptionalVersion(p, "openbsd"))
				return "openbsd";
			if (MatchesPrefixWithOptionalVersion(p, "dragonfly"))
				return "dragonfly";
			if (MatchesPrefixWithOptionalVersion(p, "fuchsia"))
				return "fuchsia";
			if (MatchesPrefixWithOptionalVersion(p, "rtems"))
				return "rtems";
			if (MatchesPrefixWithOptionalVersion(p, "haiku"))
				return "haiku";
			if (MatchesPrefixWithOptionalVersion(p, "hurd"))
				return "hurd";
			if (MatchesPrefixWithOptionalVersion(p, "solaris"))
				return "solaris";
			if (MatchesPrefixWithOptionalVersion(p, "uefi"))
				return "uefi";
			if (MatchesPrefixWithOptionalVersion(p, "vxworks"))
				return "vxworks";
			if (MatchesPrefixWithOptionalVersion(p, "nacl"))
				return "nacl";
			return {};
		};
		auto is_known_vendor = [](std::string_view p) -> bool
		{
			return InSortedTable(kAllowedVendors, p);
		};
		auto apply_os_token = [&](std::string_view tok, std::string_view canon_os)
		{
			out.os.assign(canon_os);
			if (MatchesPrefixWithOptionalVersion(tok, "cygwin"))
				out.abi = "cygnus";
			else if (tok == "mingw32" || MatchesPrefixWithOptionalVersion(tok, "mingw"))
				out.abi = "gnu";
		};

		// Strictly positional `ARCH[-VENDOR]-OS[-ENV]` decomposition with positive
		// allowlists for vendor, OS, environment, and object format so LLVM normalization
		// can never relocate an environment/format token into an unintended ABI or format.
		std::size_t env_start        = parts.size();
		bool        explicit_none_os = false;
		if (parts.size() == 1u)
		{
			out.os = "none";
		}
		else if (parts.size() == 2u)
		{
			const std::string_view os1 = parse_known_os(parts[1]);
			if (!os1.empty())
			{
				apply_os_token(parts[1], os1);
				env_start = 2u;
			}
			else if (parts[1] == "none" || parts[1] == "unknown")
			{
				out.os           = "none";
				explicit_none_os = (parts[1] == "none");
				env_start        = 2u;
			}
			else if (parts[1] == "elf")
			{
				out.os    = "none";
				env_start = 1u;
			}
			else
			{
				return out;
			}
		}
		else
		{
			const std::string_view os1 = parse_known_os(parts[1]);
			const std::string_view os2 = parse_known_os(parts[2]);
			if (!os1.empty())
			{
				// Vendor-omitted triple (`x86_64-linux-gnu`, `x86_64-windows-msvc`).
				// Reject ambiguous double-OS triples (`x86_64-linux-windows-gnu-elf`).
				if (!os2.empty())
					return out;
				apply_os_token(parts[1], os1);
				env_start = 2u;
			}
			else if (parts[1] == "none" && os2.empty() && parts[2] != "none"
			         && parts[2] != "unknown")
			{
				// Vendor-omitted bare-metal spelling (`aarch64-none-elf`,
				// `x86_64-none-gnu-elf`, `riscv64-none-gnu-elf`), normalized identically
				// to `ARCH-unknown-none-...`.
				out.os           = "none";
				explicit_none_os = true;
				env_start        = 2u;
			}
			else
			{
				// Standard `ARCH-VENDOR-OS[-ENV...]`: vendor MUST be positively allowlisted.
				if (!is_known_vendor(parts[1]))
					return out;

				if (!os2.empty())
				{
					apply_os_token(parts[2], os2);
					env_start = 3u;
				}
				else if (parts[2] == "none")
				{
					out.os           = "none";
					explicit_none_os = true;
					env_start        = 3u;
				}
				else if (parts[2] == "unknown")
				{
					out.os    = "none";
					env_start = 3u;
				}
				else if (parts[2] == "elf" || parts[2] == "eabi" || parts[2] == "eabihf")
				{
					out.os    = "none";
					env_start = 2u;
				}
				else if (parts[2] == "gnu")
				{
					out.os    = "gnu";
					out.abi   = "gnu";
					env_start = 3u;
				}
				else
				{
					return out;
				}
			}
		}

		if (out.os == "nacl")
			out.narrow_pointer_env = true;

		for (std::size_t i = env_start; i < parts.size(); ++i)
		{
			const std::string_view p = parts[i];
			if (p == "gnux32" || p == "x32" || p.find("x32") != std::string_view::npos
			    || p.find("ilp32") != std::string_view::npos
			    || p.find("abin32") != std::string_view::npos || p == "n32"
			    || MatchesPrefixWithOptionalVersion(p, "nacl"))
			{
				out.narrow_pointer_env = true;
				return out;
			}

			// Unsupported object formats (check `xcoff` before `coff`).
			if (EndsWith(p, "xcoff") || EndsWith(p, "spirv")
			    || EndsWith(p, "goff") || EndsWith(p, "dxcontainer")
			    || (EndsWith(p, "wasm") && !(out.arch == "wasm64" && p == "wasm")))
			{
				out.unsupported_format = true;
				out.format.assign(p);
				return out;
			}

			// Standalone object format token.
			if (p == "elf" || p == "coff" || p == "macho"
			    || (out.arch == "wasm64" && p == "wasm"))
			{
				if (!out.format.empty() && out.format != p)
					return out;
				out.format.assign(p);
				continue;
			}

			// Explicit Windows fused `msvcelf` spelling (`x86_64-pc-windows-msvcelf`).
			if (out.os == "windows" && p == "msvcelf")
			{
				if (!out.format.empty() && out.format != "elf")
					return out;
				out.abi    = "msvc";
				out.format = "elf";
				continue;
			}

			// Reject any other fused object-format suffix (e.g. `mingw32coff`, `gnumacho`).
			if (EndsWith(p, "coff") || EndsWith(p, "macho") || EndsWith(p, "elf"))
			{
				out.unsupported_format = true;
				out.format.assign(p);
				return out;
			}

			// Positive per-OS environment allowlist; any unrecognized or contradictory
			// environment token (including duplicate conflicting ABIs such as
			// `linux-gnu-musl` or `windows-gnu-msvc`) fails closed.
			auto set_abi_checked = [&](std::string_view new_abi) -> bool
			{
				if (!out.abi.empty() && out.abi != new_abi)
					return false;
				out.abi.assign(new_abi);
				return true;
			};
			if (out.os == "linux")
			{
				if (p == "gnu")
				{
					if (!set_abi_checked("gnu"))
						return out;
				}
				else if (p == "musl")
				{
					if (!set_abi_checked("musl"))
						return out;
				}
				else if (MatchesPrefixWithOptionalVersion(p, "android"))
				{
					if (!set_abi_checked("android"))
						return out;
				}
				else
					return out;
			}
			else if (out.os == "windows")
			{
				if (MatchesPrefixWithOptionalVersion(p, "msvc"))
				{
					if (!set_abi_checked("msvc"))
						return out;
				}
				else if (p == "gnu")
				{
					if (!set_abi_checked("gnu"))
						return out;
				}
				else if (p == "cygnus")
				{
					if (!set_abi_checked("cygnus"))
						return out;
				}
				else if (p == "itanium")
				{
					if (!set_abi_checked("itanium"))
						return out;
				}
				else
					return out;
			}
			else if (out.os == "none")
			{
				if (p == "gnu")
				{
					if (!set_abi_checked("gnu"))
						return out;
				}
				else if (p == "eabi")
				{
					if (!set_abi_checked("eabi"))
						return out;
				}
				else if (p == "eabihf")
				{
					if (!set_abi_checked("eabihf"))
						return out;
				}
				else if (!explicit_none_os && p == "cygnus")
				{
					if (!set_abi_checked("cygnus"))
						return out;
				}
				else if (!explicit_none_os && MatchesPrefixWithOptionalVersion(p, "cygwin"))
				{
					// Matches LLVM's normalization of `ARCH-VENDOR-unknown-cygwin[-elf]`
					// to `ARCH-VENDOR-windows-cygnus[-elf]`. Explicit `none` OS refuses
					// `cygwin`/`mingw*` so calling conventions are never silently flipped.
					if (!set_abi_checked("cygnus"))
						return out;
					out.os = "windows";
				}
				else
				{
					return out;
				}
			}
			else if (out.os == "darwin" || out.os == "ios" || out.os == "tvos"
			         || out.os == "watchos" || out.os == "xros")
			{
				if (p == "simulator")
				{
					if (!set_abi_checked("simulator"))
						return out;
				}
				else if (p == "macabi")
				{
					if (!set_abi_checked("macabi"))
						return out;
				}
				else
					return out;
			}
			else if (out.os == "hurd")
			{
				if (p == "gnu")
				{
					if (!set_abi_checked("gnu"))
						return out;
				}
				else
					return out;
			}
			else if (out.os == "freebsd" || out.os == "netbsd" || out.os == "openbsd"
			         || out.os == "dragonfly" || out.os == "fuchsia" || out.os == "rtems"
			         || out.os == "haiku" || out.os == "solaris" || out.os == "vxworks")
			{
				if (p == "gnu")
				{
					if (!set_abi_checked("gnu"))
						return out;
				}
				else if (p == "eabi")
				{
					if (!set_abi_checked("eabi"))
						return out;
				}
				else if (p == "eabihf")
				{
					if (!set_abi_checked("eabihf"))
						return out;
				}
				else
					return out;
			}
			else
			{
				// `os == "gnu"` or `os == "uefi"` accept only optional format tokens above.
				return out;
			}
		}

		// LLVM normalizes `riscv64-unknown-gnu` to `riscv64-unknown-unknown-gnu`, where OS
		// slot is `"unknown"` (NOT explicit `"none"`) and env is `"gnu"`. Preserve OS=`"gnu"`
		// there while keeping explicit `*-none-gnu-elf` bare-metal (`os == "none"`).
		if (!explicit_none_os && out.os == "none" && out.abi == "gnu" && parts.size() >= 4u
		    && parts[2] == "unknown" && parts[3] == "gnu")
		{
			out.os = "gnu";
		}

		if (out.format.empty())
		{
			if (out.arch == "wasm64")
				out.format = "wasm";
			else if (out.arch == "riscv64" || out.arch == "aarch64_be")
				out.format = "elf";
			else if (out.os == "darwin" || out.os == "ios" || out.os == "tvos"
			         || out.os == "watchos" || out.os == "xros")
				out.format = "macho";
			else if (out.os == "windows" || out.os == "uefi")
				out.format = "coff";
			else
				out.format = "elf";
		}

		// Enforce exact LLVM backend `(arch, os, format)` support so unsupported combos
		// (e.g. `riscv64-*-macho`, `riscv64-*-uefi`, `x86_64-unknown-uefi-elf`,
		// `x86_64-unknown-linux-coff`, `x86_64-unknown-linux-macho`) fail closed before
		// proving or LLVM MC setup.
		if (out.arch == "wasm64")
		{
			if (out.format != "wasm"
			    || (out.os != "emscripten" && out.os != "none"))
			{
				out.unsupported_format = true;
				return out;
			}
			if (!out.abi.empty())
				return out;
		}
		if (out.os == "emscripten" && out.arch != "wasm64")
		{
			if (supported_arch)
				out.unsupported_format = true;
			return out;
		}
		if ((out.arch == "riscv64" || out.arch == "aarch64_be")
		    && (out.format != "elf" || out.os == "uefi"))
		{
			out.unsupported_format = true;
			return out;
		}
		if (out.os == "uefi" && out.format != "coff")
		{
			out.unsupported_format = true;
			return out;
		}
		if (out.format == "coff" && out.os != "windows" && out.os != "uefi")
		{
			out.unsupported_format = true;
			return out;
		}
		if (out.format == "macho" && out.os != "darwin" && out.os != "ios" && out.os != "tvos"
		    && out.os != "watchos" && out.os != "xros" && out.os != "windows"
		    && out.os != "none")
		{
			out.unsupported_format = true;
			return out;
		}

		out.valid = supported_arch && !out.narrow_pointer_env && !out.unsupported_format;
		return out;
	}

	bool ValidateTargetCpuAndFeaturesEarly(
		std::string_view         triple,
		std::string_view         cpu,
		std::string_view         features,
		bool                     emit_feature_warnings,
		std::vector<Diagnostic>& diagnostics
	)
	{
		std::string              sanitized_cpu;
		std::string              sanitized_features;
		std::string              val_error;
		std::vector<std::string> val_warnings;
		if (!ValidateAndSanitizeUserCpuAndFeatures(
				triple,
				cpu,
				features,
				0u,
				sanitized_cpu,
				sanitized_features,
				val_error,
				val_warnings
			))
		{
			diagnostics.push_back(Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Driver,
				SourceSpan{},
				std::move(val_error),
				{},
			});
			return false;
		}
		if (emit_feature_warnings)
		{
			for (std::string& w: val_warnings)
			{
				diagnostics.push_back(Diagnostic{
					DiagnosticSeverity::Warning,
					DiagnosticPhase::CodeGenerator,
					SourceSpan{},
					std::move(w),
					{},
				});
			}
		}
		return true;
	}

	namespace
	{
		bool TypeContainsFloat128(
			const Type&                      type,
			const SemanticModel&             semantics,
			std::unordered_set<std::string>& visited
		)
		{
			switch (type.kind)
			{
				case Type::Kind::Float: return type.bit_width == 128;
				case Type::Kind::Array:
				case Type::Kind::Slice:
				case Type::Kind::DynamicArray:
				case Type::Kind::Pointer:
				case Type::Kind::Vector:
					return type.element
					    && TypeContainsFloat128(*type.element, semantics, visited);
				case Type::Kind::Struct:
					if (!visited.insert("S:" + type.name).second)
						return false;
					if (const auto it = semantics.structs.find(type.name);
					    it != semantics.structs.end())
					{
						for (const auto& f: it->second.fields)
							if (TypeContainsFloat128(f.type, semantics, visited))
								return true;
					}
					return false;
				case Type::Kind::Union:
					if (!visited.insert("U:" + type.name).second)
						return false;
					if (const auto it = semantics.unions.find(type.name);
					    it != semantics.unions.end())
					{
						for (const auto& v: it->second.variants)
							if (TypeContainsFloat128(v.type, semantics, visited))
								return true;
					}
					return false;
				default: return false;
			}
		}
	}  // namespace

	bool ValidateSemanticModelForTarget(
		const SemanticModel&     semantics,
		std::string_view         triple,
		std::vector<Diagnostic>& diagnostics
	)
	{
		if (triple.empty())
			return true;
		const CanonicalTargetTriple parsed = ParseCanonicalTargetTriple(triple, true);
		if (!(parsed.valid && parsed.arch == "wasm64" && parsed.os == "emscripten"))
			return true;

		// Emscripten wasm64 DataLayout sets `f128:64` (8-byte alignment), whereas
		// Rhenium's semantic aggregate layout models `float128` as 16-byte aligned.
		// Fail closed across every semantic type table (locals, structs, unions,
		// aliases, globals, function signatures, and expressions).
		std::unordered_set<std::string> visited;
		auto                            has_f128 = [&](const Type& ty) -> bool
		{
			visited.clear();
			return TypeContainsFloat128(ty, semantics, visited);
		};
		auto reject = [&]() -> bool
		{
			diagnostics.push_back(Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::CodeGenerator,
				SourceSpan{},
				"`float128` is not yet supported on `" + std::string(triple) + "`",
				"Emscripten wasm64 uses 8-byte `f128` ABI alignment (`f128:64`)",
			});
			return false;
		};

		for (const auto& [name, sym]: semantics.structs)
			for (const auto& f: sym.fields)
				if (has_f128(f.type))
					return reject();
		for (const auto& [name, sym]: semantics.unions)
			for (const auto& v: sym.variants)
				if (has_f128(v.type))
					return reject();
		for (const auto& [name, sym]: semantics.type_aliases)
			if (has_f128(sym.base_type) || has_f128(sym.resolved_type))
				return reject();
		for (const auto& [name, sym]: semantics.globals)
			if (has_f128(sym.type))
				return reject();
		for (const auto& [name, sym]: semantics.functions)
		{
			if (has_f128(sym.return_type))
				return reject();
			for (const auto& p: sym.parameters)
				if (has_f128(p.type))
					return reject();
		}
		for (const auto& [stmt_ptr, ty]: semantics.statement_types)
			if (has_f128(ty))
				return reject();
		for (const auto& [expr_ptr, info]: semantics.expressions)
			if (has_f128(info.type))
				return reject();
		return true;
	}

	TargetProbeResult ProbeTargetConfig(
		std::string_view triple,
		std::string_view cpu,
		std::string_view features
	)
	{
		static std::mutex                                         cache_mutex;
		static std::unordered_map<std::string, TargetProbeResult> cache;

		const std::string key =
			std::string(triple) + '\x1f' + std::string(cpu) + '\x1f' + std::string(features);
		{
			std::lock_guard<std::mutex> lock(cache_mutex);
			if (const auto it = cache.find(key); it != cache.end())
				return it->second;
		}

		TargetProbeResult res;
		CanonicalTargetTriple pre;
		if (!triple.empty())
		{
			pre = ParseCanonicalTargetTriple(triple, false);
			if (pre.has_delimiter)
			{
				res.error = "target triple `" + std::string(triple)
				          + "` contains invalid metadata delimiter `;`";
				return res;
			}
			if (pre.unsupported_format)
			{
				res.error = "target `" + std::string(triple)
				          + "` uses an unsupported object format `" + pre.format + "`";
				return res;
			}
			if (!pre.valid)
			{
				res.error = "target `" + std::string(triple)
				          + "` does not use 64-bit pointers or is not a supported 64-bit target";
				return res;
			}
		}
		std::string load_err;
		if (!LLVM().EnsureLoaded(load_err))
			return res;
		res.llvm_available = true;
		LLVM().InitializeTargets();

		res.normalized_triple = NormalizeWithLLVM(triple);
		if (!res.normalized_triple.empty())
		{
			const CanonicalTargetTriple post =
				ParseCanonicalTargetTriple(res.normalized_triple, false);
			if (!post.valid
			    || (!triple.empty() && !NormalizedTripleMatchesCanonical(pre, post)))
			{
				res.error = "normalized target `" + res.normalized_triple
				          + "` is not a supported 64-bit target";
				std::lock_guard<std::mutex> lock(cache_mutex);
				cache.emplace(key, res);
				return res;
			}
		}

		unsigned llvm_major = 0;
		unsigned llvm_minor = 0;
		unsigned llvm_patch = 0;
		LLVM().LLVMGetVersion(&llvm_major, &llvm_minor, &llvm_patch);

		std::string              sanitized_cpu;
		std::string              sanitized_features;
		std::string              val_error;
		std::vector<std::string> val_warnings;
		if (!ValidateAndSanitizeUserCpuAndFeatures(
				res.normalized_triple,
				cpu,
				features,
				llvm_major,
				sanitized_cpu,
				sanitized_features,
				val_error,
				val_warnings
			))
		{
			res.error = std::move(val_error);
			std::lock_guard<std::mutex> lock(cache_mutex);
			cache.emplace(key, res);
			return res;
		}

		const bool implicit_default_cpu = cpu.empty() || cpu == "generic";
		ResolveTargetCpuAndFeatures(
			res.normalized_triple,
			triple.empty(),
			implicit_default_cpu,
			features.empty(),
			sanitized_cpu,
			sanitized_features,
			res.resolved_cpu,
			res.resolved_features
		);

		LLVMTargetRef target = nullptr;
		char*         err    = nullptr;
		if (LLVM().LLVMGetTargetFromTriple(res.normalized_triple.c_str(), &target, &err) != 0)
		{
			if (err)
				LLVM().LLVMDisposeMessage(err);
			std::lock_guard<std::mutex> lock(cache_mutex);
			cache.emplace(key, res);
			return res;
		}
		res.target_supported = true;

		TargetMachinePtr tm(LLVM().LLVMCreateTargetMachine(
			target,
			res.normalized_triple.c_str(),
			res.resolved_cpu.c_str(),
			res.resolved_features.c_str(),
			LLVMCodeGenLevelDefault,
			IsWasm64Triple(res.normalized_triple) ? LLVMRelocStatic : LLVMRelocPIC,
			LLVMCodeModelDefault
		));
		if (tm)
		{
			TargetDataPtr td(LLVM().LLVMCreateTargetDataLayout(tm.get()));
			if (td)
			{
				res.pointer_size_bytes = LLVM().LLVMPointerSize(td.get());
				if (res.pointer_size_bytes == 8u)
				{
					ContextPtr ctx(LLVM().LLVMContextCreate());
					if (ctx)
					{
						LLVM().LLVMContextSetDiagnosticHandler(
							ctx.get(), &SilentDiagnosticHandler, nullptr
						);
						ModulePtr mod(LLVM().LLVMModuleCreateWithNameInContext(
							"rhenium.probe", ctx.get()
						));
						if (mod)
						{
							LLVM().LLVMSetTarget(mod.get(), res.normalized_triple.c_str());
							if (char* dl = LLVM().LLVMCopyStringRepOfTargetData(td.get()))
							{
								LLVM().LLVMSetDataLayout(mod.get(), dl);
								LLVM().LLVMDisposeMessage(dl);
							}
							LLVMMemoryBufferRef buf      = nullptr;
							char*               emit_err = nullptr;
							if (LLVM().LLVMTargetMachineEmitToMemoryBuffer(
									tm.get(), mod.get(), LLVMObjectFile, &emit_err, &buf
								)
							        == 0
							    && buf != nullptr)
							{
								const auto* data = reinterpret_cast<const std::uint8_t*>(
									LLVM().LLVMGetBufferStart(buf)
								);
								const std::size_t sz = LLVM().LLVMGetBufferSize(buf);
								InspectObjectBytesFormatAndAbi(
									data, sz, res.normalized_triple, res.object_format, res.target_abi
								);
								LLVM().LLVMDisposeMemoryBuffer(buf);
							}
							if (emit_err)
							{
								LLVM().LLVMDisposeMessage(emit_err);
								emit_err = nullptr;
							}

							// For x86-64 and AArch64, probe LLVM's actual emitted calling
							// convention for `i64(i64, i64)` and `double(double, double)` so
							// Win64 vs SysV64 and feature-dependent FP ABIs (`+soft-float`,
							// `-sse,-x87`, `-fp-armv8`, UEFI) are captured authoritatively.
							if (!res.target_abi.empty()
							    && (IsX86Triple(res.normalized_triple)
							        || IsAArch64Triple(res.normalized_triple)))
							{
								auto add_second_arg_fn = [&](const char* name, LLVMTypeRef ty)
								{
									LLVMTypeRef params[2] = {ty, ty};
									LLVMTypeRef fty       = LLVM().LLVMFunctionType(ty, params, 2, 0);
									LLVMValueRef fn = LLVM().LLVMAddFunction(mod.get(), name, fty);
									LLVMBasicBlockRef bb =
										LLVM().LLVMAppendBasicBlockInContext(ctx.get(), fn, "e");
									BuilderPtr b(LLVM().LLVMCreateBuilderInContext(ctx.get()));
									LLVM().LLVMPositionBuilderAtEnd(b.get(), bb);
									LLVM().LLVMBuildRet(b.get(), LLVM().LLVMGetParam(fn, 1));
								};
								add_second_arg_fn(
									"__rhenium_abi_probe_i64",
									LLVM().LLVMInt64TypeInContext(ctx.get())
								);
								add_second_arg_fn(
									"__rhenium_abi_probe_f32",
									LLVM().LLVMFloatTypeInContext(ctx.get())
								);
								add_second_arg_fn(
									"__rhenium_abi_probe_f64",
									LLVM().LLVMDoubleTypeInContext(ctx.get())
								);
								LLVMMemoryBufferRef asm_buf = nullptr;
								char*               asm_err = nullptr;
								if (LLVM().LLVMTargetMachineEmitToMemoryBuffer(
										tm.get(), mod.get(), LLVMAssemblyFile, &asm_err, &asm_buf
									)
								        == 0
								    && asm_buf != nullptr)
								{
									const std::string_view asm_text(
										LLVM().LLVMGetBufferStart(asm_buf),
										LLVM().LLVMGetBufferSize(asm_buf)
									);
									auto extract_fn_body = [&](std::string_view sym) -> std::string
									{
										std::string body;
										bool        in_fn = false;
										std::size_t pos   = 0;
										while (pos <= asm_text.size())
										{
											const std::size_t nl = asm_text.find('\n', pos);
											std::string_view  line =
												nl == std::string_view::npos
													? asm_text.substr(pos)
													: asm_text.substr(pos, nl - pos);
											while (!line.empty()
											       && (line.front() == ' ' || line.front() == '\t'))
												line.remove_prefix(1);
											while (!line.empty()
											       && (line.back() == '\r' || line.back() == ' '
											           || line.back() == '\t'))
												line.remove_suffix(1);
											if (!in_fn)
											{
												if ((line.size() == sym.size() + 1u
												     && line.rfind(sym, 0) == 0 && line.back() == ':')
												    || (line.size() == sym.size() + 2u
												        && line.front() == '_'
												        && line.substr(1, sym.size()) == sym
												        && line.back() == ':'))
												{
													in_fn = true;
												}
											}
											else if (!line.empty() && line.front() != '.'
											         && line.front() != '#' && line.front() != ';'
											         && line.rfind("//", 0) != 0)
											{
												if (line.back() == ':')
													break;
												const std::size_t c1  = line.find('#');
												const std::size_t c2  = line.find("//");
												const std::size_t cut = std::min(c1, c2);
												std::string_view  insn =
													cut == std::string_view::npos
														? line
														: line.substr(0, cut);
												body.append(insn.data(), insn.size());
												body.push_back('\n');
												if (insn.rfind("ret", 0) == 0)
													break;
											}
											if (nl == std::string_view::npos)
												break;
											pos = nl + 1;
										}
										return body;
									};
									auto has_reg_token =
										[](std::string_view body, std::string_view reg) -> bool
									{
										auto is_id = [](char c)
										{
											return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
											    || (c >= '0' && c <= '9') || c == '_';
										};
										std::size_t p = 0;
										while ((p = body.find(reg, p)) != std::string_view::npos)
										{
											const bool left_ok =
												p == 0 || !is_id(body[p - 1]);
											const std::size_t end = p + reg.size();
											const bool right_ok =
												end == body.size() || !is_id(body[end]);
											if (left_ok && right_ok)
												return true;
											p += reg.size();
										}
										return false;
									};
									const std::string i64_body =
										extract_fn_body("__rhenium_abi_probe_i64");
									const std::string f32_body =
										extract_fn_body("__rhenium_abi_probe_f32");
									const std::string f64_body =
										extract_fn_body("__rhenium_abi_probe_f64");
									if (IsX86Triple(res.normalized_triple))
									{
										std::string base = res.target_abi;
										if (has_reg_token(i64_body, "rdx"))
											base = "win64";
										else if (has_reg_token(i64_body, "rsi"))
											base = "sysv64";
										const bool f32_xmm =
											f32_body.find("xmm") != std::string::npos;
										const bool f64_xmm =
											f64_body.find("xmm") != std::string::npos;
										if (f32_xmm && f64_xmm)
											res.target_abi = base;
										else if (!f32_xmm && !f64_xmm)
											res.target_abi = base + "-softfloat";
										else if (f32_xmm && !f64_xmm)
											res.target_abi = base + "-sse1only";
										else
											res.target_abi = base + "-f64only";
									}
									else if (IsAArch64Triple(res.normalized_triple))
									{
										// Apple Silicon (e.g. `apple-m1` on LLVM 21) lowers 32-bit
										// float moves to `fmov d0, d1` to avoid partial-register
										// stalls, so check all FP/SIMD register classes uniformly.
										auto has_arm_fp_reg = [&](std::string_view body) -> bool
										{
											return has_reg_token(body, "s0")
											    || has_reg_token(body, "s1")
											    || has_reg_token(body, "d0")
											    || has_reg_token(body, "d1")
											    || has_reg_token(body, "v0")
											    || has_reg_token(body, "v1")
											    || has_reg_token(body, "q0")
											    || has_reg_token(body, "q1");
										};
										const bool f32_fp = has_arm_fp_reg(f32_body);
										const bool f64_fp = has_arm_fp_reg(f64_body);
										if (!f32_fp && !f64_fp)
											res.target_abi += "-nofp";
										else if (!f32_fp || !f64_fp)
											res.target_abi += "-partialfp";
									}
									LLVM().LLVMDisposeMemoryBuffer(asm_buf);
								}
								if (asm_err)
									LLVM().LLVMDisposeMessage(asm_err);
							}
						}
					}
				}
			}
		}

		{
			std::lock_guard<std::mutex> lock(cache_mutex);
			cache.emplace(key, res);
		}
		return res;
	}

	void TryInstallLLVMFatalJsonErrorHandler(int output_fd)
	{
		g_fatal_json_fd = output_fd;
		LLVM().RegisterFatalErrorHandler(&JsonLLVMFatalHandler);
	}

	void ResetLLVMFatalJsonErrorHandler()
	{
		LLVM().ClearFatalErrorHandler();
		g_fatal_json_fd = -1;
	}

	LLVMCodegenResult LLVMCodeGenerator::Generate(
		const Module&                     module,
		const SemanticModel&              semantics,
		const LLVMCodegenOptions&         options,
		const std::optional<std::string>& object_path
	)
	{
		std::string llvm_error;
		if (!LLVM().EnsureLoaded(llvm_error))
		{
			LLVMCodegenResult result;
			result.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::CodeGenerator,
					SourceSpan{},
					"failed to load LLVM",
					std::move(llvm_error),
				}
			);
			return result;
		}
		return Backend(module, semantics, options).Run(object_path);
	}

	const char* OptLevelFlagName(OptLevel level)
	{
		switch (level)
		{
			case OptLevel::O0: return "-O0";
			case OptLevel::O1: return "-O1";
			case OptLevel::O2: return "-O2";
			case OptLevel::O3: return "-O3";
			case OptLevel::Os: return "-Os";
			case OptLevel::Oz: return "-Oz";
		}
		return "-O2";
	}

	namespace
	{
		bool IsLLVMIdentChar(char ch)
		{
			const unsigned char c = static_cast<unsigned char>(ch);
			return std::isalnum(c) != 0 || ch == '_' || ch == '.' || ch == '$' || ch == '-';
		}

		bool ContainsWholeWordOutsideQuotes(std::string_view text, std::string_view word)
		{
			if (word.empty() || text.size() < word.size())
				return false;
			bool in_quotes = false;
			bool escaped   = false;
			for (std::size_t i = 0; i < text.size(); ++i)
			{
				const char ch = text[i];
				if (in_quotes)
				{
					if (escaped)
						escaped = false;
					else if (ch == '\\')
						escaped = true;
					else if (ch == '"')
						in_quotes = false;
					continue;
				}
				if (ch == '"')
				{
					in_quotes = true;
					continue;
				}
				if (i + word.size() <= text.size()
				    && text.compare(i, word.size(), word) == 0)
				{
					const bool left_ok =
						(i == 0) || (!IsLLVMIdentChar(text[i - 1]) && text[i - 1] != '%');
					const std::size_t end = i + word.size();
					const bool        right_ok =
						(end == text.size()) || !IsLLVMIdentChar(text[end]);
					if (left_ok && right_ok)
						return true;
				}
			}
			return false;
		}

		bool ContainsSubstringOutsideQuotes(std::string_view text, std::string_view needle)
		{
			if (needle.empty() || text.size() < needle.size())
				return false;
			bool in_quotes = false;
			bool escaped   = false;
			for (std::size_t i = 0; i < text.size(); ++i)
			{
				const char ch = text[i];
				if (in_quotes)
				{
					if (escaped)
						escaped = false;
					else if (ch == '\\')
						escaped = true;
					else if (ch == '"')
						in_quotes = false;
					continue;
				}
				if (ch == '"')
				{
					in_quotes = true;
					continue;
				}
				if (i + needle.size() <= text.size()
				    && text.compare(i, needle.size(), needle) == 0)
					return true;
			}
			return false;
		}

		std::string_view StripIRComment(std::string_view line)
		{
			bool in_quotes = false;
			bool escaped   = false;
			for (std::size_t i = 0; i < line.size(); ++i)
			{
				const char ch = line[i];
				if (in_quotes)
				{
					if (escaped)
						escaped = false;
					else if (ch == '\\')
						escaped = true;
					else if (ch == '"')
						in_quotes = false;
					continue;
				}
				if (ch == '"')
					in_quotes = true;
				else if (ch == ';')
					return line.substr(0, i);
			}
			return line;
		}

		int HexDigitValue(char ch)
		{
			if (ch >= '0' && ch <= '9')
				return ch - '0';
			if (ch >= 'a' && ch <= 'f')
				return 10 + (ch - 'a');
			if (ch >= 'A' && ch <= 'F')
				return 10 + (ch - 'A');
			return -1;
		}

		bool ParseLLVMSymbolAt(
			std::string_view text,
			std::size_t      at_pos,
			std::string&     name_out,
			std::size_t&     after_pos
		)
		{
			if (at_pos >= text.size() || text[at_pos] != '@')
				return false;
			std::size_t i = at_pos + 1;
			if (i >= text.size())
				return false;
			if (text[i] == '"')
			{
				++i;
				std::string decoded;
				while (i < text.size())
				{
					const char c = text[i];
					if (c == '\\')
					{
						if (i + 2 < text.size())
						{
							const int hi = HexDigitValue(text[i + 1]);
							const int lo = HexDigitValue(text[i + 2]);
							if (hi >= 0 && lo >= 0)
							{
								decoded.push_back(static_cast<char>((hi << 4) | lo));
								i += 3;
								continue;
							}
						}
						if (i + 1 < text.size())
						{
							decoded.push_back(text[i + 1]);
							i += 2;
							continue;
						}
						return false;
					}
					if (c == '"')
						break;
					decoded.push_back(c);
					++i;
				}
				if (i >= text.size())
					return false;
				name_out  = std::move(decoded);
				after_pos = i + 1;
				return true;
			}
			const std::size_t start = i;
			while (i < text.size() && IsLLVMIdentChar(text[i]))
				++i;
			if (i == start)
				return false;
			name_out.assign(text.substr(start, i - start));
			after_pos = i;
			return true;
		}

		// Finds an assignment separator ` = ` after a `%result` local operand without
		// matching ` = ` inside a quoted identifier such as `%"a = b" = add nuw ...`.
		std::size_t FindAssignmentEquals(std::string_view line, std::size_t pos)
		{
			if (pos >= line.size() || line[pos] != '%')
				return std::string_view::npos;
			std::size_t i = pos + 1;
			if (i < line.size() && line[i] == '"')
			{
				++i;
				bool esc = false;
				while (i < line.size())
				{
					const char c = line[i];
					if (esc)
						esc = false;
					else if (c == '\\')
						esc = true;
					else if (c == '"')
					{
						++i;
						break;
					}
					++i;
				}
			}
			else
			{
				while (i < line.size() && line[i] != ' ' && line[i] != '\t' && line[i] != '=')
					++i;
			}
			while (i < line.size() && (line[i] == ' ' || line[i] == '\t'))
				++i;
			if (i < line.size() && line[i] == '=')
				return i + 1;
			return std::string_view::npos;
		}

		bool ExtractFunctionHeader(
			std::string_view  line,
			std::string&      name_out,
			std::string_view& params_out
		)
		{
			bool in_quotes = false;
			bool escaped   = false;
			for (std::size_t i = 0; i < line.size(); ++i)
			{
				const char ch = line[i];
				if (in_quotes)
				{
					if (escaped)
						escaped = false;
					else if (ch == '\\')
						escaped = true;
					else if (ch == '"')
						in_quotes = false;
					continue;
				}
				if (ch == '"')
				{
					in_quotes = true;
					continue;
				}
				if (ch != '@')
					continue;
				std::string sym;
				std::size_t after = 0;
				if (!ParseLLVMSymbolAt(line, i, sym, after))
					continue;
				if (after >= line.size() || line[after] != '(')
					continue;
				int         depth = 0;
				bool        q     = false;
				bool        q_esc = false;
				std::size_t close = std::string_view::npos;
				for (std::size_t j = after; j < line.size(); ++j)
				{
					const char c = line[j];
					if (q)
					{
						if (q_esc)
							q_esc = false;
						else if (c == '\\')
							q_esc = true;
						else if (c == '"')
							q = false;
						continue;
					}
					if (c == '"')
						q = true;
					else if (c == '(')
						++depth;
					else if (c == ')')
					{
						--depth;
						if (depth == 0)
						{
							close = j;
							break;
						}
					}
				}
				if (close == std::string_view::npos)
					return false;
				name_out   = std::move(sym);
				params_out = line.substr(after + 1, close - (after + 1));
				return true;
			}
			return false;
		}

		std::size_t CountNoaliasParams(std::string_view params)
		{
			if (params.empty())
				return 0;
			std::size_t count = 0;
			std::size_t start = 0;
			int         paren = 0;
			int         brace = 0;
			int         angle = 0;
			int         brack = 0;
			bool        q     = false;
			bool        q_esc = false;
			auto        check = [&](std::string_view seg)
			{
				if (ContainsWholeWordOutsideQuotes(seg, "noalias"))
					++count;
			};
			for (std::size_t i = 0; i < params.size(); ++i)
			{
				const char c = params[i];
				if (q)
				{
					if (q_esc)
						q_esc = false;
					else if (c == '\\')
						q_esc = true;
					else if (c == '"')
						q = false;
					continue;
				}
				if (c == '"')
					q = true;
				else if (c == '(') ++paren;
				else if (c == ')') --paren;
				else if (c == '{') ++brace;
				else if (c == '}') --brace;
				else if (c == '<') ++angle;
				else if (c == '>') --angle;
				else if (c == '[') ++brack;
				else if (c == ']') --brack;
				else if (c == ',' && paren == 0 && brace == 0 && angle == 0 && brack == 0)
				{
					check(params.substr(start, i - start));
					start = i + 1;
				}
			}
			check(params.substr(start));
			return count;
		}

		std::string_view NextToken(std::string_view text, std::size_t& pos)
		{
			while (pos < text.size() && (text[pos] == ' ' || text[pos] == '\t'))
				++pos;
			const std::size_t begin = pos;
			while (pos < text.size() && text[pos] != ' ' && text[pos] != '\t' && text[pos] != ',')
				++pos;
			return text.substr(begin, pos - begin);
		}

		// Structurally parses a top-level global declaration `@name = <linkage> ...`
		// without substring-matching inside string/byte initializers.
		bool ParseExternalGlobalDecl(std::string_view line, std::string& sym_out)
		{
			if (line.empty() || line.front() != '@')
				return false;
			std::string sym;
			std::size_t pos = 0;
			if (!ParseLLVMSymbolAt(line, 0, sym, pos))
				return false;
			while (pos < line.size() && (line[pos] == ' ' || line[pos] == '\t'))
				++pos;
			if (pos >= line.size() || line[pos] != '=')
				return false;
			++pos;
			const std::string_view linkage = NextToken(line, pos);
			if (linkage != "external" && linkage != "extern_weak")
				return false;
			if (sym.rfind("llvm.", 0) == 0)
				return false;
			sym_out = std::move(sym);
			return true;
		}

		bool IsMemoryIntrinsicName(std::string_view sym)
		{
			return sym.rfind("llvm.memcpy.", 0) == 0 || sym.rfind("llvm.memset.", 0) == 0
			    || sym.rfind("llvm.memmove.", 0) == 0;
		}
	}  // namespace

	std::optional<std::vector<std::string>> ReadElf64UndefinedSymbols(
		const std::string& object_path
	)
	{
#if !defined(_WIN32)
		struct stat st
		{};
		if (::stat(object_path.c_str(), &st) != 0 || !S_ISREG(st.st_mode))
			return std::nullopt;
#else
		std::error_code ec;
		if (!std::filesystem::is_regular_file(object_path, ec))
			return std::nullopt;
#endif
		std::ifstream in(object_path, std::ios::binary);
		if (!in)
			return std::nullopt;
		const std::vector<std::uint8_t> bytes(
			(std::istreambuf_iterator<char>(in)),
			std::istreambuf_iterator<char>()
		);
		return ReadElf64UndefinedSymbolsFromBytes(bytes.data(), bytes.size());
	}

	CodegenExplainReport AnalyzeLLVMIRForExplain(
		std::string_view llvm_ir,
		std::string      module_name,
		OptLevel         opt_level,
		std::string      target_triple,
		std::string      cpu,
		std::string      features,
		std::string      target_abi
	)
	{
		CodegenExplainReport report;
		report.module_name   = std::move(module_name);
		report.opt_level     = opt_level;
		report.target_triple = std::move(target_triple);
		report.cpu           = std::move(cpu);
		report.features      = std::move(features);
		report.target_abi    = target_abi;
		if (report.target_abi.empty() && !report.target_triple.empty())
		{
			const TargetProbeResult probe =
				ProbeTargetConfig(report.target_triple, report.cpu, report.features);
			if (!probe.target_abi.empty())
				report.target_abi = probe.target_abi;
		}

		std::vector<std::string_view> lines;
		{
			std::size_t pos = 0;
			while (pos <= llvm_ir.size())
			{
				const std::size_t nl = llvm_ir.find('\n', pos);
				std::string_view  ln =
					nl == std::string_view::npos ? llvm_ir.substr(pos) : llvm_ir.substr(pos, nl - pos);
				if (!ln.empty() && ln.back() == '\r')
					ln.remove_suffix(1);
				lines.push_back(ln);
				if (nl == std::string_view::npos)
					break;
				pos = nl + 1;
			}
		}

		// Pass 1: collect IR-level external declarations and LLVM memory intrinsics.
		std::unordered_set<std::string> declared_extern_fns;
		std::unordered_set<std::string> external_sym_set;
		std::unordered_set<std::string> mem_intrinsic_set;
		for (std::string_view raw_line: lines)
		{
			const std::string_view line = StripIRComment(raw_line);
			if (line.rfind("declare ", 0) == 0)
			{
				std::string      sym;
				std::string_view params;
				if (ExtractFunctionHeader(line, sym, params))
				{
					if (sym.rfind("llvm.", 0) != 0)
					{
						declared_extern_fns.insert(sym);
						external_sym_set.insert(sym);
					}
					else if (IsMemoryIntrinsicName(sym))
					{
						mem_intrinsic_set.insert(sym);
					}
				}
			}
			else
			{
				std::string gsym;
				if (ParseExternalGlobalDecl(line, gsym))
					external_sym_set.insert(std::move(gsym));
			}
		}
		report.ir_external_declarations.assign(external_sym_set.begin(), external_sym_set.end());
		std::sort(report.ir_external_declarations.begin(), report.ir_external_declarations.end());
		report.memory_intrinsics.assign(mem_intrinsic_set.begin(), mem_intrinsic_set.end());
		std::sort(report.memory_intrinsics.begin(), report.memory_intrinsics.end());

		// Pass 2: inspect each defined function body in deterministic IR order.
		bool                            in_function = false;
		FunctionCodegenExplain          cur_fn;
		std::unordered_set<std::string> cur_ext_calls;
		for (std::string_view raw_line: lines)
		{
			const std::string_view line = StripIRComment(raw_line);
			if (!in_function)
			{
				if (line.rfind("define ", 0) == 0)
				{
					std::string      fn_name;
					std::string_view params;
					if (ExtractFunctionHeader(line, fn_name, params))
					{
						in_function = true;
						cur_fn      = FunctionCodegenExplain{};
						cur_ext_calls.clear();
						cur_fn.name = std::move(fn_name);
						cur_fn.is_internal =
							line.rfind("define internal ", 0) == 0
							|| line.rfind("define private ", 0) == 0;
						cur_fn.noalias_params = CountNoaliasParams(params);
					}
				}
				continue;
			}
			if (!raw_line.empty() && raw_line.front() == '}')
			{
				cur_fn.external_calls.assign(cur_ext_calls.begin(), cur_ext_calls.end());
				std::sort(cur_fn.external_calls.begin(), cur_fn.external_calls.end());
				report.total_nuw_ops += cur_fn.nuw_ops;
				report.total_nsw_ops += cur_fn.nsw_ops;
				report.total_noalias_params += cur_fn.noalias_params;
				report.total_range_metadata += cur_fn.range_metadata;
				report.total_udiv_exact_ops += cur_fn.udiv_exact_ops;
				report.total_sdiv_exact_ops += cur_fn.sdiv_exact_ops;
				report.total_ct_select_barriers += cur_fn.ct_select_barriers;
				report.total_trap_calls += cur_fn.trap_calls;
				report.functions.push_back(std::move(cur_fn));
				in_function = false;
				continue;
			}
			// Skip blank lines and basic block labels (column 0).
			if (line.empty() || (line.front() != ' ' && line.front() != '\t'))
				continue;

			if (ContainsSubstringOutsideQuotes(line, ", !range !"))
				++cur_fn.range_metadata;
			if (ContainsSubstringOutsideQuotes(line, "@llvm.trap(")
			    || ContainsSubstringOutsideQuotes(line, "@llvm.ubsantrap("))
				++cur_fn.trap_calls;

			// Parse instruction opcode (skipping optional `%result = ` prefix, quote-aware).
			std::size_t pos = 0;
			while (pos < line.size() && (line[pos] == ' ' || line[pos] == '\t'))
				++pos;
			if (pos < line.size() && line[pos] == '%')
			{
				const std::size_t after_eq = FindAssignmentEquals(line, pos);
				if (after_eq != std::string_view::npos)
					pos = after_eq;
			}
			const std::string_view op = NextToken(line, pos);
			if (op == "add" || op == "sub" || op == "mul" || op == "shl" || op == "trunc")
			{
				for (unsigned k = 0; k < 2; ++k)
				{
					const std::string_view flag = NextToken(line, pos);
					if (flag == "nuw")
						++cur_fn.nuw_ops;
					else if (flag == "nsw")
						++cur_fn.nsw_ops;
					else
						break;
				}
			}
			else if (op == "getelementptr")
			{
				for (unsigned k = 0; k < 3; ++k)
				{
					const std::string_view flag = NextToken(line, pos);
					if (flag == "nuw")
						++cur_fn.nuw_ops;
					else if (flag == "inbounds" || flag == "nusw")
						continue;
					else
						break;
				}
			}
			else if (op == "udiv")
			{
				if (NextToken(line, pos) == "exact")
					++cur_fn.udiv_exact_ops;
			}
			else if (op == "sdiv")
			{
				if (NextToken(line, pos) == "exact")
					++cur_fn.sdiv_exact_ops;
			}
			else if (op == "call" || op == "tail" || op == "musttail" || op == "notail"
			         || op == "invoke")
			{
				const std::string_view rest = line.substr(pos);
				if (ContainsWholeWordOutsideQuotes(rest, "asm")
				    && rest.find("asm sideeffect \"\", \"=r,0\"") != std::string_view::npos)
					++cur_fn.ct_select_barriers;
				bool in_q = false;
				bool esc  = false;
				for (std::size_t i = pos; i < line.size(); ++i)
				{
					const char ch = line[i];
					if (in_q)
					{
						if (esc)
							esc = false;
						else if (ch == '\\')
							esc = true;
						else if (ch == '"')
							in_q = false;
						continue;
					}
					if (ch == '"')
					{
						in_q = true;
						continue;
					}
					if (ch != '@')
						continue;
					std::string sym;
					std::size_t after = 0;
					if (ParseLLVMSymbolAt(line, i, sym, after) && after < line.size()
					    && line[after] == '(' && declared_extern_fns.count(sym) != 0)
						cur_ext_calls.insert(sym);
				}
			}
		}
		return report;
	}

	std::string FormatCodegenExplainText(const CodegenExplainReport& report)
	{
		std::ostringstream out;
		out.imbue(std::locale::classic());
		out << "[rhenium:explain-codegen] module="
		    << (report.module_name.empty() ? "<unnamed>" : report.module_name)
		    << " opt=" << OptLevelFlagName(report.opt_level)
		    << " target=" << (report.target_triple.empty() ? "<default>" : report.target_triple)
		    << " abi=" << (report.target_abi.empty() ? "default" : report.target_abi)
		    << " cpu=" << (report.cpu.empty() ? "generic" : report.cpu)
		    << " target_features=" << (report.features.empty() ? "default" : report.features)
		    << " traps=" << report.total_trap_calls
		    << " ir_externs=" << report.ir_external_declarations.size();
		if (report.object_undefined_symbols.has_value())
			out << " obj_undef=" << report.object_undefined_symbols->size();
		out << '\n';
		for (const FunctionCodegenExplain& fn: report.functions)
		{
			out << "  fn " << fn.name << (fn.is_internal ? " [internal]" : " [external]")
			    << "  nuw=" << fn.nuw_ops
			    << " nsw=" << fn.nsw_ops
			    << " noalias=" << fn.noalias_params
			    << " range=" << fn.range_metadata
			    << " udiv_exact=" << fn.udiv_exact_ops
			    << " sdiv_exact=" << fn.sdiv_exact_ops
			    << " ct_select=" << fn.ct_select_barriers
			    << " traps=" << fn.trap_calls
			    << " extern_calls=";
			if (fn.external_calls.empty())
				out << "none";
			else
			{
				for (std::size_t i = 0; i < fn.external_calls.size(); ++i)
				{
					if (i != 0)
						out << ',';
					out << fn.external_calls[i];
				}
			}
			out << '\n';
		}
		out << "[rhenium:explain-codegen] total: " << report.functions.size() << " functions, "
		    << "nuw=" << report.total_nuw_ops
		    << ", nsw=" << report.total_nsw_ops
		    << ", noalias_params=" << report.total_noalias_params
		    << ", range_md=" << report.total_range_metadata
		    << ", udiv_exact=" << report.total_udiv_exact_ops
		    << ", sdiv_exact=" << report.total_sdiv_exact_ops
		    << ", ct_select=" << report.total_ct_select_barriers
		    << ", traps=" << report.total_trap_calls << ", ";
		if (report.ir_external_declarations.empty())
		{
			out << "0 external IR declarations";
		}
		else
		{
			out << report.ir_external_declarations.size() << " external IR declarations [";
			for (std::size_t i = 0; i < report.ir_external_declarations.size(); ++i)
			{
				if (i != 0)
					out << ", ";
				out << report.ir_external_declarations[i];
			}
			out << ']';
		}
		if (!report.memory_intrinsics.empty())
			out << ", mem_intrinsics=" << report.memory_intrinsics.size();
		if (report.object_undefined_symbols.has_value())
		{
			if (report.object_undefined_symbols->empty())
			{
				out << "; object_undef=0 (0 external runtime symbols)";
			}
			else
			{
				out << "; object_undef=" << report.object_undefined_symbols->size() << " [";
				for (std::size_t i = 0; i < report.object_undefined_symbols->size(); ++i)
				{
					if (i != 0)
						out << ", ";
					out << (*report.object_undefined_symbols)[i];
				}
				out << ']';
			}
		}
		out << '\n';
		return out.str();
	}

	std::string FormatCodegenExplainJson(const CodegenExplainReport& report)
	{
		std::ostringstream out;
		out.imbue(std::locale::classic());
		out << "{\"kind\":\"explain-codegen\",\"module\":";
		AppendJsonString(out, report.module_name.empty() ? "<unnamed>" : report.module_name);
		out << ",\"opt\":\"" << OptLevelFlagName(report.opt_level) << "\",\"target\":";
		AppendJsonString(out, report.target_triple);
		out << ",\"abi\":";
		AppendJsonString(out, report.target_abi.empty() ? "default" : report.target_abi);
		out << ",\"cpu\":";
		AppendJsonString(out, report.cpu.empty() ? "generic" : report.cpu);
		out << ",\"target_features\":";
		AppendJsonString(out, report.features);
		out << ",\"totals\":{\"functions\":" << report.functions.size()
		    << ",\"nuw_ops\":" << report.total_nuw_ops
		    << ",\"nsw_ops\":" << report.total_nsw_ops
		    << ",\"noalias_params\":" << report.total_noalias_params
		    << ",\"range_metadata\":" << report.total_range_metadata
		    << ",\"udiv_exact_ops\":" << report.total_udiv_exact_ops
		    << ",\"sdiv_exact_ops\":" << report.total_sdiv_exact_ops
		    << ",\"ct_select_barriers\":" << report.total_ct_select_barriers
		    << ",\"trap_calls\":" << report.total_trap_calls
		    << ",\"ir_external_declaration_count\":" << report.ir_external_declarations.size()
		    << ",\"memory_intrinsic_count\":" << report.memory_intrinsics.size()
		    << ",\"object_undefined_symbol_count\":";
		if (report.object_undefined_symbols.has_value())
			out << report.object_undefined_symbols->size();
		else
			out << "null";
		out << "},\"ir_external_declarations\":[";
		for (std::size_t i = 0; i < report.ir_external_declarations.size(); ++i)
		{
			if (i != 0)
				out << ',';
			AppendJsonString(out, report.ir_external_declarations[i]);
		}
		out << "],\"memory_intrinsics\":[";
		for (std::size_t i = 0; i < report.memory_intrinsics.size(); ++i)
		{
			if (i != 0)
				out << ',';
			AppendJsonString(out, report.memory_intrinsics[i]);
		}
		out << "],\"object_undefined_symbols\":";
		if (report.object_undefined_symbols.has_value())
		{
			out << '[';
			for (std::size_t i = 0; i < report.object_undefined_symbols->size(); ++i)
			{
				if (i != 0)
					out << ',';
				AppendJsonString(out, (*report.object_undefined_symbols)[i]);
			}
			out << ']';
		}
		else
		{
			out << "null";
		}
		out << ",\"functions\":[";
		for (std::size_t i = 0; i < report.functions.size(); ++i)
		{
			const FunctionCodegenExplain& fn = report.functions[i];
			if (i != 0)
				out << ',';
			out << "{\"name\":";
			AppendJsonString(out, fn.name);
			out << ",\"linkage\":\"" << (fn.is_internal ? "internal" : "external")
			    << "\",\"nuw_ops\":" << fn.nuw_ops
			    << ",\"nsw_ops\":" << fn.nsw_ops
			    << ",\"noalias_params\":" << fn.noalias_params
			    << ",\"range_metadata\":" << fn.range_metadata
			    << ",\"udiv_exact_ops\":" << fn.udiv_exact_ops
			    << ",\"sdiv_exact_ops\":" << fn.sdiv_exact_ops
			    << ",\"ct_select_barriers\":" << fn.ct_select_barriers
			    << ",\"trap_calls\":" << fn.trap_calls
			    << ",\"external_calls\":[";
			for (std::size_t j = 0; j < fn.external_calls.size(); ++j)
			{
				if (j != 0)
					out << ',';
				AppendJsonString(out, fn.external_calls[j]);
			}
			out << "]}";
		}
		out << "]}";
		return out.str();
	}
}  // namespace Rhenium
