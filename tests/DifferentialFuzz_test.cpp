#include "Compiler.h"
#include "CompilerCLI.h"
#include "Parser.h"
#include "ProofKernel.h"
#include "Semantics.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace
{
	using namespace Rhenium;

	class TempDir
	{
	public:
		TempDir()
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'f', 'u', 'z', 'z',
			                          '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			char*             created = mkdtemp(pattern.data());
			if (created == nullptr)
				throw std::runtime_error("mkdtemp failed");
			m_path = created;
		}
		~TempDir()
		{
			std::error_code ec;
			fs::remove_all(m_path, ec);
		}
		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	struct Rng
	{
		std::uint64_t state;

		explicit Rng(std::uint64_t seed) : state(seed == 0 ? 0x9e3779b97f4a7c15ULL : seed) {}

		std::uint64_t Next()
		{
			std::uint64_t x = state;
			x ^= x << 13;
			x ^= x >> 7;
			x ^= x << 17;
			state = x;
			return x;
		}

		std::int64_t RangeI64(std::int64_t lo, std::int64_t hi)
		{
			const std::uint64_t span = static_cast<std::uint64_t>(hi - lo) + 1u;
			return lo + static_cast<std::int64_t>(Next() % span);
		}

		std::uint64_t RangeU64(std::uint64_t lo, std::uint64_t hi)
		{
			const std::uint64_t span = (hi - lo) + 1u;
			return lo + (Next() % span);
		}
	};

	std::uint64_t BaseFuzzSeed()
	{
		if (const char* env = std::getenv("RHENIUM_FUZZ_SEED"); env && env[0] != '\0')
			return std::strtoull(env, nullptr, 10);
		return 0x2026122607ULL;
	}

	std::string SystemBin(const char* name)
	{
#ifdef RHENIUM_SYSTEM_BIN_DIR
		const fs::path candidate = fs::path(RHENIUM_SYSTEM_BIN_DIR) / name;
		if (fs::exists(candidate))
			return candidate.string();
#endif
		return name;
	}

	void WriteText(const fs::path& path, const std::string& content)
	{
		std::ofstream out(path);
		out << content;
	}

	int RunBinary(const std::string& command)
	{
		const int status = std::system(command.c_str());
		if (status == -1 || !WIFEXITED(status))
			return -1;
		return WEXITSTATUS(status);
	}

	void CompileAndRunBothO0AndO2(
		const std::string& source,
		const std::string& tag,
		const fs::path&    dir,
		bool               strict_kernel = false
	)
	{
		for (bool opt: {false, true})
		{
			const fs::path bin = dir / (tag + (opt ? "_O2" : "_O0"));
			CompileOptions opts;
			opts.input_name                  = tag + ".rhn";
			opts.output_path                 = bin.string();
			opts.optimize                    = opt;
			opts.proof_options.strict_kernel = strict_kernel;
			CompileResult res                = Compiler().Compile(source, opts);
			for (const Diagnostic& d: res.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error)
					<< "[" << tag << (opt ? " -O2" : " -O0") << "] "
					<< FormatDiagnostic(d, opts.input_name, source);
			ASSERT_TRUE(res.executable_linked) << tag << (opt ? " -O2" : " -O0");
			EXPECT_EQ(RunBinary(bin.string()), 0) << tag << (opt ? " -O2" : " -O0");
		}
	}

	// =========================================================================
	// 1. Signed & unsigned checked + wrapping arithmetic differential fuzzing
	// =========================================================================

	TEST(RheniumDifferentialFuzz, SignedAndUnsignedArithmeticMatchesReferenceAtO0AndO2)
	{
		TempDir temp;
		Rng     rng(BaseFuzzSeed() ^ 0x1111ULL);

		std::ostringstream rhn;
		rhn << "module fuzz.arith;\n\n";

		std::ostringstream checks;
		checks << "i32 main() {\n";

		// Generate 32 randomized checked + wrapping functions across i8, i16, i32, i64, u32, u64.
		for (int id = 0; id < 32; ++id)
		{
			const int kind = id % 4;
			if (kind == 0)
			{
				// Signed i32 checked add/sub/mul/div/rem with verified bounds and `ensures`.
				const std::int32_t k1 = static_cast<std::int32_t>(rng.RangeI64(-100, 100));
				const std::int32_t k2 = static_cast<std::int32_t>(rng.RangeI64(1, 31));
				const std::int32_t k3 = static_cast<std::int32_t>(rng.RangeI64(-50, 50));
				rhn << "i32 fn_s32_" << id << "(i32 a, i32 b)\n"
				    << "requires a >= -1000 && a <= 1000\n"
				    << "requires b >= 1 && b <= 500\n"
				    << "{\n"
				    << "    const i32 s = a + " << k1 << ";\n"
				    << "    const i32 d = s - b;\n"
				    << "    const i32 q = d / " << k2 << ";\n"
				    << "    const i32 r = d % b;\n"
				    << "    return q + r + " << k3 << ";\n"
				    << "}\n\n";

				const std::int32_t test_a[4] = {-1000, -1, 0, 1000};
				const std::int32_t test_b[4] = {1, 7, 13, 500};
				for (int t = 0; t < 4; ++t)
				{
					const std::int32_t a        = test_a[t];
					const std::int32_t b        = test_b[t];
					const std::int32_t s        = a + k1;
					const std::int32_t d        = s - b;
					const std::int32_t expected = (d / k2) + (d % b) + k3;
					checks << "    if (fn_s32_" << id << "(" << a << ", " << b
					       << ") != " << expected << ") { return " << (id + 1) << "; }\n";
				}
			}
			else if (kind == 1)
			{
				// Signed i64 wrapping arithmetic including MIN / -1 and MIN % -1!
				const std::int64_t c1 = rng.RangeI64(-1000, 1000);
				const std::uint32_t sh = static_cast<std::uint32_t>(rng.RangeU64(0, 7));
				rhn << "i64 fn_w64_" << id << "(i64 a, i64 b)\n"
				    << "requires b != 0\n"
				    << "{\n"
				    << "    i64 acc = a;\n"
				    << "    wrapping {\n"
				    << "        const i64 q = acc / b;\n"
				    << "        const i64 r = acc % b;\n"
				    << "        acc = ((q + r) << " << sh << "u32) - " << c1 << ";\n"
				    << "    }\n"
				    << "    return acc;\n"
				    << "}\n\n";

				const std::int64_t min64 = std::numeric_limits<std::int64_t>::min();
				const std::int64_t max64 = std::numeric_limits<std::int64_t>::max();
				const std::pair<std::int64_t, std::int64_t> cases[4] = {
					{min64, -1},
					{max64, -1},
					{-123456789LL, 17},
					{987654321LL, -29},
				};
				for (const auto& [a, b]: cases)
				{
					const std::int64_t q = (a == min64 && b == -1) ? min64 : (a / b);
					const std::int64_t r = (a == min64 && b == -1) ? 0 : (a % b);
					const std::uint64_t sum =
						static_cast<std::uint64_t>(q) + static_cast<std::uint64_t>(r);
					const std::uint64_t shifted = sum << sh;
					const std::int64_t  expected =
						static_cast<std::int64_t>(shifted - static_cast<std::uint64_t>(c1));
					std::string a_lit =
						a == min64 ? "i64.min" : (a == max64 ? "i64.max" : std::to_string(a));
					std::string exp_lit = expected == min64 ? "i64.min" : std::to_string(expected);
					checks << "    if (fn_w64_" << id << "(" << a_lit << ", " << b
					       << ") != " << exp_lit << ") { return " << (id + 1) << "; }\n";
				}
			}
			else if (kind == 2)
			{
				// Narrow signed i8 checked negation, subtraction, and bitwise ops.
				const std::int8_t k = static_cast<std::int8_t>(rng.RangeI64(-20, 20));
				rhn << "i8 fn_s8_" << id << "(i8 a, i8 b)\n"
				    << "requires a >= -50 && a <= 50\n"
				    << "requires b >= -40 && b <= 40\n"
				    << "{\n"
				    << "    const i8 neg_a = -a;\n"
				    << "    const i8 diff = neg_a - b;\n"
				    << "    return diff >= 0 ? (diff - " << static_cast<int>(k >= 0 ? k : -k)
				    << ") : (diff + " << static_cast<int>(k >= 0 ? k : -k) << ");\n"
				    << "}\n\n";
				const int          ka       = k >= 0 ? k : -k;
				const std::pair<int, int> cases[3] = {{-50, 40}, {50, -40}, {0, 0}};
				for (const auto& [a, b]: cases)
				{
					const int diff = (-a) - b;
					const int exp  = diff >= 0 ? (diff - ka) : (diff + ka);
					checks << "    if (fn_s8_" << id << "(" << a << ", " << b << ") != " << exp
					       << ") { return " << (id + 1) << "; }\n";
				}
			}
			else
			{
				// Unsigned u32 bitwise/shift/division with exact masks.
				const std::uint32_t mask = static_cast<std::uint32_t>(rng.RangeU64(1, 255));
				const std::uint32_t sh   = static_cast<std::uint32_t>(rng.RangeU64(1, 15));
				rhn << "u32 fn_u32_" << id << "(u32 x, u32 y)\n"
				    << "requires x <= 65535\n"
				    << "requires y >= 1 && y <= 1000\n"
				    << "{\n"
				    << "    const u32 lo = (x & " << mask << ") << " << sh << ";\n"
				    << "    const u32 hi = (x >> 1) | (y & " << mask << ");\n"
				    << "    return (lo ^ hi) / y + (lo % y);\n"
				    << "}\n\n";
				const std::pair<std::uint32_t, std::uint32_t> cases[3] = {
					{0, 1},
					{65535, 17},
					{12345, 999},
				};
				for (const auto& [x, y]: cases)
				{
					const std::uint32_t lo  = (x & mask) << sh;
					const std::uint32_t hi  = (x >> 1) | (y & mask);
					const std::uint32_t exp = ((lo ^ hi) / y) + (lo % y);
					checks << "    if (fn_u32_" << id << "(" << x << ", " << y << ") != " << exp
					       << ") { return " << (id + 1) << "; }\n";
				}
			}
		}

		checks << "    return 0;\n}\n";
		rhn << checks.str();
		CompileAndRunBothO0AndO2(rhn.str(), "arith_fuzz", temp.Path());
	}

	// =========================================================================
	// 2. Structs, invariants, tagged unions, sub-slices, and `ensures` fuzzing
	// =========================================================================

	TEST(RheniumDifferentialFuzz, StructsUnionsSubSlicesAndEnsuresMatchReferenceAtO0AndO2)
	{
		TempDir temp;
		Rng     rng(BaseFuzzSeed() ^ 0x2222ULL);

		std::ostringstream rhn;
		rhn << R"rhn(module fuzz.aggregates;

struct Window {
    usize lo;
    usize hi;
    invariant lo <= hi;
    invariant hi <= 16;
}

union StepResult {
    void empty;
    u32 value;
}

StepResult sum_window(const u8[] data, Window w, out u32 count_out)
requires data.len >= 16
ensures count_out == u32(w.hi - w.lo)
{
    if (w.lo == w.hi) {
        count_out = 0;
        return .empty;
    }
    const u8[] sub = data[w.lo..w.hi];
    usize acc = 0;
    for (usize i = 0; i < sub.len; i++)
    invariant i <= sub.len
    invariant acc <= i * 255
    decreases sub.len - i
    {
        acc += usize(sub[i]);
    }
    count_out = u32(sub.len);
    return .value(u32(acc));
}

bool check_window(const u8[] data, Window w, u32 expected_cnt, bool expect_empty, u32 expected_sum)
requires data.len >= 16
{
    u32 cnt = 0;
    StepResult r = sum_window(data, w, cnt);
    assert cnt == u32(w.hi - w.lo);
    if (cnt != expected_cnt) {
        return false;
    }
    match (r) {
        .empty => { return expect_empty; }
        .value(v) => { return !expect_empty && v == expected_sum; }
    }
}

void add_in_subslice(u8[] buf, usize lo, usize hi, u8 delta)
requires lo <= hi && hi <= buf.len
requires delta <= 10
modifies buf
{
    u8[] view = buf[lo..hi];
    for (usize i = 0; i < view.len; i++)
    invariant i <= view.len
    decreases view.len - i
    {
        if (view[i] <= 255 - delta) {
            view[i] += delta;
        }
    }
}

i32 main() {
)rhn";

		for (int trial = 0; trial < 20; ++trial)
		{
			std::uint8_t arr[16];
			rhn << "    u8[16] b" << trial << " = { ";
			for (int i = 0; i < 16; ++i)
			{
				arr[i] = static_cast<std::uint8_t>(rng.RangeU64(0, 240));
				if (i > 0)
					rhn << ", ";
				rhn << static_cast<unsigned>(arr[i]);
			}
			rhn << " };\n";

			const std::size_t lo1   = static_cast<std::size_t>(rng.RangeU64(0, 16));
			const std::size_t hi1   = static_cast<std::size_t>(rng.RangeU64(lo1, 16));
			const std::uint8_t delta = static_cast<std::uint8_t>(rng.RangeU64(0, 10));
			for (std::size_t i = lo1; i < hi1; ++i)
				if (arr[i] <= 255u - delta)
					arr[i] = static_cast<std::uint8_t>(arr[i] + delta);

			const std::size_t lo2 = static_cast<std::size_t>(rng.RangeU64(0, 16));
			const std::size_t hi2 = static_cast<std::size_t>(rng.RangeU64(lo2, 16));
			std::uint32_t     sum = 0;
			for (std::size_t i = lo2; i < hi2; ++i)
				sum += arr[i];

			rhn << "    add_in_subslice(b" << trial << ", " << lo1 << ", " << hi1 << ", "
			    << static_cast<unsigned>(delta) << ");\n"
			    << "    Window w" << trial << " = { .lo = " << lo2 << ", .hi = " << hi2 << " };\n"
			    << "    if (!check_window(b" << trial << ", w" << trial << ", " << (hi2 - lo2)
			    << ", " << (lo2 == hi2 ? "true" : "false") << ", " << sum << ")) { return "
			    << (trial + 1) << "; }\n";
		}

		rhn << "    return 0;\n}\n";
		CompileAndRunBothO0AndO2(rhn.str(), "aggregates_fuzz", temp.Path());
	}

	// =========================================================================
	// 3. Foreign C and C++ ABI differential fuzzing (static lib + headers)
	// =========================================================================

	TEST(RheniumDifferentialFuzz, ForeignCAndCxxAbiRoundTripMatchesReferenceAtO0AndO2)
	{
		TempDir temp;
		Rng     rng(BaseFuzzSeed() ^ 0x3333ULL);

		const std::string lib_src = R"rhn(module fuzz.interop;

pub enum OpKind: i16 {
    add = 1,
    sub = 2,
    mix = 3,
}

export c i16 c_narrow_op(i8 a, u8 b, i16 bias)
requires bias >= -1000 && bias <= 1000
{
    return i16(a) + i16(b) + bias;
}

export c u32 c_slice_dot(noalias const u8[] xs, noalias const u8[] ys, out u32 min_out)
requires xs.len == ys.len
requires xs.len <= 64
{
    usize acc = 0;
    u32 mn = 255;
    for (usize i = 0; i < xs.len; i++)
    invariant i <= xs.len
    invariant acc <= i * 65025
    decreases xs.len - i
    {
        const u32 p = u32(xs[i]) * u32(ys[i]);
        acc += usize(p);
        if (u32(xs[i]) < mn) {
            mn = u32(xs[i]);
        }
    }
    min_out = mn;
    return u32(acc);
}

export c++ i64 cxx_dispatch(OpKind op, i32 a, i32 b, out i64 diff_out)
requires a >= -1000000 && a <= 1000000
requires b >= -1000000 && b <= 1000000
{
    const i64 da = i64(a);
    const i64 db = i64(b);
    diff_out = da - db;
    match (op) {
        .add => { return da + db; }
        .sub => { return da - db; }
        .mix => { return (da * 3) - (db * 2); }
    }
}

export c++ u8 cxx_quantize(float64 x)
requires finite(x) && x >= 0.0 && x <= 1.0
{
    return u8(round(x * 255.0));
}
)rhn";

		const fs::path rhn_file = temp.Path() / "interop.rhn";
		WriteText(rhn_file, lib_src);

		// Build randomized C++20 consumer calling both C and C++ exports.
		std::ostringstream cxx;
		cxx << "#include \"interop.h\"\n"
		    << "#include <cmath>\n"
		    << "#include <cstdint>\n"
		    << "int main() {\n";
		for (int i = 0; i < 25; ++i)
		{
			const std::int8_t  a    = static_cast<std::int8_t>(rng.RangeI64(-128, 127));
			const std::uint8_t b    = static_cast<std::uint8_t>(rng.RangeU64(0, 255));
			const std::int16_t bias = static_cast<std::int16_t>(rng.RangeI64(-1000, 1000));
			const std::int16_t exp  = static_cast<std::int16_t>(
                static_cast<int>(a) + static_cast<int>(b) + static_cast<int>(bias)
            );
			cxx << "    if (c_narrow_op(" << static_cast<int>(a) << ", " << static_cast<unsigned>(b)
			    << ", " << static_cast<int>(bias) << ") != " << static_cast<int>(exp)
			    << ") return " << (i + 1) << ";\n";

			const std::size_t len = static_cast<std::size_t>(rng.RangeU64(1, 32));
			std::uint32_t     dot = 0;
			std::uint32_t     mn  = 255;
			cxx << "    { const uint8_t xs" << i << "[" << len << "] = {";
			std::vector<std::uint8_t> xv(len), yv(len);
			for (std::size_t k = 0; k < len; ++k)
			{
				xv[k] = static_cast<std::uint8_t>(rng.RangeU64(0, 255));
				yv[k] = static_cast<std::uint8_t>(rng.RangeU64(0, 255));
				dot += static_cast<std::uint32_t>(xv[k]) * static_cast<std::uint32_t>(yv[k]);
				if (xv[k] < mn)
					mn = xv[k];
				if (k > 0)
					cxx << ",";
				cxx << static_cast<unsigned>(xv[k]);
			}
			cxx << "}; const uint8_t ys" << i << "[" << len << "] = {";
			for (std::size_t k = 0; k < len; ++k)
			{
				if (k > 0)
					cxx << ",";
				cxx << static_cast<unsigned>(yv[k]);
			}
			cxx << "}; uint32_t mo = 0; if (c_slice_dot(xs" << i << ", " << len << ", ys" << i
			    << ", " << len << ", &mo) != " << dot << "u || mo != " << mn << "u) return "
			    << (30 + i) << "; }\n";

			const std::int32_t ca  = static_cast<std::int32_t>(rng.RangeI64(-1000000, 1000000));
			const std::int32_t cb  = static_cast<std::int32_t>(rng.RangeI64(-1000000, 1000000));
			const int          sel = i % 3;
			const char*        op_str =
				sel == 0 ? "fuzz::interop::OpKind::add"
				         : (sel == 1 ? "fuzz::interop::OpKind::sub" : "fuzz::interop::OpKind::mix");
			const std::int64_t exp_val =
				sel == 0 ? (static_cast<std::int64_t>(ca) + cb)
				         : (sel == 1 ? (static_cast<std::int64_t>(ca) - cb)
				                     : (static_cast<std::int64_t>(ca) * 3
				                        - static_cast<std::int64_t>(cb) * 2));
			const std::int64_t exp_diff = static_cast<std::int64_t>(ca) - cb;
			cxx << "    { int64_t df = 0; if (fuzz::interop::cxx_dispatch(" << op_str << ", " << ca
			    << ", " << cb << ", &df) != " << exp_val << "LL || df != " << exp_diff
			    << "LL) return " << (60 + i) << "; }\n";

			const double       u     = static_cast<double>(rng.RangeU64(0, 1000)) / 1000.0;
			const std::uint8_t exp_q = static_cast<std::uint8_t>(std::round(u * 255.0));
			cxx << "    if (fuzz::interop::cxx_quantize(" << std::setprecision(17) << u
			    << ") != " << static_cast<unsigned>(exp_q) << "u) return " << (90 + i) << ";\n";
		}
		cxx << "    return 0;\n}\n";
		const fs::path cxx_file = temp.Path() / "driver.cpp";
		WriteText(cxx_file, cxx.str());

		for (bool opt: {false, true})
		{
			const std::string tag     = opt ? "O2" : "O0";
			const fs::path    hdr     = temp.Path() / "interop.h";
			const fs::path    archive = temp.Path() / ("libinterop_" + tag + ".a");
			const fs::path    bin     = temp.Path() / ("driver_" + tag);
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{
						opt ? "-O2" : "-O0",
						"--static-library",
						"--emit-header=" + hdr.string(),
						"-o",
						archive.string(),
						rhn_file.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
			const std::string build_cmd = SystemBin("clang++") + " -std=c++20 -I"
			                            + temp.Path().string() + " " + cxx_file.string() + " "
			                            + archive.string() + " -lm -o " + bin.string();
			ASSERT_EQ(RunBinary(build_cmd), 0) << build_cmd;
			EXPECT_EQ(RunBinary(bin.string()), 0) << tag;
		}
	}

	// =========================================================================
	// 4. Floating-point finiteness & rounding IEEE differential fuzzing
	// =========================================================================

	TEST(RheniumDifferentialFuzz, FloatingPointRoundingMatchesCmathAtO0AndO2)
	{
		TempDir temp;
		Rng     rng(BaseFuzzSeed() ^ 0x4444ULL);

		std::ostringstream rhn;
		rhn << R"rhn(module fuzz.floats;

i64 round_all_f64(float64 x) {
    if (!finite(x) || x < -1000000.0 || x > 1000000.0) {
        return -9999999;
    }
    return i64(trunc(x)) + i64(floor(x)) * 3 + i64(ceil(x)) * 5 + i64(round(x)) * 7;
}

i32 round_all_f32(float32 x) {
    if (!finite(x) || x < -10000.0float32 || x > 10000.0float32) {
        return -999999;
    }
    return i32(trunc(x)) + i32(floor(x)) * 3 + i32(ceil(x)) * 5 + i32(round(x)) * 7;
}

i32 main() {
)rhn";

		std::vector<double> f64_samples = {
			0.0,      -0.0,    0.5,       -0.5,      1.5,        -1.5,       2.5,
			-2.5,     0.4999,  -0.4999,   0.5001,    -0.5001,    999999.75,  -999999.75,
			1000001.0, -1000001.0
		};
		for (int i = 0; i < 24; ++i)
		{
			const double v = static_cast<double>(rng.RangeI64(-500000, 500000)) / 13.0;
			f64_samples.push_back(v);
		}
		for (std::size_t i = 0; i < f64_samples.size(); ++i)
		{
			const double       x   = f64_samples[i];
			const std::int64_t exp = (!std::isfinite(x) || x < -1000000.0 || x > 1000000.0)
			                           ? -9999999LL
			                           : static_cast<std::int64_t>(std::trunc(x))
			                                 + static_cast<std::int64_t>(std::floor(x)) * 3
			                                 + static_cast<std::int64_t>(std::ceil(x)) * 5
			                                 + static_cast<std::int64_t>(std::round(x)) * 7;
			rhn << "    if (round_all_f64(" << std::setprecision(17) << std::showpoint << x
			    << ") != " << exp << ") { return " << (i + 1) << "; }\n";
		}

		// Also test runtime NaN and +/-Inf produced via parameterized 0.0/0.0 and 1.0/0.0.
		rhn << "    const float64 z = 0.0;\n"
		    << "    const float64 one = 1.0;\n"
		    << "    if (round_all_f64(z / z) != -9999999) { return 200; }\n"
		    << "    if (round_all_f64(one / z) != -9999999) { return 201; }\n"
		    << "    if (round_all_f64(-one / z) != -9999999) { return 202; }\n";

		std::vector<float> f32_samples = {0.0f, -0.0f, 0.5f, -0.5f, 3.7f, -3.7f, 9999.25f, -9999.25f};
		for (std::size_t i = 0; i < f32_samples.size(); ++i)
		{
			const float        x   = f32_samples[i];
			const std::int32_t exp = static_cast<std::int32_t>(std::trunc(x))
			                       + static_cast<std::int32_t>(std::floor(x)) * 3
			                       + static_cast<std::int32_t>(std::ceil(x)) * 5
			                       + static_cast<std::int32_t>(std::round(x)) * 7;
			rhn << "    if (round_all_f32(" << std::setprecision(9) << std::showpoint << x
			    << "float32) != " << exp << ") { return " << (100 + i) << "; }\n";
		}

		rhn << "    return 0;\n}\n";
		CompileAndRunBothO0AndO2(rhn.str(), "float_fuzz", temp.Path());
	}

	// =========================================================================
	// 5. Soundness mutation fuzzer: EVERY unsound mutant MUST be rejected!
	// =========================================================================

	TEST(RheniumDifferentialFuzz, SoundnessMutationFuzzerRejectsEveryUnsoundMutant)
	{
		struct Mutant
		{
			const char* name;
			const char* source;
		};

		const std::vector<Mutant> mutants = {
			{"signed_add_overflow", "i32 f(i32 a, i32 b) requires a <= i32.max requires b >= 1 { return a + b; }"},
			{"signed_sub_underflow", "i32 f(i32 a, i32 b) requires a >= i32.min requires b >= 1 { return a - b; }"},
			{"signed_neg_min", "i32 f(i32 a) { return -a; }"},
			{"signed_div_min_neg1", "i64 f(i64 a, i64 b) requires b != 0 { return a / b; }"},
			{"div_by_zero", "u32 f(u32 a, u32 b) { return a / b; }"},
			{"rem_by_zero", "i32 f(i32 a, i32 b) { return a % b; }"},
			{"shift_equal_width", "u32 f(u32 a, u32 s) requires s <= 32 { return a >> s; }"},
			{"narrow_trunc", "u8 f(u32 a) requires a <= 256 { return u8(a); }"},
			{"enum_invalid_case", "enum E: u8 { a = 1, b = 3 } E f(u8 x) requires x >= 1 && x <= 3 { return E(x); }"},
			{"index_off_by_one", "u8 f(const u8[] s, usize i) requires i <= s.len { return s[i]; }"},
			{"subslice_inverted", "const u8[] f(const u8[] s, usize a, usize b) requires a <= s.len && b <= s.len { return s[a..b]; }"},
			{"subslice_past_end", "const u8[] f(const u8[] s, usize a, usize b) requires a <= b && b <= s.len + 1 { return s[a..b]; }"},
			{"const_array_to_mut_slice", "const u8[4] ro = b\"abcd\"; void w(u8[] s) requires s.len > 0 { s[0] = 0; } void f() { w(ro); }"},
			{"local_const_array_to_mut_slice", "void w(u8[] s) requires s.len > 0 { s[0] = 0; } void f() { const u8[4] ro = b\"abcd\"; w(ro); }"},
			{"escaping_local_slice", "const u8[] f() { u8[4] loc = { 1, 2, 3, 4 }; return loc[0..4]; }"},
			{"struct_invariant_broken", "struct S { u32 lo; u32 hi; invariant lo <= hi; } S f(u32 a, u32 b) { return { .lo = a, .hi = b }; }"},
			{"struct_invariant_mutation_broken", "struct S { u32 lo; u32 hi; invariant lo <= hi; } void f(out S s) { s.lo = s.hi + 1; }"},
			{"refinement_broken", "type Month = u8 where 1..=12; Month f(u8 m) requires m <= 12 { return m; }"},
			{"refinement_len_broken", "type NonEmpty = const u8[] where len > 0; u8 f(const u8[] s) { NonEmpty ne = s; return ne[0]; }"},
			{"ensures_violated", "u32 f(u32 x) requires x <= 10 ensures result > x { return x; }"},
			{"old_ensures_violated", "void f(out u32 x) requires x < 10 ensures x == old(x) + 1 { x = x; }"},
			{"modifies_violated", "void f(u8[] a, u8[] b) requires a.len > 0 && b.len > 0 modifies a { b[0] = 1; }"},
			{"decreases_non_decreasing", "void f(u32 n) { u32 i = 0; while (i < n) invariant i <= n decreases n - i {} }"},
			{"float_nan_fallthrough", "u8 f(float64 x) { if (x < 0.0 || x > 255.0) { return 0; } return u8(trunc(x)); }"},
			{"float32_i32_max_trap", "i32 f() { const float32 x = 2147483647.0; return i32(trunc(x)); }"},
			{"float64_u64_max_trap", "u64 f(float64 x) requires x >= 0.0 && x <= 18446744073709551616.0 { return u64(trunc(x)); }"},
			{"linear_handle_leak", "consume struct H { u32 fd; } void f() { H h = { .fd = 1 }; }"},
			{"linear_handle_double_consume", "consume struct H { u32 fd; } void c(consume H h) { _ = h.fd; } void f() { H h = { .fd = 1 }; c(h); c(h); }"},
			{"must_use_discarded", "must_use u32 g() { return 1; } void f() { g(); }"},
			{"unsafe_deref_outside_unsafe", "u8 f(const u8* p) { return *p; }"},
			{"const_ptr_mutated_in_unsafe", "void f(const u8* p) { unsafe { *p = 1; } }"},
			{"opaque_struct_deref_in_unsafe", "extern struct DIR; void f(DIR* d) { unsafe { _ = *d; } }"},
			{"fallible_else_falls_through", "i32 f(usize n) { u8[n] b else { u32 x = 1; _ = x; }; return 0; }"},
			{"stack_limit_exceeded", "void f() stack_limit 64 { u8[1024] big; big[0] = 1; }"},
			{"stack_limit_recursion", "u32 f(u32 n) decreases n stack_limit 1024 { if (n == 0) { return 0; } return f(n - 1); }"},
		};

		// Also add 30 randomized off-by-one arithmetic & bounds mutants!
		Rng                      rng(BaseFuzzSeed() ^ 0x5555ULL);
		std::vector<std::string> generated_mutants;
		for (int i = 0; i < 30; ++i)
		{
			const std::uint32_t bound = static_cast<std::uint32_t>(rng.RangeU64(1, 200));
			if (i % 3 == 0)
			{
				generated_mutants.push_back(
					"u8 f(u8 a) requires a <= " + std::to_string(255 - bound + 1)
					+ " { return a + " + std::to_string(bound) + "; }"
				);
			}
			else if (i % 3 == 1)
			{
				generated_mutants.push_back(
					"u8 f(const u8[] s, usize i) requires i <= s.len && s.len <= "
					+ std::to_string(bound) + " { return s[i]; }"
				);
			}
			else
			{
				generated_mutants.push_back(
					"i32 f(i32 a) requires a >= -" + std::to_string(bound)
					+ " { return 1000 / a; }"
				);
			}
		}

		auto must_reject = [](const std::string& label, const std::string& src)
		{
			SCOPED_TRACE(label);
			ParseResult parsed = Parser(src).ParseModule();
			if (HasErrors(parsed.diagnostics))
				return;
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			if (HasErrors(sem.diagnostics))
				return;
			Prover().Prove(*parsed.module, sem);
			EXPECT_FALSE(sem.proof_complete) << "UNSOUND MUTANT WAS ACCEPTED: " << label << "\n"
			                                 << src;
		};

		for (const Mutant& m: mutants)
			must_reject(m.name, m.source);
		for (std::size_t i = 0; i < generated_mutants.size(); ++i)
			must_reject("rand_mutant_" + std::to_string(i), generated_mutants[i]);
	}

	// =========================================================================
	// 6. Refinement types, `old(...)`, `defer`, fallible alloc, & strict kernel
	// =========================================================================

	TEST(RheniumDifferentialFuzz, RefinementTypesDeferAndStrictKernelFuzzAtO0AndO2)
	{
		TempDir temp;
		Rng     rng(BaseFuzzSeed() ^ 0x6666ULL);

		std::ostringstream rhn;
		rhn << R"rhn(module fuzz.refinements;

type Percent = u8 where 0..=100;
type SignedTemp = i16 where -40..=125;

i32 scale_and_bump(Percent p, SignedTemp t, out i32 log_sum)
requires log_sum >= -100000 && log_sum <= 100000
ensures log_sum == old(log_sum) + i32(p) + i32(t)
{
    defer {
        log_sum += i32(t);
    }
    log_sum += i32(p);
    if (t < 0) {
        return i32(t) * i32(p);
    }
    return i32(t) * 2 + i32(p);
}

i32 fallible_copy_sum(usize n, u8 seed)
requires n <= 64
{
    u8[n] scratch else {
        return -1;
    };
    usize total = 0;
    for (usize i = 0; i < n; i++)
    invariant i <= n
    invariant total <= i * 255
    decreases n - i
    {
        const u8 v = u8((usize(seed) + i) % 256);
        scratch[i] = v;
        total += usize(scratch[i]);
    }
    return i32(total);
}

i32 main() {
    i32 acc = 0;
)rhn";

		std::int32_t ref_acc = 0;
		for (int i = 0; i < 20; ++i)
		{
			const std::uint8_t p   = static_cast<std::uint8_t>(rng.RangeU64(0, 100));
			const std::int16_t t   = static_cast<std::int16_t>(rng.RangeI64(-40, 125));
			const std::int32_t ret = t < 0 ? (static_cast<std::int32_t>(t) * p)
			                               : (static_cast<std::int32_t>(t) * 2 + p);
			ref_acc += static_cast<std::int32_t>(p) + static_cast<std::int32_t>(t);
			rhn << "    if (scale_and_bump(" << static_cast<unsigned>(p) << ", "
			    << static_cast<int>(t) << ", acc) != " << ret << ") { return " << (i + 1) << "; }\n";
		}
		rhn << "    assert acc == " << ref_acc << ";\n";

		for (int i = 0; i < 12; ++i)
		{
			const std::size_t  n    = static_cast<std::size_t>(rng.RangeU64(0, 64));
			const std::uint8_t seed = static_cast<std::uint8_t>(rng.RangeU64(0, 255));
			std::int32_t       tot  = 0;
			for (std::size_t k = 0; k < n; ++k)
				tot += static_cast<std::int32_t>((static_cast<std::size_t>(seed) + k) % 256);
			rhn << "    if (fallible_copy_sum(" << n << ", " << static_cast<unsigned>(seed)
			    << ") != " << tot << ") { return " << (60 + i) << "; }\n";
		}
		rhn << "    return acc - " << ref_acc << ";\n}\n";

		// Verify strict-kernel certification (zero DomainStep, every obligation verified!)
		const fs::path src_path  = temp.Path() / "refinements_fuzz.rhn";
		const fs::path cert_path = temp.Path() / "refinements_fuzz.rhcert";
		WriteText(src_path, rhn.str());
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--strict-kernel",
						"--emit-certificate=" + cert_path.string(),
						src_path.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
		}

		CompileAndRunBothO0AndO2(rhn.str(), "refinements_fuzz", temp.Path());
	}
}  // namespace
