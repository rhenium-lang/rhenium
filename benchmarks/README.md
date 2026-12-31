# Benchmarks

This directory holds Rhenium's internal compiler, verifier, and editor benchmark
harnesses.

## Directory Layout

- `smt/smt_parity_driver.cpp` — Differential parity and latency driver comparing
  Rhenium's built-in verified SMT solver (`src/smt/*.rhn`) against external
  SMT-LIB2 solvers (`z3`, `cvc5`, `bitwuzla`) across `QF_BV`, `QF_LIA`,
  `QF_NIA`, `QF_AUFBV`, and `QF_AUFLIA` + `ForallRange`.
- `smt/smt_proof_checker_bench.cpp` — Google Benchmark suite measuring
  `SmtProofChecker` RUP and Farkas refutation verification latency and optional
  heap allocations (`-DRHENIUM_HEAP_PROBE`).
- `editor/editor_bench.cpp` — Google Benchmark suite measuring `rhenium-lsp`
  incremental lexing, parsing, hover, completions, and async proving latency and
  optional heap allocations (`-DRHENIUM_HEAP_PROBE`).
- `kernels/` *(reserved)* — Planned home for paired C-vs-Rhenium microkernel
  benchmarks.

Macro C-port benchmarks (such as full codec comparisons against system `zlib`
and `libpng`) live in the companion repository
[github.com/rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks).

## Building and Running

Build the benchmark binaries with GNU Make:

```bash
# Builds build/bench/smt_parity_driver, plus editor_bench and
# smt_proof_checker_bench when Google Benchmark is installed (or BENCHMARK_DIR=...)
make bench -j"$(nproc)"
```

Run individual drivers:

```bash
# Differential SMT parity & timing sweep
./build/bench/smt_parity_driver --help

# Google Benchmark suites (when built with libbenchmark)
./build/bench/smt_proof_checker_bench --benchmark_min_time=0.5s
./build/bench/editor_bench --benchmark_min_time=0.5s
```
