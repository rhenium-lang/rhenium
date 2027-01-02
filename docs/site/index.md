---
title: Rhenium Programming Language
section: Get Started
---

# Rhenium

**Prove the bounds. Drop the checks.**

Write your parsers, codecs, and crypto in Rhenium. If the compiler can't prove every index is in bounds, every contract holds, and no integer overflows, the code doesn't compile—and the compiler prints a concrete counterexample when it has one. Use Rhenium for the small, exposed parts of a C or C++ system and keep the rest of your codebase: verified modules link straight into C and C++ with zero runtime bounds checks, no runtime library, and offline-verifiable proof certificates.

`wrapping { ... }` opts into modular integer arithmetic; `unsafe { ... }` allows raw pointers and foreign C calls.

> [!NOTE]
> **v0.1.0 · pre-stable.** Targets Linux (`x86_64`, `aarch64`), macOS Apple Silicon, and Windows (`x86_64`), plus bare-metal ELF targets. Sequential code and portable SIMD ship today; structured concurrency and GPU targets are planned post-v0.1.

<!-- rhn:hero-demo -->

## What Rhenium looks like

Hover or tap any underlined name in the examples below to inspect its type, contracts, and documentation (or focus a code block and press Left/Right arrow keys).

### Prove untrusted bounds once, insert zero extra checks

```rhenium check
module demo.record;

/// Return the payload of a `[u16 big-endian length][payload]` prefix,
/// or an empty slice if `msg` is truncated.
pub const u8[] payload(const u8[] msg)
ensures result.len <= msg.len
{
    if (msg.len < 2) {
        return msg[0..0];
    }
    const usize n = usize(load_be16(msg, 0));
    if (n > msg.len - 2) {
        return msg[0..0];
    }
    return msg[2..2 + n];
}
```

The two `if` guards you wrote validate the untrusted length prefix. The compiler proves they are sufficient and inserts no additional bounds checks. Delete the second `if` and compilation fails with `cannot establish that this sub-slice range is in bounds` (`counterexample: n = 1, msg.len = 2`).

### One portable SIMD kernel for x86-64 and AArch64

```rhenium check
module demo.simd_sad;

/// Sum of absolute differences, 16 bytes per step, with a proved scalar tail.
pub u64 sad(const u8[] a, const u8[] b)
requires a.len == b.len
requires a.len <= usize.max / 255
ensures result <= u64(a.len) * 255
{
    u64 total = 0;
    usize i = 0;
    while (i + 16 <= a.len)
    invariant i <= a.len
    invariant total <= u64(i) * 255
    decreases a.len - i {
        total += vsad(vload_bytes(u8x16, a, i), vload_bytes(u8x16, b, i));
        i += 16;
    }
    while (i < a.len)
    invariant i <= a.len
    invariant total <= u64(i) * 255
    decreases a.len - i {
        const u8 x = a[i];
        const u8 y = b[i];
        const u8 d = x >= y ? x - y : y - x;
        total += u64(d);
        i++;
    }
    return total;
}
```

The same source handles full 16-byte vectors and the remaining tail bytes safely, with no feature flags and no padded buffers—lowering to SSE2 on x86-64 and NEON on AArch64. Change `i + 16` to `i + 15` and the compiler rejects `vload_bytes` with `counterexample: i = 0, a.len = 15, b.len = 15`. For optional runtime AVX2/AVX-512 specialization guarded by `cpu_has(...)`, see [Tutorial 4: Portable SIMD & CPU Dispatch](tutorials/04-portable-simd-dispatch.html).

### Reject secret-dependent branches at compile time

```rhenium check
module demo.tag;

/// Compare two 16-byte tags without branching on individual secret bytes.
pub bool tags_equal(const secret u8[] expected, const secret u8[] given)
requires expected.len == 16 && given.len == 16
{
    secret u8 diff = 0;
    for (usize i = 0; i < 16; i++)
    decreases 16 - i {
        // if (expected[i] != given[i]) { return false; }  // rejected
        diff |= expected[i] ^ given[i];
    }
    return declassify(diff == 0);
}
```

Uncommenting the early-exit `if` fails compilation with `error[type]: cannot branch on 'secret' condition in 'if'`. `secret` also rejects secret-dependent indexing, division, and shift counts. This check covers source and IR operations—final machine code generation and CPU microarchitecture remain outside this model, so inspect emitted assembly for high-stakes cryptography.

## How compilation works

<svg viewBox="0 0 820 402" width="100%" role="img" aria-labelledby="rhn-pl-title rhn-pl-desc" style="max-width:820px;display:block;margin:1.25rem 0;font-family:var(--rhn-mono);font-size:11px;">
  <title id="rhn-pl-title">How Rhenium compilation works</title>
  <desc id="rhn-pl-desc">Source and contracts pass type, lifetime, and secret-flow checks, then the static prover. An unproved obligation fails the build with a counterexample when available. Proved code forks into a build track (LLVM optimization to a native object and C/C++ header) and an optional offline audit track (a .rhcert certificate re-checked by the standalone proof kernel).</desc>
  <defs>
    <marker id="rhn-pl-arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">
      <path d="M0 1.5L10 5L0 8.5z" fill="var(--rhn-muted)"/>
    </marker>
    <marker id="rhn-pl-arr-note" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">
      <path d="M0 1.5L10 5L0 8.5z" fill="var(--rhn-note)"/>
    </marker>
    <marker id="rhn-pl-arr-fail" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">
      <path d="M0 1.5L10 5L0 8.5z" fill="var(--rhn-accent)"/>
    </marker>
  </defs>
  <g font-size="10" letter-spacing="1.2" fill="var(--rhn-muted)">
    <text x="10" y="22">CHECK &amp; PROVE</text>
    <text x="430" y="22">BUILD TRACK</text>
    <text x="430" y="194" fill="var(--rhn-note)">AUDIT TRACK · OFFLINE</text>
  </g>
  <g stroke="var(--rhn-border)" stroke-width="1">
    <line x1="120" y1="18.5" x2="406" y2="18.5"/>
    <line x1="522" y1="18.5" x2="810" y2="18.5"/>
    <line x1="594" y1="190.5" x2="810" y2="190.5"/>
    <line x1="418.5" y1="28" x2="418.5" y2="344" stroke-dasharray="2 4"/>
  </g>
  <rect x="10" y="36" width="176" height="128" rx="3" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <text x="24" y="55" fill="var(--rhn-muted)" font-size="10.5" font-weight="500" letter-spacing="1">01</text>
  <line x1="24" y1="63.5" x2="172" y2="63.5" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="24" y="84" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">Source &amp; Contracts</text>
  <text x="24" y="106" fill="var(--rhn-muted)">.rhn modules</text>
  <text x="24" y="121" fill="var(--rhn-muted)">requires · ensures</text>
  <text x="24" y="136" fill="var(--rhn-muted)">invariant · secret</text>
  <line x1="98" y1="164" x2="98" y2="207" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-pl-arr)"/>
  <rect x="10" y="208" width="176" height="128" rx="3" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <text x="24" y="227" fill="var(--rhn-muted)" font-size="10.5" font-weight="500" letter-spacing="1">02</text>
  <line x1="24" y1="235.5" x2="172" y2="235.5" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="24" y="254" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">Types, Lifetimes</text>
  <text x="24" y="273" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">&amp; secret flow</text>
  <text x="24" y="293" fill="var(--rhn-muted)">rejects aliasing,</text>
  <text x="24" y="308" fill="var(--rhn-muted)">dangling references,</text>
  <text x="24" y="323" fill="var(--rhn-muted)">secret branch / index</text>
  <line x1="186" y1="272" x2="209" y2="272" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-pl-arr)"/>
  <rect x="210" y="36" width="196" height="300" rx="3" fill="var(--rhn-accent-tint)" stroke="var(--rhn-accent)" stroke-width="1.75"/>
  <text x="224" y="55" fill="var(--rhn-accent-ink)" font-size="10.5" font-weight="500" letter-spacing="1">03</text>
  <line x1="224" y1="63.5" x2="392" y2="63.5" stroke="var(--rhn-accent)" stroke-width="1"/>
  <text x="224" y="87" fill="var(--rhn-ink)" font-size="16" font-weight="600" style="font-family:var(--rhn-sans)">Static Prover</text>
  <rect x="222" y="100" width="172" height="42" rx="2" fill="var(--rhn-canvas)" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="232" y="117" fill="var(--rhn-ink)" font-size="11.5" font-weight="600" style="font-family:var(--rhn-sans)">Range / interval pass</text>
  <text x="232" y="133" fill="var(--rhn-muted)" font-size="10.5">fast path, no solver</text>
  <line x1="308" y1="142" x2="308" y2="148" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <rect x="222" y="148" width="172" height="42" rx="2" fill="var(--rhn-canvas)" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="232" y="165" fill="var(--rhn-ink)" font-size="11.5" font-weight="600" style="font-family:var(--rhn-sans)">Built-in SMT solver</text>
  <text x="232" y="181" fill="var(--rhn-muted)" font-size="10.5">written in Rhenium</text>
  <line x1="308" y1="190" x2="308" y2="196" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <rect x="222" y="196" width="172" height="42" rx="2" fill="var(--rhn-canvas)" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="232" y="213" fill="var(--rhn-ink)" font-size="11.5" font-weight="600" style="font-family:var(--rhn-sans)">Farkas / RUP witnesses</text>
  <text x="232" y="229" fill="var(--rhn-muted)" font-size="10.5">elementary, replayable</text>
  <text x="224" y="259" fill="var(--rhn-accent-ink)" font-size="10" letter-spacing="1.2">MUST PROVE</text>
  <text x="224" y="277" fill="var(--rhn-ink)">bounds · overflow</text>
  <text x="224" y="292" fill="var(--rhn-ink)">shifts · division</text>
  <text x="224" y="307" fill="var(--rhn-ink)">contracts · decreases</text>
  <line x1="308" y1="336" x2="308" y2="355" stroke="var(--rhn-accent)" stroke-width="1.25" stroke-dasharray="3 3" marker-end="url(#rhn-pl-arr-fail)"/>
  <text x="308" y="372" text-anchor="middle" fill="var(--rhn-accent-ink)" font-size="10.5" font-weight="500">unproved obligation = build failure</text>
  <text x="308" y="388" text-anchor="middle" fill="var(--rhn-muted)" font-size="10">counterexample printed when available</text>
  <line x1="406" y1="100" x2="429" y2="100" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-pl-arr)"/>
  <rect x="430" y="36" width="180" height="128" rx="3" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <text x="444" y="55" fill="var(--rhn-muted)" font-size="10.5" font-weight="500" letter-spacing="1">04</text>
  <line x1="444" y1="63.5" x2="596" y2="63.5" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="444" y="84" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">LLVM Optimization</text>
  <text x="444" y="106" fill="var(--rhn-muted)">proved facts lowered</text>
  <text x="444" y="121" fill="var(--rhn-muted)">as !range, nuw,</text>
  <text x="444" y="136" fill="var(--rhn-muted)">udiv exact</text>
  <text x="444" y="151" fill="var(--rhn-muted)" font-size="10.2">+ --verify-translation</text>
  <line x1="610" y1="100" x2="633" y2="100" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-pl-arr)"/>
  <rect x="634" y="36" width="176" height="128" rx="3" fill="var(--rhn-tip-bg)" stroke="var(--rhn-tip)" stroke-width="1.25"/>
  <text x="648" y="55" fill="var(--rhn-tip)" font-size="10.5" font-weight="500" letter-spacing="1">05</text>
  <line x1="648" y1="63.5" x2="796" y2="63.5" stroke="var(--rhn-tip)" stroke-width="1"/>
  <text x="648" y="84" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">Native .o + C Header</text>
  <text x="648" y="106" fill="var(--rhn-muted)">object + C/C++ header</text>
  <text x="648" y="128" fill="var(--rhn-tip)" font-weight="500">0 bounds checks</text>
  <text x="648" y="143" fill="var(--rhn-tip)" font-weight="500">no runtime library</text>
  <line x1="406" y1="272" x2="429" y2="272" stroke="var(--rhn-note)" stroke-width="1.25" stroke-dasharray="3 3" marker-end="url(#rhn-pl-arr-note)"/>
  <rect x="430" y="208" width="180" height="128" rx="3" fill="var(--rhn-note-bg)" stroke="var(--rhn-note)" stroke-width="1" stroke-dasharray="5 3"/>
  <text x="444" y="227" fill="var(--rhn-note)" font-size="10.5" font-weight="500" letter-spacing="1">A1 · OPTIONAL</text>
  <line x1="444" y1="235.5" x2="596" y2="235.5" stroke="var(--rhn-note)" stroke-width="1"/>
  <text x="444" y="256" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">.rhcert Certificate</text>
  <text x="444" y="278" fill="var(--rhn-muted)">--emit-certificate</text>
  <text x="444" y="293" fill="var(--rhn-muted)">elementary witnesses</text>
  <text x="444" y="308" fill="var(--rhn-muted)">search is not trusted</text>
  <line x1="610" y1="272" x2="633" y2="272" stroke="var(--rhn-note)" stroke-width="1.25" stroke-dasharray="3 3" marker-end="url(#rhn-pl-arr-note)"/>
  <rect x="634" y="208" width="176" height="128" rx="3" fill="var(--rhn-note-bg)" stroke="var(--rhn-note)" stroke-width="1.25"/>
  <text x="648" y="227" fill="var(--rhn-note)" font-size="10.5" font-weight="500" letter-spacing="1">A2 · STANDALONE</text>
  <line x1="648" y1="235.5" x2="796" y2="235.5" stroke="var(--rhn-note)" stroke-width="1"/>
  <text x="648" y="256" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">Proof Kernel</text>
  <text x="648" y="278" fill="var(--rhn-muted)">rhenium-verify-cert</text>
  <text x="648" y="293" fill="var(--rhn-muted)">re-checks witnesses</text>
  <text x="648" y="308" fill="var(--rhn-muted)">offline; links neither</text>
  <text x="648" y="323" fill="var(--rhn-muted)">LLVM nor the solver</text>
  <g font-size="10" fill="var(--rhn-muted)">
    <line x1="504" y1="368.5" x2="528" y2="368.5" stroke="var(--rhn-muted)" stroke-width="1.25"/>
    <text x="535" y="372">default build</text>
    <line x1="636" y1="368.5" x2="660" y2="368.5" stroke="var(--rhn-note)" stroke-width="1.25" stroke-dasharray="3 3"/>
    <text x="667" y="372">on request, offline</text>
  </g>
</svg>

Details: [Verification Pipeline & Prover](concepts/01-prover-and-obligations.html) and [Proof Kernel & TCB Boundaries](concepts/02-proof-kernel-and-tcb.html).

## Quickstart

**Try it in your browser:** the [Playground](../playground/) runs the `rheniumc` frontend, built-in SMT solver, and isolated proof kernel in WebAssembly—break a proof, inspect a counterexample, fix it, and replay its certificate with nothing to install (verification only; install or build locally for native codegen).

**Install prebuilt binaries** on Linux (`glibc 2.28+`, `x86_64`/`aarch64`), macOS 15+ Apple Silicon, or Windows `x86_64`—no host LLVM setup, no external SMT solver, and no Python:

```bash
# Linux (x86_64 / aarch64) & macOS 15+ Apple Silicon (no sudo)
curl -fsSL https://rhenium-lang.org/install.sh | sh

# macOS Apple Silicon & Linuxbrew
brew install rhenium-lang/tap/rhenium
```

On Windows PowerShell, run `irm https://rhenium-lang.org/install.ps1 | iex` (or download the `.msi` installer). Signed APT (`packages.rhenium-lang.org/apt`) and DNF (`packages.rhenium-lang.org/rpm/rhenium.repo`) repositories, the macOS `.pkg` installer, Scoop, checksummed `.tar.xz`/`.zip` archives, and source builds are in [Installation & Building](getting-started/installation.html).

Verify a standalone program, compile it, and replay its proof certificate offline (no repository checkout required; verification, `--emit-obj`, and `rhenium-verify-cert` are self-contained, while linking a standalone executable with `-o` requires a system C compiler such as `clang`/`cc`/`gcc` or Xcode Command Line Tools on macOS):

```bash
cat <<'EOF' > /tmp/hello.rhn
module hello;

pub u32 clamped_add(u32 a, u32 b)
requires a <= 1000 && b <= 1000
ensures result == a + b
{
    return a + b;
}

pub i32 main() {
    return clamped_add(20, 22) == 42 ? 0 : 1;
}
EOF

# Prove without emitting machine code
rheniumc --check /tmp/hello.rhn

# Compile and run
rheniumc -O2 /tmp/hello.rhn -o /tmp/hello && /tmp/hello

# Export a proof certificate and replay it offline with the standalone checker
rheniumc --check --emit-certificate=/tmp/hello.rhcert /tmp/hello.rhn
rhenium-verify-cert /tmp/hello.rhcert
```

Compilation fails if any required obligation remains unproved. The exported certificate carries elementary witnesses that the standalone proof kernel re-checks offline, keeping proof search outside the [trusted computing base](concepts/02-proof-kernel-and-tcb.html).

## No runtime library

Compile verified modules to ordinary native objects and C/C++ headers and link them into existing C or C++ builds—with no garbage collector, unwinder, or language startup code. Pure slice, SIMD, and crypto modules compile to objects with zero undefined symbols (`nm -u` empty); LLVM may emit standard helpers such as `memcpy` or `memset` when optimizing:

```bash
rheniumc -O2 --emit-obj=mod.o --emit-header=mod.h --checked-exports mod.rhn && nm -u mod.o
```

Across raw `export c` entry points, foreign C callers must satisfy every declared `requires` and `noalias` contract (violating one is undefined behavior). Passing `--checked-exports` emits a companion guarded C entry point that checks null pointers, length caps, alignment, and value preconditions at runtime and returns a status code; valid backing storage and non-overlapping, non-concurrent `noalias` buffers remain the foreign C caller's responsibility. Dynamic allocation (`T[n]`), hosted I/O, and OS access are opt-in and documented in the [object-symbol table](concepts/04-portable-assembly-model.html#no-rhenium-runtime-library-object-symbol-footprint).

## Libraries and benchmarks

[rhenium-lang/libs](https://github.com/rhenium-lang/libs) ships **45 verified libraries** across **74 modules** (37 self-contained, 8 importing 1–2 sibling folders; **117,462 verification obligations** re-checked offline, `0 unsafe`, `0 traps`, `43/45` zero heap allocation). Libraries are distributed as auditable source folders you copy into your own project and compile with your existing build system—no package manager and no second build system. See [Using Rhenium Libraries](getting-started/libraries.html).

Matched C kernels, proof-driven kernel suites, and macro codec suites (`decimal`, `lz4`, `zlib` v2, `json_pull`)—with raw runs, compressed-size deltas, 95% CIs, and known trails—live in [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks); media (`flac`, `webp`, `vorbis`, `jpeg`, `mp3`) and `crypto` benchmark harnesses live in their library folders under [rhenium-lang/libs](https://github.com/rhenium-lang/libs).

## Built-in SMT solver

You don't need to install an external solver; Rhenium includes its own in-process SMT solver written in Rhenium and verified for memory and bounds safety. Across 1,700 differential test queries (`QF_BV`, `QF_LIA`, `QF_NIA`, `QF_AUFBV`, and `QF_AUFLIA` + `ForallRange`), it disagreed with Z3, Bitwuzla, and cvc5 **0** times: 1,690 decided (876 `SAT`, 814 `UNSAT` independently checked) and 10 fail-closed `unknown`—where `unknown` fails the build.

## Where to go next

- **[Playground](../playground/)** — Break a proof, inspect a counterexample, and replay a certificate in WebAssembly.
- **[Installation & Building](getting-started/installation.html)** — Native installers (shell, Homebrew, APT, DNF, PowerShell, `.msi`, `.pkg`) and zero-Python source builds across Linux, macOS, and Windows.
- **[Using Rhenium Libraries](getting-started/libraries.html)** — Vendor verified source folders (`stb` / Dear ImGui style) into Make, CMake, Ninja, Meson, Bazel, or Buck2.
- **[Your First Verified Program](getting-started/first-project.html)** — Build a verified ring buffer and call it from C.
- **[Tutorials](tutorials/01-exact-types-and-contracts.html)** — Six hands-on lessons from exact integers to portable SIMD, constant-time crypto, and C porting.
- **[Concepts](concepts/01-prover-and-obligations.html)** — Verification pipeline, proof kernel and TCB boundaries, lifetimes, constant-time model, and translation validation.
- **[Builtins Reference](reference/builtins-scalar.html)** — Every built-in function, with its contract and lowering notes.
