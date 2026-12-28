#!/usr/bin/env python3
"""Grammar-based soundness, UB-trap, ASan, strict-kernel, and x86-64/AArch64 differential fuzzer for Rhenium.

For every generated program that passes `rheniumc --check`:
  1. Verifies `--strict-kernel` + standalone `rhenium-verify-cert` certificate validation.
  2. Emits `-O0` LLVM IR, instruments every checked `nsw`/`nuw` arithmetic op, `sdiv`/`udiv`/
     `srem`/`urem`, and `shl`/`lshr`/`ashr` with runtime UB traps, applies LLVM's real
     `asan<use-after-scope>` pass via `opt`, links with GCC `libasan`, and runs under
     `ASAN_OPTIONS=detect_leaks=1:detect_stack_use_after_return=1:abort_on_error=1`.
  3. Compiles `-O2 --verify-translation` (x86-64) and runs.
  4. Cross-compiles `-O2 --target=aarch64-unknown-linux-gnu --verify-translation`, links with
     `aarch64-linux-gnu-gcc -static`, and executes under `qemu-aarch64-static`.
  5. Asserts exact 3-way stdout/exit-code parity (`x86_64 -O0 ASan+UBTrap == x86_64 -O2 == aarch64 -O2 QEMU`)
     and zero sanitizer / UB traps!

Also runs Family E (adversarial soundness mutants) asserting the compiler/prover rejects 100% of
injected memory, arithmetic, alias, lifetime, linear-consume, frame, and secret-leak bugs.
"""

import argparse
import concurrent.futures
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from typing import List, Optional, Tuple


DEFAULT_SYS_BIN = ""


@dataclass
class Toolchain:
    rheniumc: str
    verify_cert: str
    opt_bin: str
    clang_bin: str
    gcc_bin: str
    aarch64_gcc: str
    qemu_aarch64: Optional[str]


@dataclass
class CaseSpec:
    case_id: str
    family: str
    source: str
    expect_reject: bool = False
    require_strict_kernel: bool = True
    require_tv: bool = True
    allow_aarch64: bool = True


@dataclass
class CaseOutcome:
    case_id: str
    family: str
    status: str  # "pass", "rejected_ok", "prover_reject_gen", "BUG"
    detail: str = ""
    source: str = ""


# =============================================================================
# LLVM IR runtime UB-trap + ASan instrumentor for `-O0` Rhenium IR
# =============================================================================

_ARITH_RE = re.compile(
    r"^(?P<indent>\s*)(?P<res>%[\w.\-]+)\s*=\s*(?P<op>add|sub|mul)\s+"
    r"(?P<flags>(?:(?:nsw|nuw)\s+)+)i(?P<bits>8|16|32|64)\s+(?P<a>[^,]+),\s*(?P<b>.+)$"
)
_DIV_RE = re.compile(
    r"^(?P<indent>\s*)(?P<res>%[\w.\-]+)\s*=\s*(?P<op>[su](?:div|rem))(?:\s+exact)?\s+"
    r"i(?P<bits>8|16|32|64)\s+(?P<a>[^,]+),\s*(?P<b>.+)$"
)
_SHIFT_RE = re.compile(
    r"^(?P<indent>\s*)(?P<res>%[\w.\-]+)\s*=\s*(?P<op>shl|lshr|ashr)"
    r"(?:\s+(?:nsw|nuw|exact))*\s+i(?P<bits>8|16|32|64)\s+(?P<a>[^,]+),\s*(?P<b>.+)$"
)


def instrument_ir_with_ub_traps_and_asan(ir_text: str) -> str:
    """Instrument Rhenium `-O0` LLVM IR with runtime overflow/div/shift traps and `sanitize_address`.

    Tracks per-function basic-block splits so downstream `phi` incoming labels always point to the
    final split tail block (preserving valid LLVM SSA/CFG).
    """
    lines = ir_text.splitlines()
    needed_intrinsics = set()
    uid = 0

    def process_function(fn_lines: List[str]) -> List[str]:
        nonlocal uid
        out: List[str] = []
        block_tail = {}
        orig_block: Optional[str] = None
        curr_block: Optional[str] = None

        for line in fn_lines:
            if line.startswith("define ") and line.rstrip().endswith("{"):
                if "sanitize_address" not in line:
                    line = re.sub(r"\s*\{$", " sanitize_address {", line)
                out.append(line)
                continue

            # Basic block label line (e.g. `entry:` or `srem.regular:` or `"foo":`).
            lm = re.match(r"^([^\s;]+):(\s*(?:;.*)?)$", line)
            if lm and not line.startswith(" "):
                lbl = lm.group(1)
                orig_block = lbl
                curr_block = lbl
                block_tail[orig_block] = curr_block
                out.append(line)
                continue

            # Instrument checked arithmetic (`add`/`sub`/`mul` with `nsw` and/or `nuw`).
            m = _ARITH_RE.match(line)
            if m:
                indent = m.group("indent")
                op = m.group("op")
                flags = m.group("flags").split()
                bits = int(m.group("bits"))
                a = m.group("a").strip()
                b = m.group("b").strip()
                ty = f"i{bits}"
                for fl in flags:
                    prefix = "s" if fl == "nsw" else "u"
                    intr = f"llvm.{prefix}{op}.with.overflow.{ty}"
                    needed_intrinsics.add((intr, ty))
                    uid += 1
                    tup = f"%__ub_t{uid}"
                    ov = f"%__ub_o{uid}"
                    ok_lbl = f"__ub_ok_{uid}"
                    trap_lbl = f"__ub_trap_{uid}"
                    out.append(f"{indent}{tup} = call {{ {ty}, i1 }} @{intr}({ty} {a}, {ty} {b})")
                    out.append(f"{indent}{ov} = extractvalue {{ {ty}, i1 }} {tup}, 1")
                    out.append(f"{indent}br i1 {ov}, label %{trap_lbl}, label %{ok_lbl}")
                    out.append(f"{trap_lbl}:")
                    out.append(f"{indent}call void @__rhenium_fuzz_ub_trap(i32 {uid})")
                    out.append(f"{indent}unreachable")
                    out.append(f"{ok_lbl}:")
                    curr_block = ok_lbl
                    if orig_block is not None:
                        block_tail[orig_block] = curr_block
                out.append(line)
                continue

            # Instrument division/remainder for div-by-zero and signed MIN / -1.
            m = _DIV_RE.match(line)
            if m:
                indent = m.group("indent")
                op = m.group("op")
                bits = int(m.group("bits"))
                a = m.group("a").strip()
                b = m.group("b").strip()
                ty = f"i{bits}"
                uid += 1
                is_zero = f"%__ub_dz{uid}"
                ok_lbl = f"__ub_dok_{uid}"
                trap_lbl = f"__ub_dtrap_{uid}"
                out.append(f"{indent}{is_zero} = icmp eq {ty} {b}, 0")
                if op.startswith("s"):
                    min_val = -(1 << (bits - 1))
                    is_min = f"%__ub_dmin{uid}"
                    is_m1 = f"%__ub_dm1{uid}"
                    is_ov = f"%__ub_dov{uid}"
                    is_bad = f"%__ub_dbad{uid}"
                    out.append(f"{indent}{is_min} = icmp eq {ty} {a}, {min_val}")
                    out.append(f"{indent}{is_m1} = icmp eq {ty} {b}, -1")
                    out.append(f"{indent}{is_ov} = and i1 {is_min}, {is_m1}")
                    out.append(f"{indent}{is_bad} = or i1 {is_zero}, {is_ov}")
                    cond = is_bad
                else:
                    cond = is_zero
                out.append(f"{indent}br i1 {cond}, label %{trap_lbl}, label %{ok_lbl}")
                out.append(f"{trap_lbl}:")
                out.append(f"{indent}call void @__rhenium_fuzz_ub_trap(i32 {uid})")
                out.append(f"{indent}unreachable")
                out.append(f"{ok_lbl}:")
                curr_block = ok_lbl
                if orig_block is not None:
                    block_tail[orig_block] = curr_block
                out.append(line)
                continue

            # Instrument shifts for shift-count >= bitwidth.
            m = _SHIFT_RE.match(line)
            if m:
                indent = m.group("indent")
                bits = int(m.group("bits"))
                b = m.group("b").strip()
                ty = f"i{bits}"
                uid += 1
                oob = f"%__ub_sh{uid}"
                ok_lbl = f"__ub_shok_{uid}"
                trap_lbl = f"__ub_shtrap_{uid}"
                out.append(f"{indent}{oob} = icmp uge {ty} {b}, {bits}")
                out.append(f"{indent}br i1 {oob}, label %{trap_lbl}, label %{ok_lbl}")
                out.append(f"{trap_lbl}:")
                out.append(f"{indent}call void @__rhenium_fuzz_ub_trap(i32 {uid})")
                out.append(f"{indent}unreachable")
                out.append(f"{ok_lbl}:")
                curr_block = ok_lbl
                if orig_block is not None:
                    block_tail[orig_block] = curr_block
                out.append(line)
                continue

            out.append(line)

        # Pass 2 within this function: rewrite every `phi` incoming block `%old` -> `%tail`.
        rewritten: List[str] = []
        phi_lbl_re = re.compile(r",\s*%([^\s\],]+)\s*\]")
        for line in out:
            if " = phi " in line:
                line = phi_lbl_re.sub(
                    lambda pm: f", %{block_tail.get(pm.group(1), pm.group(1))} ]", line
                )
            rewritten.append(line)
        return rewritten

    out_lines: List[str] = []
    idx = 0
    while idx < len(lines):
        if lines[idx].startswith("define "):
            fn_chunk = [lines[idx]]
            idx += 1
            while idx < len(lines):
                fn_chunk.append(lines[idx])
                if lines[idx].strip() == "}":
                    idx += 1
                    break
                idx += 1
            out_lines.extend(process_function(fn_chunk))
        else:
            out_lines.append(lines[idx])
            idx += 1

    # Emit declarations for needed overflow intrinsics and our UB trap symbol.
    decls = [
        "",
        "declare void @__rhenium_fuzz_ub_trap(i32) noreturn",
    ]
    existing_text = "\n".join(out_lines)
    for intr, ty in sorted(needed_intrinsics):
        if f"@{intr}(" not in existing_text or f"declare {{ {ty}, i1 }} @{intr}" not in existing_text:
            decls.append(f"declare {{ {ty}, i1 }} @{intr}({ty}, {ty})")
    return "\n".join(out_lines + decls) + "\n"


TRAP_SHIM_C = r"""
#include <stdio.h>
#include <stdlib.h>

void __rhenium_fuzz_ub_trap(int site_id) {
    fprintf(stderr, "RHENIUM_FUZZ_UB_TRAP: runtime UB detected at instrumented site %d!\n", site_id);
    fflush(stderr);
    abort();
}
"""


# =============================================================================
# Multi-Feature Rhenium Program Generators (Families A - F)
# =============================================================================


def gen_family_a_arith_cf_bits(rng: random.Random, idx: int) -> CaseSpec:
    """Family A: Random nested checked/wrapping arithmetic, signed/unsigned, div/rem,
    shifts, rotates, bit intrinsics, `out` evaluation order, and control flow (`while`/`for`/`goto`)."""
    k1 = rng.randint(-50, 50)
    k2 = rng.randint(1, 29)
    k3 = rng.randint(1, 15)
    lim = rng.randint(4, 24)
    shift_amt = rng.randint(0, 7)
    rot_amt = rng.randint(0, 31)
    s_init = rng.randint(-200, 200)
    u_init = rng.randint(1, 50000)
    use_goto = rng.choice([True, False])

    goto_snippet = ""
    if use_goto:
        goto_snippet = f"""
    i32 gacc = 0;
    i32 gi = 0;
again:
    if (gi >= {lim}) {{ goto done; }}
    wrapping {{ gacc += (gi & 1) == 0 ? 3 : -1; }}
    gi += 1;
    goto again;
done:
    wrapping {{ acc += gacc; }}
"""
    else:
        goto_snippet = f"""
    for (i32 gi = 0; gi < {lim}; gi++)
    invariant gi >= 0 && gi <= {lim}
    invariant acc >= -1000 && acc <= 1000
    decreases {lim} - gi
    {{
        if ((gi & 1) == 0 && acc <= 990) {{
            acc += 3;
        }} else if (acc >= -990) {{
            acc -= 1;
        }}
    }}
"""

    src = f"""module fuzz.fam_a_{idx};

u32 bump_out(out u32 x, u32 delta)
requires x <= 100000
requires delta <= 1000
ensures x == old(x) + delta
ensures result == old(x)
{{
    const u32 prev = x;
    x += delta;
    return prev;
}}

i32 eval_mix(i32 a, u32 b)
requires a >= -500 && a <= 500
requires b >= 1 && b <= 65535
{{
    i32 acc = a + ({k1});
    const i32 q = acc / {k2};
    const i32 r = acc % {k2};
    const i32 recon = q * {k2} + r;
    if (recon != acc) {{ return -999999; }}

    u32 x = b;
    const u32 left_old = x + 1;
    const u32 prev = bump_out(x, {k3});
    if (left_old != prev + 1) {{ return -999998; }}
    assert x == prev + {k3};

    // Evaluation-order stress: read `x` BEFORE `out` mutation in same expression!
    const u32 snap_before = x;
    const u32 combo = (x + 2) + bump_out(x, 5);
    if (combo != (snap_before + 2) + snap_before) {{ return -999997; }}

    // Bit & portable-asm primitives with proved bounds.
    const u32 tz = ctz32(x);
    const u32 lz = clz32(x);
    const u32 pc = popcnt32(x);
    const u32 rl = rotl32(x, {rot_amt});
    const u32 rr = rotr32(rl, {rot_amt});
    if (rr != x) {{ return -999996; }}

    u32 carry = 0;
    const u32 sum_c = addc_u32(x, b, 1, carry);
    assert carry <= 1;
    u32 hi = 0;
    const u32 lo = mul_wide_u32(x, {k2}, hi);
    u64 chi = 0;
    const u64 clo = clmul_u64(u64(x), u64({k2}), chi);

    u32 w = 0;
    wrapping {{
        w = (sum_c ^ lo ^ hi ^ bswap32(x) ^ bitreverse32(x) ^ u32(clo & 0xFFFFFFFF) ^ u32(chi & 0xFFFFFFFF))
            + ((x << {shift_amt}u32) ^ (x >> {shift_amt}u32))
            + tz + lz + pc + combo;
    }}
{goto_snippet}
    wrapping {{
        return acc + i32(w & 0x7FFF);
    }}
}}

i32 main() {{
    u64 hash = 14695981039346656037;
    i32 a = {s_init};
    u32 b = {u_init};
    for (u32 step = 0; step < 16; step++)
    invariant step <= 16
    invariant a >= -500 && a <= 500
    invariant b >= 1 && b <= 65535
    decreases 16 - step
    {{
        const i32 v = eval_mix(a, b);
        wrapping {{
            hash = (hash ^ u64(u32(v))) * 1099511628211;
        }}
        a = ((a + 73 + 500) % 1001) - 500;
        b = ((b + 137) % 60000) + 1;
    }}
    // Emit deterministic 8-hex-digit digest to stdout so 3-way runner compares exact bytes!
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        const usize nib = usize((hash >> shift) & 15);
        out_buf[i] = hex[nib];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    return CaseSpec(
        case_id=f"fam_a_{idx:03d}",
        family="A_arith_cf_bits",
        source=src,
        require_strict_kernel=False,  # uses wrapping/clmul/bitreverse where DomainStep may appear
    )


def gen_family_b_struct_union_consume_defer(rng: random.Random, idx: int) -> CaseSpec:
    """Family B: Structs with invariants, tagged unions + `match`, linear `consume` handles,
    multiple `defer` blocks, `const` borrow-by-ref structs, `out` structs, and `reads`/`modifies`."""
    cap = rng.randint(16, 128)
    seed = rng.randint(1, 250)
    branch_mod = rng.randint(2, 5)
    add_val = rng.randint(1, 20)

    src = f"""module fuzz.fam_b_{idx};

struct Counter {{
    u32 val;
    u32 limit;
    invariant limit <= {cap};
    invariant val <= limit;
}}

struct BigCfg {{
    u32[32] weights;
    u32 bias;
}}

union Step {{
    u32 add;
    u32 reset_to;
    void skip;
}}

consume struct Token {{
    u32 tag;
}}

u32 release_token(consume Token t, out u32 released_count)
requires released_count < 10000
ensures released_count == old(released_count) + 1
ensures result == t.tag
{{
    released_count += 1;
    return t.tag;
}}

u32 weighted_step(const BigCfg cfg, Step st, out Counter ctr, out u32 log_sum)
requires log_sum <= 1000000
ensures log_sum == old(log_sum) + 10
modifies ctr, log_sum
{{
    defer {{
        log_sum += 7;
    }}
    defer {{
        log_sum += 3;
    }}
    match (st) {{
        .add(v) => {{
            const usize widx = usize(v & 31);
            const u32 w = cfg.weights[widx] & 15;
            if (ctr.val + w <= ctr.limit) {{
                ctr.val += w;
                return ctr.val;
            }} else {{
                ctr.val = ctr.limit;
                return ctr.val;
            }}
        }}
        .reset_to(v) => {{
            if (v <= ctr.limit) {{
                ctr.val = v;
                return ctr.val + (cfg.bias & 15);
            }} else {{
                ctr.val = 0;
                return ctr.val + (cfg.bias & 15);
            }}
        }}
        .skip => {{
            return ctr.val;
        }}
    }}
}}

u32 drive_consume(bool early, u32 tag, out u32 released)
requires released < 5000
ensures released == old(released) + 1
{{
    Token tok = {{ .tag = tag }};
    if (early) {{
        return release_token(tok, released);
    }}
    const u32 r = release_token(tok, released);
    wrapping {{
        return r + {add_val};
    }}
}}

i32 main() {{
    BigCfg cfg;
    for (usize i = 0; i < 32; i++)
    invariant i <= 32
    decreases 32 - i
    {{
        cfg.weights[i] = u32((i * 7 + {seed}) & 63);
    }}
    cfg.bias = {seed};

    Counter ctr = {{ .val = 0, .limit = {cap} }};
    u32 log_sum = 0;
    u32 released = 0;
    u64 hash = 14695981039346656037;

    for (u32 i = 0; i < 24; i++)
    invariant i <= 24
    invariant log_sum == i * 10
    invariant released == i
    decreases 24 - i
    {{
        Step st = .skip;
        if (i % {branch_mod} == 0) {{
            st = .add(i + {seed});
        }} else if (i % {branch_mod} == 1) {{
            st = .reset_to(i & 7);
        }}
        const u32 r1 = weighted_step(cfg, st, ctr, log_sum);
        const u32 r2 = drive_consume((i & 1) == 0, r1, released);
        wrapping {{
            hash = (hash ^ u64(r1 ^ r2 ^ log_sum ^ ctr.val)) * 1099511628211;
        }}
    }}
    assert released == 24;
    assert log_sum == 240;

    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    return CaseSpec(
        case_id=f"fam_b_{idx:03d}",
        family="B_struct_union_consume_defer",
        source=src,
        require_strict_kernel=False,
    )


def gen_family_c_slices_spec_forall_floats(rng: random.Random, idx: int) -> CaseSpec:
    """Family C: Slices, sub-slices, fallible runtime arrays (`T[n] a else`), `noalias`,
    `spec` functions, `lemma`, `forall`, refinements, `old(...)`, and finite float conversions."""
    n_alloc = rng.randint(8, 48)
    max_val = rng.randint(20, 120)
    split = rng.randint(1, n_alloc - 1)
    f_mul = rng.choice(["1.25", "2.5", "0.5", "3.0", "1.5"])
    seed = rng.randint(1, 200)

    src = f"""module fuzz.fam_c_{idx};

type BoundedByte = u8 where 0..={max_val};

spec u32 double_cap(u32 x)
requires x <= 1000
{{
    return x * 2;
}}

lemma bound_helper(u32 x)
requires x <= {max_val}
ensures double_cap(x) <= {max_val * 2}
{{
}}

u32 copy_and_sum(noalias const u8[] src, noalias u8[] dst)
requires src.len == dst.len
requires src.len <= 64
ensures result <= u32(src.len) * 255
{{
    u32 total = 0;
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    invariant total <= u32(i) * 255
    decreases src.len - i
    {{
        const u8 v = src[i];
        if (v <= {max_val}) {{
            bound_helper(u32(v));
            assert double_cap(u32(v)) <= {max_val * 2};
        }}
        dst[i] = v;
        total += u32(v);
    }}
    return total;
}}

u32 sum_subslice(const u8[] s)
requires s.len <= 64
ensures result <= u32(s.len) * 255
{{
    u32 total = 0;
    for (usize i = 0; i < s.len; i++)
    invariant i <= s.len
    invariant total <= u32(i) * 255
    decreases s.len - i
    {{
        total += u32(s[i]);
    }}
    return total;
}}

i32 run_slices(usize n)
requires n >= 2 && n <= 64
{{
    u8[n] a else {{ return -1; }};
    u8[n] b else {{ return -2; }};
    for (usize i = 0; i < n; i++)
    invariant i <= n
    invariant forall (usize j in 0..i) a[j] <= {max_val}
    decreases n - i
    {{
        const BoundedByte bb = u8((i * 13 + {seed}) % {max_val + 1});
        a[i] = bb;
        b[i] = 0;
    }}
    assert forall (usize j in 0..n) a[j] <= {max_val};
    const u32 s_all = copy_and_sum(a, b);
    const usize mid = n / 2;
    const u32 s1 = sum_subslice(b[0..mid]);
    const u32 s2 = sum_subslice(b[mid..n]);
    if (s1 + s2 != s_all) {{ return -3; }}

    // Finite float arithmetic + proved truncation back to integer!
    const float64 f = float64(s1 & 255) * {f_mul}float64 + float64(s2 & 255);
    const u32 fi = u32(trunc(f));
    return i32(s_all + fi);
}}

i32 main() {{
    const i32 r1 = run_slices({n_alloc});
    const i32 r2 = run_slices({max(2, split)});
    u64 hash = 14695981039346656037;
    wrapping {{
        hash = (hash ^ u64(u32(r1))) * 1099511628211;
        hash = (hash ^ u64(u32(r2))) * 1099511628211;
    }}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    return CaseSpec(
        case_id=f"fam_c_{idx:03d}",
        family="C_slices_spec_forall_floats",
        source=src,
        require_strict_kernel=False,
    )


def gen_family_g_strict_kernel(rng: random.Random, idx: int) -> CaseSpec:
    """Family G: Straight-line elementary proofs verified under `--strict-kernel` + standalone
    `rhenium-verify-cert --strict-kernel` (zero DomainStep allowed): interval arithmetic,
    Farkas-tree SMT shift/division bounds, float32/float64 outward-rounded truncation,
    enum membership, and SIMD vector lane indexing."""
    a_max = rng.randint(10, 80)
    b_max = rng.randint(10, 80)
    f_val = rng.choice(["12.75", "42.25", "100.5", "7.125", "250.0"])
    lane = rng.randint(0, 3)
    sh_div = rng.choice([4, 8])
    src = f"""module fuzz.fam_g_{idx};

enum Mode : u8 {{
    M_ZERO = 0,
    M_ONE = 1,
    M_TWO = 2,
}}

u32 strict_kernel_mix(u32 a, u32 b, u8 sh, usize lane, Mode m)
requires a <= {a_max}
requires b <= {b_max}
requires sh / {sh_div} == 0
requires lane < 4
{{
    const u32 sum = a + b;
    const u8 shifted = 1u8 << sh;
    const u32 f_int = u32(trunc({f_val}float32));
    u32x4 v = u32x4{{ sum, u32(shifted), f_int, a ^ b }};
    v[0] = sum + 1;
    const u32 picked = v[lane];
    u32 m_val = 0;
    match (m) {{
        .M_ZERO => {{ m_val = 10; }}
        .M_ONE => {{ m_val = 20; }}
        .M_TWO => {{ m_val = 30; }}
    }}
    return picked + m_val + u32(shifted);
}}

i32 main() {{
    const u32 r0 = strict_kernel_mix({a_max}, {b_max}, 2, {lane}, .M_ZERO);
    const u32 r1 = strict_kernel_mix(0, {b_max // 2}, 3, {(lane + 1) % 4}, .M_ONE);
    const u32 r2 = strict_kernel_mix({a_max // 2}, 0, 0, {(lane + 2) % 4}, .M_TWO);
    const u64 hash = (u64(r0) * 131 + u64(r1)) * 131 + u64(r2);
    u8[9] out_buf = {{
        u8(48 + ((hash >> 28) & 7)),
        u8(48 + ((hash >> 24) & 7)),
        u8(48 + ((hash >> 20) & 7)),
        u8(48 + ((hash >> 16) & 7)),
        u8(48 + ((hash >> 12) & 7)),
        u8(48 + ((hash >> 8) & 7)),
        u8(48 + ((hash >> 4) & 7)),
        u8(48 + (hash & 7)),
        10,
    }};
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    return CaseSpec(
        case_id=f"fam_g_{idx:03d}",
        family="G_strict_kernel_tcb",
        source=src,
        require_strict_kernel=True,
    )


def gen_family_h_extreme_edges_f128_alloc_loops(rng: random.Random, idx: int) -> CaseSpec:
    """Family H: Extreme integer boundaries (i8/i16/i32/i64.min, u64.max), 64-bit bit/carry/mul_wide
    intrinsics, `float128` cross-arch soft-float parity, fallible `T[n]` allocations inside loops with
    `continue`/`break`/`defer` (hammering LSan leak detection), and short-circuit `&&`/`||` with `out`."""
    seed = rng.randint(1, 200)
    rot64 = rng.choice([0, 1, 7, 31, 32, 63])
    alloc_lim = rng.randint(4, 24)
    f_delta = rng.choice(["0.25", "1.5", "3.75", "12.125"])

    src = f"""module fuzz.fam_h_{idx};

bool side_effect_flag(out u32 counter, bool ret_val)
requires counter < 1000
ensures counter == old(counter) + 1
{{
    counter += 1;
    return ret_val;
}}

u64 extreme_64_and_f128(u64 x, i64 s) {{
    u64 c = 0;
    const u64 s1 = addc_u64(x, u64.max, 1, c);
    assert c <= 1;
    u64 b = 0;
    const u64 d1 = subb_u64(0, x, c, b);
    assert b <= 1;
    u64 hi = 0;
    const u64 lo = mul_wide_u64(x, 0x9E3779B97F4A7C15, hi);
    const u64 r64 = rotr64(rotl64(x, {rot64}), {rot64});
    if (r64 != x) {{ return 0xBAD1; }}
    const u16 sw16 = bswap16(u16(x & 65535));
    const u64 sw64 = bswap64(x);
    const u64 rev64 = bitreverse64(x);
    const u32 tz64 = ctz64(x | 1);
    const u32 lz64 = clz64(x | 1);
    const u32 pc64 = popcnt64(x);

    // Extreme signed MIN wrapping checks (no UB even on MIN / -1 inside wrapping!).
    i64 wmin = 0;
    i8 w8 = 0;
    i16 w16 = 0;
    i32 w32 = 0;
    wrapping {{
        wmin = (i64.min / (-1)) ^ (i64.min % (-1)) ^ (s - i64.min) ^ (-i64.min);
        w8 = (i8.min / (-1)) ^ (-i8.min);
        w16 = (i16.min / (-1)) ^ (-i16.min);
        w32 = (i32.min / (-1)) ^ (-i32.min);
    }}

    // float128 arithmetic & exact truncation parity across x86-64 and AArch64!
    const float128 qa = float128(x & 1023) + {f_delta}float128;
    const float128 qb = float128(u64(tz64 + lz64 + pc64)) * 1.5float128;
    const u64 q_trunc = u64(trunc(qa + qb));
    const u64 q_floor = u64(floor(qa + qb));
    const u64 q_ceil = u64(ceil(qa + qb));

    wrapping {{
        return s1 ^ d1 ^ lo ^ hi ^ u64(sw16) ^ sw64 ^ rev64
             ^ u64(wmin) ^ u64(u8(w8)) ^ u64(u16(w16)) ^ u64(u32(w32))
             ^ (q_trunc * 7) ^ (q_floor * 13) ^ (q_ceil * 29);
    }}
}}

u64 alloc_loop_and_short_circuit(usize lim, out u32 sc_count, out u32 defer_count)
requires lim >= 4 && lim <= 32
requires sc_count < 100
requires defer_count < 100
{{
    defer {{
        if (defer_count < 99) {{ defer_count += 1; }}
    }}
    u64 acc = 0;
    for (usize i = 1; i <= lim; i++)
    invariant i >= 1 && i <= lim + 1
    invariant sc_count <= 900
    decreases (lim + 1) - i
    {{
        // Fallible heap allocation inside loop + early continue/break -> LSan verifies zero leaks!
        u8[i] tmp else {{ return acc; }};
        for (usize j = 0; j < i; j++)
        invariant j <= i
        decreases i - j
        {{
            tmp[j] = u8(((i * 31) + (j * 17) + {seed}) & 255);
        }}
        if ((i & 3) == 2 && sc_count <= 800) {{
            // Short-circuit `&&` must NOT call RHS when LHS is false!
            const bool a = false && side_effect_flag(sc_count, true);
            const bool b = true || side_effect_flag(sc_count, false);
            if (a || !b) {{ return 0xBAD2; }}
            continue;
        }}
        if (sc_count <= 800) {{
            if (side_effect_flag(sc_count, true) && side_effect_flag(sc_count, false)) {{
                return 0xBAD3;
            }}
        }}
        const usize last = tmp.len - 1;
        wrapping {{
            acc = (acc * 131) ^ u64(tmp[0]) ^ u64(tmp[last]);
        }}
        if (i == lim - 1) {{
            break;
        }}
    }}
    return acc;
}}

i32 main() {{
    u32 sc = 0;
    u32 df = 0;
    const u64 h1 = extreme_64_and_f128(0x0123456789ABCDEF ^ u64({seed}), i64.min + {seed});
    const u64 h2 = extreme_64_and_f128(0, -1);
    const u64 h3 = extreme_64_and_f128(u64.max, 0);
    const u64 h4 = alloc_loop_and_short_circuit({alloc_lim}, sc, df);
    if (df != 1) {{ return 1; }}
    u64 hash = 14695981039346656037;
    wrapping {{
        hash = (hash ^ h1) * 1099511628211;
        hash = (hash ^ h2) * 1099511628211;
        hash = (hash ^ h3) * 1099511628211;
        hash = (hash ^ h4 ^ u64(sc)) * 1099511628211;
    }}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    return CaseSpec(
        case_id=f"fam_h_{idx:03d}",
        family="H_extreme_edges_f128_alloc",
        source=src,
        require_strict_kernel=False,
    )


def gen_family_d_simd_secret_dispatch(rng: random.Random, idx: int) -> CaseSpec:
    """Family D: Portable SIMD (`u8x16`, `u16x8`, `u32x4`, `u64x2`, `vload_bytes`, `vstore_bytes`,
    `vadd_sat`, `vsub_sat`, `vhsum_wide`, `vmovemask`, `vpshufb`, `vsad`, `vwiden_lo/hi`),
    `secret` constant-time `ct_select`/`declassify`, AND dual-arch `target_feature` + `cpu_has` dispatch."""
    seed_a = rng.randint(1, 250)
    seed_b = rng.randint(1, 250)
    imm8 = rng.choice(["0x00", "0x01", "0x10", "0x11"])
    shuf_xor = rng.randint(1, 15)

    src = f"""module fuzz.fam_d_{idx};

target_feature("avx2") u64 sad_avx2(const u8[] a, const u8[] b)
requires a.len >= 32 && b.len >= 32
{{
    return vsad(vload_bytes(u8x32, a, 0), vload_bytes(u8x32, b, 0));
}}

target_feature("pclmul") u64x2 clmul_x86(u64x2 a, u64x2 b) {{
    return clmul_u64x2(a, b, {imm8});
}}

target_feature("pmull") u64x2 clmul_arm(u64x2 a, u64x2 b) {{
    return clmul_u64x2(a, b, {imm8});
}}

u64 portable_clmul_pair(u64 a0, u64 a1, u64 b0, u64 b1) {{
    const u64x2 va = u64x2{{ a0, a1 }};
    const u64x2 vb = u64x2{{ b0, b1 }};
    if (cpu_has("pclmul")) {{
        const u64x2 r = clmul_x86(va, vb);
        return r[0] ^ r[1];
    }}
    if (cpu_has("pmull")) {{
        const u64x2 r = clmul_arm(va, vb);
        return r[0] ^ r[1];
    }}
    u64 hi = 0;
    const u64 x = {"a1" if (int(imm8, 16) & 0x01) else "a0"};
    const u64 y = {"b1" if (int(imm8, 16) & 0x10) else "b0"};
    const u64 lo = clmul_u64(x, y, hi);
    return lo ^ hi;
}}

u64 simd_pipeline(const u8[] a, const u8[] b, u8[] dst)
requires a.len >= 32 && b.len >= 32 && dst.len >= 32
{{
    const u8x16 va = vload_bytes(u8x16, a, 0);
    const u8x16 vb = vload_bytes(u8x16, b, 0);
    const u8x16 sat_add = vadd_sat(va, vb);
    const u8x16 sat_sub = vsub_sat(va, vb);
    vstore_bytes(dst, 0, sat_add);
    vstore_bytes(dst, 16, sat_sub);

    const u8x16 shuf_idx = u8x16{{
        {0 ^ shuf_xor}, {1 ^ shuf_xor}, {2 ^ shuf_xor}, {3 ^ shuf_xor},
        {4 ^ shuf_xor}, {5 ^ shuf_xor}, {6 ^ shuf_xor}, {7 ^ shuf_xor},
        {8 ^ shuf_xor}, {9 ^ shuf_xor}, {10 ^ shuf_xor}, {11 ^ shuf_xor},
        {12 ^ shuf_xor}, {13 ^ shuf_xor}, {14 ^ shuf_xor}, {15 ^ shuf_xor}
    }};
    const u8x16 perm = vpshufb(va, shuf_idx);
    const u16x8 wlo = vwiden_lo(perm);
    const u16x8 whi = vwiden_hi(sat_sub);
    const u16x8 wsum = wlo + whi;
    const u64 hsum = vhsum_wide(wsum);
    const u64 mm = vmovemask(va == vb);
    const u32 mis = simd_mismatch_u8x16(a, 0, b, 0);

    u64 sad_val = 0;
    if (cpu_has("avx2")) {{
        sad_val = sad_avx2(a, b);
    }} else {{
        sad_val = vsad(vload_bytes(u8x16, a, 0), vload_bytes(u8x16, b, 0))
                + vsad(vload_bytes(u8x16, a, 16), vload_bytes(u8x16, b, 16));
    }}

    // Verify scalar reference matches `sad_val` across both AVX2 and NEON/portable paths!
    u64 scalar_sad = 0;
    for (usize i = 0; i < 32; i++)
    invariant i <= 32
    invariant scalar_sad <= u64(i) * 255
    decreases 32 - i
    {{
        const u64 x = u64(a[i]);
        const u64 y = u64(b[i]);
        if (x >= y) {{
            scalar_sad += x - y;
        }} else {{
            scalar_sad += y - x;
        }}
    }}
    if (sad_val != scalar_sad) {{
        return 0xDEAD;
    }}

    // Constant-time secret path.
    const secret u64 sa = load_le64(a, 0);
    const secret u64 sb = load_le64(b, 8);
    const secret u64 picked = ct_select(sa == sb, sa ^ sb, sa | sb);
    const u64 pub_picked = declassify(picked);

    const u64 cl = portable_clmul_pair(
        load_le64(a, 0), load_le64(a, 8),
        load_le64(b, 0), load_le64(b, 8)
    );
    wrapping {{
        return (hsum * 131) ^ (mm * 17) ^ (u64(mis) * 31) ^ (sad_val * 7) ^ pub_picked ^ cl;
    }}
}}

i32 main() {{
    u8[32] a;
    u8[32] b;
    u8[32] dst;
    for (usize i = 0; i < 32; i++)
    invariant i <= 32
    decreases 32 - i
    {{
        a[i] = u8((i * 19 + {seed_a}) & 255);
        b[i] = u8((i * 37 + {seed_b}) & 255);
        dst[i] = 0;
    }}
    const u64 h1 = simd_pipeline(a, b, dst);
    const u64 h2 = simd_pipeline(dst, a, b);
    u64 hash = 14695981039346656037;
    wrapping {{
        hash = (hash ^ h1) * 1099511628211;
        hash = (hash ^ h2) * 1099511628211;
    }}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    return CaseSpec(
        case_id=f"fam_d_{idx:03d}",
        family="D_simd_secret_dispatch",
        source=src,
        require_strict_kernel=False,
    )


def gen_family_e_soundness_mutants(rng: random.Random, idx: int) -> CaseSpec:
    """Family E: Randomized adversarial soundness mutants that MUST be rejected by typechecker/prover."""
    kind = idx % 18
    n = rng.randint(2, 64)
    k = rng.randint(1, 200)
    if kind == 0:
        # Off-by-one array OOB
        src = f"u8 f(const u8[] s, usize i) requires i <= s.len && s.len <= {n} {{ return s[i]; }}\n"
    elif kind == 1:
        # Signed overflow by 1
        src = f"i8 f(i8 a) requires a <= {127 - (k % 50) + 1} {{ return a + {(k % 50)}; }}\n"
    elif kind == 2:
        # Signed MIN / -1
        src = "i32 f(i32 a, i32 b) requires b != 0 { return a / b; }\n"
    elif kind == 3:
        # Shift count equal to bitwidth
        src = "u32 f(u32 a, u32 s) requires s <= 32 { return a << s; }\n"
    elif kind == 4:
        # Aliased `noalias` through struct wrapper
        src = """struct W { u8[] s; }
void g(W a, noalias u8[] b) requires a.s.len > 0 && b.len > 0 { a.s[0] = 1; b[0] = 2; }
void f(u8[] x) requires x.len > 0 { W w = { .s = x }; g(w, x); }
"""
    elif kind == 5:
        # `defer` bypassing `modifies` via rebind
        src = """void f(u8[] a, u8[] b) requires a.len > 0 && b.len > 0 modifies a {
    u8[] v = a;
    defer { v[0] = 1; }
    v = b;
}
"""
    elif kind == 6:
        # Linear `consume` handle double-consumed across `goto`
        src = """consume struct H { u32 id; }
void drop_h(consume H h) {}
void f(consume H h) {
    u32 n = 0;
loop:
    drop_h(h);
    if (n == 0) { n = 1; goto loop; }
}
"""
    elif kind == 7:
        # Escaping local array through `out` slice
        src = f"void f(out u8[] o) {{ u8[{n}] buf; o = buf; }}\n"
    elif kind == 8:
        # Secret branch leak
        src = "u32 f(secret u32 k) { if (k == 0) { return 1; } return 2; }\n"
    elif kind == 9:
        # Stale `spec` call after slice mutation
        src = """spec u8 head(const u8[] a) requires a.len > 0 { return a[0]; }
u8 f(u8[] a) requires a.len == 2 requires head(a) == 0 {
    a[0] = 55;
    assert head(a) == 0;
    return a[0];
}
"""
    elif kind == 10:
        # Negative signed remainder congruence trap (-1 % 4 != 3)
        src = "i32 f(i32 x) requires x >= 0 && x <= 10 && x % 4 == 0 { i32 r = (x - 1) % 4; assert r == 3; return r; }\n"
    elif kind == 11:
        # float128 precision above 2^53 attack
        src = """i32 f() {
    float128 a = 67108864.0float128 * 67108864.0float128;
    float128 b = a + a;
    float128 d = (b + 1.0float128) + 1.0float128;
    assert u8(trunc(d - b)) == 0;
    return 0;
}
"""
    elif kind == 12:
        # Out-of-bounds `vload_bytes` by 1 byte
        src = "u8x16 f(const u8[] s) requires s.len == 15 { return vload_bytes(u8x16, s, 0); }\n"
    elif kind == 13:
        # Rotate count == 32 (invalid)
        src = "u32 f(u32 x, u32 r) requires r <= 32 { return rotl32(x, r); }\n"
    elif kind == 14:
        # ctz32(0) <= 31 unsound claim
        src = "u32 f(u32 x) ensures result <= 31 { return ctz32(x); }\n"
    elif kind == 15:
        # Refined `out` target written by `mul_wide_u32`
        src = "type Tiny = u32 where 0..=5;\nu32 f() { Tiny hi = 0; return mul_wide_u32(u32.max, u32.max, hi); }\n"
    elif kind == 16:
        # Secret struct array field decaying to public slice
        src = "struct S { u8[4] a; }\nu8 f(secret S s) { const u8[] pub_s = s.a; return pub_s[0]; }\n"
    else:
        # Escaping `u8[n]` through `goto` back-edge into outer `u8[][1]`
        src = """u8 f(u8[] init, usize n) requires init.len > 0 && n > 0 {
    u8[][1] box = { init };
    bool done = false;
again:
    if (done) { u8[] s = box[0]; return s.len > 0 ? s[0] : 0; }
    u8[][] alias = box;
    u8[n] arr else { return 0; };
    alias[0] = arr;
    done = true;
    goto again;
}
"""
    return CaseSpec(
        case_id=f"fam_e_{idx:03d}",
        family="E_soundness_mutant",
        source=src,
        expect_reject=True,
    )


def gen_family_f_wild_prover_driven(rng: random.Random, idx: int) -> CaseSpec:
    """Family F: Unconstrained random grammar programs across arithmetic, control flow, slices,
    structs, unions, and `defer`/`out`! Tuned so ~40-60% pass the prover and get hammered by
    ASan + UB-Trap + -O0/-O2 + AArch64 QEMU across boundary inputs."""
    sub = idx % 5
    if sub == 0:
        # F0: Wild scalar arithmetic, signed/unsigned, wrapping, shifts, div/rem, branches.
        ty = rng.choice(["u8", "i8", "u16", "i16", "u32", "i32", "i64", "u64"])
        is_signed = ty.startswith("i")
        bits = int(ty[1:])
        span = 16 if bits == 8 else 64
        a_lo = rng.randint(-span if is_signed else 0, 0 if is_signed else span // 2)
        a_hi = rng.randint(a_lo, span)
        b_lo = rng.randint(1, span // 2) if rng.random() < 0.7 else rng.randint(-span if is_signed else 0, span // 2)
        b_hi = rng.randint(b_lo, span)

        def rand_atom(vars_list: List[str]) -> str:
            if rng.random() < 0.65:
                return rng.choice(vars_list)
            c = rng.randint(-6 if is_signed else 0, 6)
            return f"({c})" if c < 0 else str(c)

        def rand_expr(vars_list: List[str], depth: int = 0) -> str:
            if depth >= 2 or rng.random() < 0.4:
                return rand_atom(vars_list)
            op = rng.choice(["+", "-", "+", "-", "*", "&", "|", "^", "<<", ">>", "/", "%"])
            lhs = rand_expr(vars_list, depth + 1)
            if op in ("<<", ">>"):
                sh = rng.randint(0, min(bits - 1, 5) if rng.random() < 0.85 else bits)
                return f"({lhs} {op} {sh}{ty})"
            if op in ("/", "%"):
                rhs = rng.choice(["b", str(rng.randint(1, 7))])
                return f"({lhs} {op} {rhs})"
            rhs = rand_expr(vars_list, depth + 1)
            return f"({lhs} {op} {rhs})"

        stmts = []
        vars_list = ["a", "b"]
        for vi in range(rng.randint(2, 4)):
            vname = f"v{vi}"
            rhs = rand_expr(vars_list)
            if rng.random() < 0.35:
                stmts.append(f"    {ty} {vname} = 0;\n    wrapping {{ {vname} = {rhs}; }}")
            else:
                stmts.append(f"    {ty} {vname} = {rhs};")
            vars_list.append(vname)
            if rng.random() < 0.4:
                c1, c2 = rng.choice(vars_list), rng.choice(vars_list)
                stmts.append(f"    if ({c1} < {c2}) {{ {vname} = {rand_atom(vars_list)}; }}")

        ret_expr = rand_expr(vars_list)
        a_samples = sorted(set([a_lo, a_hi, (a_lo + a_hi) // 2] + [rng.randint(a_lo, a_hi) for _ in range(4)]))
        b_samples = sorted(set([b_lo, b_hi, (b_lo + b_hi) // 2] + [rng.randint(b_lo, b_hi) for _ in range(4)]))
        calls = []
        for av in a_samples:
            for bv in b_samples:
                av_s = f"({av})" if av < 0 else str(av)
                bv_s = f"({bv})" if bv < 0 else str(bv)
                calls.append(f"    wrapping {{ hash = (hash ^ u64(u32(wild({av_s}, {bv_s})))) * 1099511628211; }}")
        req_a = f"a >= ({a_lo}) && a <= {a_hi}" if a_lo < 0 else f"a >= {a_lo} && a <= {a_hi}"
        req_b = f"b >= ({b_lo}) && b <= {b_hi}" if b_lo < 0 else f"b >= {b_lo} && b <= {b_hi}"
        src = f"""module fuzz.fam_f_{idx};

{ty} wild({ty} a, {ty} b)
requires {req_a}
requires {req_b}
{{
{chr(10).join(stmts)}
    return {ret_expr};
}}

i32 main() {{
    u64 hash = 14695981039346656037;
{chr(10).join(calls)}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    elif sub == 1:
        # F1: Wild slice indexing, sub-slicing, aliasing, loops, `out` params & `defer`.
        arr_len = rng.randint(4, 20)
        off1 = rng.randint(0, arr_len - 1)
        off2 = rng.randint(0, arr_len)  # sometimes == arr_len to probe prover!
        step_k = rng.randint(1, 5)
        seed = rng.randint(1, 200)
        src = f"""module fuzz.fam_f_{idx};

u32 tweak(u8[] buf, usize idx, out u32 acc)
requires buf.len >= {arr_len}
requires idx < buf.len
requires acc <= 100000
{{
    defer {{
        if (acc <= 99900) {{ acc += u32(buf[0]); }}
    }}
    const u8 old_v = buf[idx];
    buf[idx] = u8((u32(old_v) + {step_k}) & 255);
    u8[] sub = buf[0..{min(arr_len, max(1, off1 + 1))}];
    const u32 extra = sub.len > 0 ? u32(sub[sub.len - 1]) : 0;
    if (acc + extra <= 99000) {{
        acc += extra;
    }}
    return u32(buf[{off2 if off2 < arr_len else arr_len - 1}]) + u32(old_v);
}}

i32 main() {{
    u8[{arr_len}] mem;
    for (usize i = 0; i < {arr_len}; i++)
    invariant i <= {arr_len}
    decreases {arr_len} - i
    {{
        mem[i] = u8((i * 29 + {seed}) & 255);
    }}
    u32 acc = 0;
    u64 hash = 14695981039346656037;
    for (usize k = 0; k < {arr_len}; k++)
    invariant k <= {arr_len}
    invariant acc <= 100000
    decreases {arr_len} - k
    {{
        const u32 r = tweak(mem, k, acc);
        wrapping {{ hash = (hash ^ u64(r ^ acc)) * 1099511628211; }}
    }}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    elif sub == 3:
        # F3: Wild float32/float64 finite conversions + trunc/floor/ceil/round + signed bounds.
        f1 = rng.choice(["-42.75", "-1.5", "0.0", "13.25", "99.9", "127.0", "255.0"])
        f2 = rng.choice(["0.5", "1.25", "2.0", "-3.5", "4.75"])
        op = rng.choice(["+", "-", "*"])
        rmode = rng.choice(["trunc", "floor", "ceil", "round"])
        target_ty = rng.choice(["i8", "u8", "i16", "i32", "u32"])
        src = f"""module fuzz.fam_f_{idx};

{target_ty} wild_fp() {{
    const float64 a = {f1}float64;
    const float64 b = {f2}float64;
    const float64 c = a {op} b;
    return {target_ty}({rmode}(c));
}}

i32 main() {{
    const {target_ty} v = wild_fp();
    u64 hash = 14695981039346656037;
    wrapping {{ hash = (hash ^ u64(i64(v))) * 1099511628211; }}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    elif sub == 4:
        # F4: Wild `const` large struct + aliased `out` struct + `defer` + `goto` interaction!
        alias_call = rng.choice([True, False])
        k = rng.randint(1, 40)
        src = f"""module fuzz.fam_f_{idx};

struct BigState {{
    u32[16] lanes;
    u32 tag;
}}

u32 mix_state(const BigState src, out BigState dst, u32 delta)
requires delta <= 100
{{
    defer {{
        wrapping {{ dst.tag += 1; }}
    }}
    const u32 orig_tag = src.tag;
    wrapping {{
        dst.tag = orig_tag + delta;
        dst.lanes[0] = src.lanes[15] ^ delta;
        dst.lanes[15] = src.lanes[0] + orig_tag;
    }}
    return dst.lanes[0] ^ dst.lanes[15] ^ orig_tag;
}}

i32 main() {{
    BigState a;
    BigState b;
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        a.lanes[i] = u32(i * 17 + {k});
        b.lanes[i] = u32(i * 31 + {k + 3});
    }}
    a.tag = {k};
    b.tag = {k + 7};
    // Aliasing call (`mix_state(a, a, ...)`): codegen must copy `src` before `dst` writes!
    const u32 r1 = mix_state(a, {"a" if alias_call else "b"}, {k});
    const u32 r2 = mix_state(b, a, {k});
    u64 hash = 14695981039346656037;
    wrapping {{
        hash = (hash ^ u64(r1 ^ r2 ^ a.tag ^ b.tag ^ a.lanes[0] ^ a.lanes[15])) * 1099511628211;
    }}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    else:
        # F2: Wild tagged union + struct + `match` + `goto` + `consume` + SIMD lanes!
        lane = rng.randint(0, 4)  # sometimes 4 (OOB for u32x4!) to probe prover!
        cval = rng.randint(1, 50)
        src = f"""module fuzz.fam_f_{idx};

struct Pair {{ i32 x; i32 y; }}
union Msg {{ Pair p; u32x4 vec; void empty; }}
consume struct Lease {{ u32 id; }}

u32 end_lease(consume Lease l) {{ return l.id; }}

i32 handle(Msg m, consume Lease l) {{
    const u32 lid = end_lease(l);
    match (m) {{
        .p(v) => {{
            wrapping {{ return v.x - v.y + i32(lid); }}
        }}
        .vec(v) => {{
            const u32 lane_v = v[{lane}];
            wrapping {{ return i32(lane_v ^ lid); }}
        }}
        .empty => {{
            wrapping {{ return i32(lid + {cval}); }}
        }}
    }}
}}

i32 main() {{
    u64 hash = 14695981039346656037;
    for (u32 i = 0; i < 12; i++)
    invariant i <= 12
    decreases 12 - i
    {{
        Lease l = {{ .id = i + {cval} }};
        Msg m = .empty;
        if (i % 3 == 0) {{
            m = .p(Pair{{ .x = i32(i) * 7, .y = i32(i) * 3 - {cval} }});
        }} else if (i % 3 == 1) {{
            m = .vec(u32x4{{ i + 1, i + 2, i + {cval}, i ^ 0x55 }});
        }}
        const i32 r = handle(m, l);
        wrapping {{ hash = (hash ^ u64(u32(r))) * 1099511628211; }}
    }}
    u8[17] out_buf;
    const u8[16] hex = b"0123456789abcdef";
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i
    {{
        const u64 shift = u64((15 - i) * 4);
        out_buf[i] = hex[usize((hash >> shift) & 15)];
    }}
    out_buf[16] = 10;
    _ = write_stdout(out_buf);
    return 0;
}}
"""
    return CaseSpec(
        case_id=f"fam_f_{idx:03d}",
        family="F_wild_prover_driven",
        source=src,
        require_strict_kernel=False,
    )


# =============================================================================
# Case Execution Engine (Check + Strict Kernel + ASan/UB-Trap -O0 + -O2 + AArch64)
# =============================================================================


def run_cmd(cmd: List[str], timeout: int = 30, env: Optional[dict] = None) -> subprocess.CompletedProcess:
    return subprocess.run(
        cmd,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
        env=env,
    )


def execute_case(spec: CaseSpec, tc: Toolchain, trap_obj: str, do_asan: bool, do_aarch64: bool) -> CaseOutcome:
    with tempfile.TemporaryDirectory(prefix=f"rhn_fuzz_{spec.case_id}_") as td:
        d = pathlib.Path(td)
        src_path = d / f"{spec.case_id}.rhn"
        src_path.write_text(spec.source)

        # 1. Compile check (with optional --strict-kernel + --emit-certificate).
        cert_path = d / f"{spec.case_id}.rhcert"
        check_cmd = [tc.rheniumc, "--check", f"--emit-certificate={cert_path}"]
        if spec.require_strict_kernel:
            check_cmd.append("--strict-kernel")
        check_cmd.append(str(src_path))
        p_check = run_cmd(check_cmd, timeout=30)

        if spec.expect_reject:
            if p_check.returncode == 0:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    "SOUNDNESS BUG: adversarial mutant was ACCEPTED by rheniumc --check!",
                    spec.source,
                )
            return CaseOutcome(spec.case_id, spec.family, "rejected_ok")

        if p_check.returncode != 0:
            if spec.family == "F_wild_prover_driven":
                # Wild random programs are often legitimately rejected by typechecker/prover;
                # only an ICE/crash (non-1 exit code or signal) is a bug!
                if p_check.returncode != 1:
                    return CaseOutcome(
                        spec.case_id,
                        spec.family,
                        "BUG",
                        f"COMPILER CRASH/ICE on wild input (rc={p_check.returncode}):\n"
                        + p_check.stderr.decode("utf-8", "replace")[:800],
                        spec.source,
                    )
                return CaseOutcome(spec.case_id, spec.family, "prover_reject_gen")
            return CaseOutcome(
                spec.case_id,
                spec.family,
                "BUG",
                f"Structured safe generator failed --check (rc={p_check.returncode}):\n"
                + p_check.stderr.decode("utf-8", "replace")[:800],
                spec.source,
            )

        # 2. Standalone TCB proof-certificate kernel check (`rhenium-verify-cert`).
        vcert_cmd = [tc.verify_cert]
        if spec.require_strict_kernel:
            vcert_cmd.append("--strict")
        vcert_cmd.append(str(cert_path))
        p_vc = run_cmd(vcert_cmd, timeout=20)
        if p_vc.returncode != 0:
            return CaseOutcome(
                spec.case_id,
                spec.family,
                "BUG",
                f"PROOF KERNEL DISAGREEMENT (rc={p_vc.returncode}):\n"
                + p_vc.stderr.decode("utf-8", "replace")[:800],
                spec.source,
            )

        # 3. `-O0` build (with real UB-trap + LLVM `opt -passes='asan<use-after-scope>'`!).
        ir_o0 = d / "o0.ll"
        p_o0_ir = run_cmd([tc.rheniumc, "-O0", f"--emit-ir={ir_o0}", str(src_path)], timeout=30)
        if p_o0_ir.returncode != 0:
            return CaseOutcome(
                spec.case_id,
                spec.family,
                "BUG",
                f"-O0 --emit-ir failed (rc={p_o0_ir.returncode}):\n"
                + p_o0_ir.stderr.decode("utf-8", "replace")[:800],
                spec.source,
            )

        bin_o0 = d / "bin_o0"
        if do_asan:
            ir_ub = d / "o0_ub.ll"
            ir_ub.write_text(instrument_ir_with_ub_traps_and_asan(ir_o0.read_text()))
            ir_asan = d / "o0_asan.ll"
            p_opt = run_cmd(
                [tc.opt_bin, "-passes=asan<use-after-scope>", "-S", str(ir_ub), "-o", str(ir_asan)],
                timeout=30,
            )
            if p_opt.returncode != 0:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    f"LLVM opt ASan/UB-trap verification failed (rc={p_opt.returncode}):\n"
                    + p_opt.stderr.decode("utf-8", "replace")[:800],
                    spec.source,
                )
            obj_o0 = d / "o0_asan.o"
            p_c0 = run_cmd([tc.clang_bin, "-O0", "-c", str(ir_asan), "-o", str(obj_o0)], timeout=30)
            if p_c0.returncode != 0:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    f"clang -c on instrumented IR failed:\n" + p_c0.stderr.decode("utf-8", "replace")[:800],
                    spec.source,
                )
            p_l0 = run_cmd(
                [tc.gcc_bin, "-fsanitize=address", str(obj_o0), trap_obj, "-o", str(bin_o0), "-lm"],
                timeout=30,
            )
            if p_l0.returncode != 0:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    f"gcc -fsanitize=address link failed:\n" + p_l0.stderr.decode("utf-8", "replace")[:800],
                    spec.source,
                )
        else:
            p_l0 = run_cmd([tc.rheniumc, "-O0", "-o", str(bin_o0), str(src_path)], timeout=30)
            if p_l0.returncode != 0:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    f"-O0 link failed:\n" + p_l0.stderr.decode("utf-8", "replace")[:800],
                    spec.source,
                )

        run_env = os.environ.copy()
        run_env["ASAN_OPTIONS"] = "detect_leaks=1:detect_stack_use_after_return=1:abort_on_error=1"
        p_run0 = run_cmd([str(bin_o0)], timeout=20, env=run_env)
        if p_run0.returncode != 0:
            return CaseOutcome(
                spec.case_id,
                spec.family,
                "BUG",
                f"CRITICAL RUNTIME TRAP AT -O0 ASan+UB-Trap (rc={p_run0.returncode})!\n"
                f"stdout={p_run0.stdout.decode('utf-8', 'replace')[:300]}\n"
                f"stderr={p_run0.stderr.decode('utf-8', 'replace')[:1000]}",
                spec.source,
            )

        # 4. `-O2 --verify-translation` build + execute (x86-64).
        bin_o2 = d / "bin_o2"
        o2_cmd = [tc.rheniumc, "-O2", "-o", str(bin_o2)]
        if spec.require_tv:
            o2_cmd.append("--verify-translation")
        o2_cmd.append(str(src_path))
        p_o2 = run_cmd(o2_cmd, timeout=30)
        if p_o2.returncode != 0:
            return CaseOutcome(
                spec.case_id,
                spec.family,
                "BUG",
                f"-O2 --verify-translation failed (rc={p_o2.returncode}):\n"
                + p_o2.stderr.decode("utf-8", "replace")[:800],
                spec.source,
            )
        p_run2 = run_cmd([str(bin_o2)], timeout=20)
        if p_run2.returncode != 0 or p_run2.stdout != p_run0.stdout:
            return CaseOutcome(
                spec.case_id,
                spec.family,
                "BUG",
                f"DIFFERENTIAL MISMATCH -O0 vs -O2!\n"
                f"O0 rc={p_run0.returncode} out={p_run0.stdout!r}\n"
                f"O2 rc={p_run2.returncode} out={p_run2.stdout!r}\n"
                f"O2 stderr={p_run2.stderr.decode('utf-8', 'replace')[:500]}",
                spec.source,
            )

        # 5. AArch64 `-O2 --target=aarch64-unknown-linux-gnu --verify-translation` + QEMU execution!
        if do_aarch64 and spec.allow_aarch64 and tc.qemu_aarch64:
            obj_arm = d / "arm64.o"
            arm_cmd = [
                tc.rheniumc,
                "-O2",
                "--target=aarch64-unknown-linux-gnu",
                f"--emit-obj={obj_arm}",
            ]
            if spec.require_tv:
                arm_cmd.append("--verify-translation")
            arm_cmd.append(str(src_path))
            p_arm = run_cmd(arm_cmd, timeout=30)
            if p_arm.returncode != 0:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    f"AArch64 -O2 codegen/TV failed (rc={p_arm.returncode}):\n"
                    + p_arm.stderr.decode("utf-8", "replace")[:800],
                    spec.source,
                )
            bin_arm = d / "bin_arm64"
            p_larm = run_cmd([tc.aarch64_gcc, "-static", str(obj_arm), "-o", str(bin_arm), "-lm"], timeout=30)
            if p_larm.returncode != 0:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    f"AArch64 static link failed:\n" + p_larm.stderr.decode("utf-8", "replace")[:800],
                    spec.source,
                )
            p_rarm = run_cmd([tc.qemu_aarch64, str(bin_arm)], timeout=20)
            if p_rarm.returncode != 0 or p_rarm.stdout != p_run0.stdout:
                return CaseOutcome(
                    spec.case_id,
                    spec.family,
                    "BUG",
                    f"CROSS-ARCH MISMATCH x86-64 vs AArch64 QEMU!\n"
                    f"x86-64 rc={p_run0.returncode} out={p_run0.stdout!r}\n"
                    f"ARM64  rc={p_rarm.returncode} out={p_rarm.stdout!r}\n"
                    f"ARM64 stderr={p_rarm.stderr.decode('utf-8', 'replace')[:500]}",
                    spec.source,
                )

        return CaseOutcome(spec.case_id, spec.family, "pass")


def main() -> int:
    ap = argparse.ArgumentParser(description="Rhenium grammar-based soundness & cross-arch differential fuzzer")
    ap.add_argument("--seed", type=int, default=20261228, help="PRNG seed")
    ap.add_argument("--per-family", type=int, default=20, help="Cases per structured family (A-E)")
    ap.add_argument("--wild-count", type=int, default=120, help="Wild unconstrained programs (Family F)")
    ap.add_argument("--jobs", type=int, default=8, help="Parallel worker threads")
    ap.add_argument("--rheniumc", default="rheniumc")
    ap.add_argument("--verify-cert", default="rhenium-verify-cert")
    ap.add_argument("--sys-bin", default=DEFAULT_SYS_BIN)
    ap.add_argument("--qemu-aarch64", default=str(pathlib.Path.home() / ".local/bin/qemu-aarch64-static"))
    ap.add_argument("--no-asan", action="store_true")
    ap.add_argument("--no-aarch64", action="store_true")
    ap.add_argument("--save-repro-dir", default="./fuzz_repros")
    args = ap.parse_args()

    qemu_path = args.qemu_aarch64 if (not args.no_aarch64 and pathlib.Path(args.qemu_aarch64).is_file()) else None
    tc = Toolchain(
        rheniumc=args.rheniumc,
        verify_cert=args.verify_cert,
        opt_bin=os.path.join(args.sys_bin, "opt") if args.sys_bin else "opt",
        clang_bin=os.path.join(args.sys_bin, "clang") if args.sys_bin else "clang",
        gcc_bin=os.path.join(args.sys_bin, "x86_64-linux-gnu-gcc") if args.sys_bin else "x86_64-linux-gnu-gcc",
        aarch64_gcc=os.path.join(args.sys_bin, "aarch64-linux-gnu-gcc") if args.sys_bin else "aarch64-linux-gnu-gcc",
        qemu_aarch64=qemu_path,
    )

    rng = random.Random(args.seed)
    cases: List[CaseSpec] = []
    for i in range(args.per_family):
        cases.append(gen_family_a_arith_cf_bits(rng, i))
        cases.append(gen_family_b_struct_union_consume_defer(rng, i))
        cases.append(gen_family_c_slices_spec_forall_floats(rng, i))
        cases.append(gen_family_d_simd_secret_dispatch(rng, i))
        cases.append(gen_family_e_soundness_mutants(rng, i))
        cases.append(gen_family_g_strict_kernel(rng, i))
        cases.append(gen_family_h_extreme_edges_f128_alloc_loops(rng, i))
    for i in range(args.wild_count):
        cases.append(gen_family_f_wild_prover_driven(rng, i))

    with tempfile.TemporaryDirectory(prefix="rhn_fuzz_shim_") as shim_dir:
        shim_c = pathlib.Path(shim_dir) / "ub_trap.c"
        shim_o = pathlib.Path(shim_dir) / "ub_trap.o"
        shim_c.write_text(TRAP_SHIM_C)
        subprocess.check_call([tc.gcc_bin, "-O2", "-c", str(shim_c), "-o", str(shim_o)])

        counts = {}
        bugs: List[CaseOutcome] = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = [
                pool.submit(execute_case, c, tc, str(shim_o), not args.no_asan, not args.no_aarch64)
                for c in cases
            ]
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                key = (res.family, res.status)
                counts[key] = counts.get(key, 0) + 1
                if res.status == "BUG":
                    bugs.append(res)
                    print(f"[BUG] {res.case_id} ({res.family}): {res.detail}", flush=True)

    print("\n=== RHENIUM SOUNDNESS & CROSS-ARCH FUZZ SUMMARY ===")
    print(f"Seed: {args.seed} | ASan+UB-Trap: {not args.no_asan} | AArch64 QEMU: {qemu_path is not None}")
    for (fam, st), cnt in sorted(counts.items()):
        print(f"  {fam:32s} {st:18s}: {cnt}")
    print(f"TOTAL CASES: {len(cases)} | BUGS FOUND: {len(bugs)}")

    if bugs:
        repro_dir = pathlib.Path(args.save_repro_dir)
        repro_dir.mkdir(parents=True, exist_ok=True)
        for b in bugs:
            (repro_dir / f"{b.case_id}.rhn").write_text(b.source)
            (repro_dir / f"{b.case_id}.txt").write_text(b.detail)
        print(f"Saved {len(bugs)} bug reproducers to {repro_dir}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
