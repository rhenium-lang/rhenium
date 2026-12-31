#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Audit LLVM backend identity, IR/disassembly parity, alignment, A/A identity, and zero traps."""

import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

KERNELS = [
    "crc32_scalar",
    "adler32_scalar",
    "png_paeth_unfilter",
    "base64_decode",
    "utf8_validate",
    "binary_search",
]

FORBIDDEN_IR = re.compile(
    r"llvm\.trap|llvm\.ubsantrap|@abort\b|@__assert_fail\b|rhenium_abort|rhenium_panic"
)
FORBIDDEN_ASM = re.compile(
    r"\bud2\b|\babort\b|__assert_fail|rhenium_abort|rhenium_panic"
)
VEC_REGS = re.compile(r"%(xmm|ymm|zmm)[0-9]+")
COND_JUMPS = re.compile(r"\b(je|jne|jg|jge|jl|jle|ja|jae|jb|jbe|js|jns|jo|jno)\b")
CMOV_INSNS = re.compile(r"\bcmov[a-z]+\b")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_out(cmd: list[str]) -> str:
    return subprocess.check_output(cmd, text=True, stderr=subprocess.STDOUT)


def parse_func_disasm(obj: Path, sym: str) -> tuple[bool, int, list[str]]:
    nm_out = run_out(["nm", "-S", "--defined-only", str(obj)])
    found = False
    size_bytes = 0
    for line in nm_out.splitlines():
        parts = line.split()
        if len(parts) >= 4 and parts[3] == sym:
            found = True
            size_bytes = int(parts[1], 16)
            break
    if not found:
        return False, 0, []
    asm = run_out(["llvm-objdump", "-d", "--no-show-raw-insn", f"--disassemble-symbols={sym}", str(obj)])
    insns = [ln.strip() for ln in asm.splitlines() if re.match(r"^\s*[0-9a-f]+:", ln)]
    return True, size_bytes, insns


def extract_text_bytes(obj: Path) -> bytes:
    out = run_out(["llvm-objdump", "-s", "-j", ".text", str(obj)])
    raw = bytearray()
    for ln in out.splitlines():
        m = re.match(r"^\s*[0-9a-f]+\s+((?:[0-9a-f]{2,8}\s+){1,4})", ln)
        if m:
            raw.extend(bytes.fromhex(m.group(1).replace(" ", "")))
    return bytes(raw)


def inspect_ir_sig(ll_path: Path, sym: str) -> tuple[bool, int, str, list[str]]:
    text = ll_path.read_text()
    forbidden = FORBIDDEN_IR.findall(text)
    triple = ""
    for line in text.splitlines():
        if line.startswith('target triple = "'):
            triple = line.split('"')[1]
            break
    for line in text.splitlines():
        if line.startswith("define ") and f"@{sym}(" in line:
            return True, line.count("noalias"), triple, forbidden
    return False, 0, triple, forbidden


def main() -> int:
    if len(sys.argv) < 2:
        print(f"Usage: {sys.argv[0]} <build_dir>", file=sys.stderr)
        return 2

    bdir = Path(sys.argv[1])
    failed = False

    print("=== Backend Identity ===")
    llvm_lib = os.environ.get("RHENIUM_LLVM_LIBRARY", "")
    rhn_llvm_sha = None
    if llvm_lib:
        p = Path(llvm_lib)
        if not p.exists():
            print(f"ERROR: RHENIUM_LLVM_LIBRARY does not exist: {llvm_lib}")
            failed = True
        else:
            real = p.resolve()
            rhn_llvm_sha = sha256_file(real)
            print(f"RHENIUM_LLVM_LIBRARY : {real} (sha256={rhn_llvm_sha})")
    else:
        print("RHENIUM_LLVM_LIBRARY : (unset; backend SHA-256 parity not pinned)")

    clang_bin = shutil.which(os.environ.get("CLANG", "clang")) or os.environ.get("CLANG", "clang")
    clang_llvm_sha = None
    if shutil.which("ldd") and Path(clang_bin).exists():
        clang_ldd = run_out(["ldd", clang_bin])
        for ln in clang_ldd.splitlines():
            if "libLLVM" in ln:
                parts = ln.split("=>")
                if len(parts) == 2:
                    p = Path(parts[1].strip().split()[0]).resolve()
                    if p.exists():
                        clang_llvm_sha = sha256_file(p)
                        print(f"Clang libLLVM        : {p} (sha256={clang_llvm_sha})")
    if rhn_llvm_sha and clang_llvm_sha:
        if rhn_llvm_sha != clang_llvm_sha:
            print("ERROR: RHENIUM_LLVM_LIBRARY SHA-256 does NOT match Clang's libLLVM!")
            failed = True
        else:
            print("Backend libLLVM match: PASS (identical SHA-256)")
    elif rhn_llvm_sha and not clang_llvm_sha:
        print("WARNING: Could not determine Clang's libLLVM via ldd (statically linked?)")

    print("\n=== Codegen & Zero-Trap Audit ===")
    print(
        f"{'Kernel':<20} {'Rhn noalias':>11} {'Clg noalias':>11} "
        f"{'Rhn B/ins/jcc/cmv':>18} {'Clg B/ins/jcc/cmv':>18} "
        f"{'Rhn vec':>7} {'Clg vec':>7} {'Traps':>6}"
    )
    print("-" * 106)

    for k in KERNELS:
        rhn_ll = bdir / "rhenium" / f"{k}.ll"
        clg_ll = bdir / "clang" / f"{k}.ll"
        rhn_o = bdir / "rhenium" / f"{k}.o"
        clg_o = bdir / "clang" / f"{k}.o"
        aa_o = bdir / "aa" / f"{k}.o"

        rhn_ok, rhn_na, rhn_triple, rhn_forb_ir = inspect_ir_sig(rhn_ll, f"rhn_{k}")
        clg_ok, clg_na, clg_triple, clg_forb_ir = inspect_ir_sig(clg_ll, f"c_clang_{k}")

        r_found, r_sz, r_ins = parse_func_disasm(rhn_o, f"rhn_{k}")
        c_found, c_sz, c_ins = parse_func_disasm(clg_o, f"c_clang_{k}")

        r_asm = "\n".join(r_ins)
        c_asm = "\n".join(c_ins)
        r_forb_asm = FORBIDDEN_ASM.findall(r_asm)
        c_forb_asm = FORBIDDEN_ASM.findall(c_asm)

        r_jcc = len(COND_JUMPS.findall(r_asm))
        c_jcc = len(COND_JUMPS.findall(c_asm))
        r_cmv = len(CMOV_INSNS.findall(r_asm))
        c_cmv = len(CMOV_INSNS.findall(c_asm))

        r_vec = sorted(set(m.group(1) for m in VEC_REGS.finditer(r_asm)))
        c_vec = sorted(set(m.group(1) for m in VEC_REGS.finditer(c_asm)))
        r_vec_str = ",".join(r_vec) if r_vec else "none"
        c_vec_str = ",".join(c_vec) if c_vec else "none"

        undef = [
            ln.strip()
            for ln in run_out(["nm", "--undefined-only", str(rhn_o)]).splitlines()
            if ln.strip()
        ]

        aa_same = extract_text_bytes(clg_o) == extract_text_bytes(aa_o) if aa_o.exists() else False

        traps = len(rhn_forb_ir) + len(clg_forb_ir) + len(r_forb_asm) + len(c_forb_asm) + len(undef)
        if (
            not rhn_ok
            or not clg_ok
            or not r_found
            or not c_found
            or traps > 0
            or rhn_na != clg_na
            or rhn_triple != clg_triple
            or not aa_same
        ):
            failed = True

        print(
            f"{k:<20} {rhn_na:>11} {clg_na:>11} "
            f"{r_sz:>4}/{len(r_ins):>3}/{r_jcc:>2}/{r_cmv:>2}     "
            f"{c_sz:>4}/{len(c_ins):>3}/{c_jcc:>2}/{c_cmv:>2}     "
            f"{r_vec_str:>7} {c_vec_str:>7} {traps:>6}"
        )
        if not rhn_ok or not clg_ok or not r_found or not c_found:
            print(f"  ERROR in {k}: missing definition (ir={rhn_ok}/{clg_ok}, obj={r_found}/{c_found})")
        if traps > 0:
            print(f"  ERROR in {k}: rhn_ir={rhn_forb_ir} clg_ir={clg_forb_ir} asm={r_forb_asm}/{c_forb_asm} undef={undef}")
        if rhn_na != clg_na:
            print(f"  ERROR in {k}: noalias mismatch (rhenium={rhn_na}, clang={clg_na})")
        if rhn_triple != clg_triple:
            print(f"  ERROR in {k}: target triple mismatch (rhenium={rhn_triple}, clang={clg_triple})")
        if not aa_same:
            print(f"  ERROR in {k}: Clang A/A .text does not match Clang primary .text!")

    # Verify all 24 linked symbols exist with distinct 64-byte-aligned addresses.
    bench_bin = bdir / "bench_kernels"
    if not bench_bin.exists():
        print(f"\nERROR: Missing linked binary {bench_bin}")
        failed = True
    else:
        sym_addrs: dict[str, int] = {}
        for ln in run_out(["nm", "--defined-only", str(bench_bin)]).splitlines():
            parts = ln.split()
            if len(parts) >= 3:
                sym_addrs[parts[2]] = int(parts[0], 16)
        seen_addrs: set[int] = set()
        missing = []
        misaligned = []
        aliased = []
        for k in KERNELS:
            for pfx in ("rhn_", "c_clang_", "c_aa_", "c_gcc_"):
                sym = pfx + k
                if sym not in sym_addrs:
                    missing.append(sym)
                else:
                    addr = sym_addrs[sym]
                    if (addr % 64) != 0:
                        misaligned.append((sym, hex(addr)))
                    if addr in seen_addrs:
                        aliased.append((sym, hex(addr)))
                    seen_addrs.add(addr)
        if missing or misaligned or aliased:
            print(f"\nERROR in {bench_bin}: missing={missing} misaligned={misaligned} aliased={aliased}")
            failed = True
        else:
            print(f"\nLinked symbol check ({bench_bin}): PASS (24 distinct, 64-byte-aligned kernel symbols; A/A .text exact)")

    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
