#!/usr/bin/env python3
"""The decoder census of the x86-64 prover pin, by form.

Usage: decode20-census.py ELF CENSUS_EXE [OUT_DIR]

Writes OUT_DIR/lengths.txt (each instruction's address and length, from `objdump -d -w`), runs
`decode-x64-prover-census ELF lengths.txt` (CENSUS_EXE), and groups each instruction it does not
accept by its form: objdump's mnemonic, the operand kinds in AT&T order and the encoding class.
Prints the totals line of the census, then one line per (status, form): the count, the number of
functions, the first address, its bytes and objdump's text. Exits 0 only when the census accepts
every instruction.
"""
import collections
import os
import re
import subprocess
import sys

elf, exe = sys.argv[1], sys.argv[2]
out = sys.argv[3] if len(sys.argv) > 3 else "."
os.makedirs(out, exist_ok=True)

line_re = re.compile(r"^\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*\t(.*)$")
dis = {}
with open(os.path.join(out, "lengths.txt"), "w") as f:
    for line in subprocess.run(["objdump", "-d", "-w", elf], capture_output=True, text=True,
                               check=True).stdout.splitlines():
        m = line_re.match(line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        bs = m.group(2).split()
        dis[addr] = (bs, m.group(3).split("#")[0].strip())
        f.write("0x%x %d\n" % (addr, len(bs)))


def enc_class(bs):
    i = 0
    pre = []
    while bs[i] in (0x66, 0xF2, 0xF3, 0xF0, 0x2E, 0x3E, 0x26, 0x36, 0x64, 0x65, 0x67):
        pre.append(bs[i])
        i += 1
    b = bs[i]
    pp = ["NP", "66", "F3", "F2"]
    if b == 0xC5:
        return "VEX.%s 0F pp=%s" % ("256" if bs[i + 1] & 4 else "128", pp[bs[i + 1] & 3])
    if b == 0xC4:
        mm = {1: "0F", 2: "0F38", 3: "0F3A"}.get(bs[i + 1] & 31, "?")
        return "VEX.%s %s pp=%s" % ("256" if bs[i + 2] & 4 else "128", mm, pp[bs[i + 2] & 3])
    if 0x40 <= b <= 0x4F:
        i += 1
        b = bs[i]
    p = " ".join("%02X" % x for x in pre) or "-"
    return ("legacy 0F" if b == 0x0F else "legacy 1-byte") + " prefixes " + p


def regw(r):
    if r in ("al", "bl", "cl", "dl", "sil", "dil", "spl", "bpl", "ah", "bh", "ch", "dh") or re.fullmatch(r"r\d+b", r):
        return 8
    if r in ("ax", "bx", "cx", "dx", "si", "di", "sp", "bp") or re.fullmatch(r"r\d+w", r):
        return 16
    if r.startswith("e") or re.fullmatch(r"r\d+d", r):
        return 32
    return 64


def opkinds(ops):
    parts, depth, cur = [], 0, ""
    for ch in ops:
        depth += (ch == "(") - (ch == ")")
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    kinds = []
    for p in (q.strip() for q in parts if q.strip()):
        if p.startswith("$"):
            kinds.append("imm")
        elif re.fullmatch(r"%[xyz]mm\d+", p):
            kinds.append(p[1:4])
        elif re.fullmatch(r"%\w+", p):
            kinds.append("r%d" % regw(p[1:]))
        elif "(" in p or ":" in p:
            kinds.append("m")
        else:
            kinds.append("rel")
    return ",".join(kinds)


def form(addr):
    if addr not in dis:
        return "(no objdump instruction at this address)"
    bs, text = dis[addr]
    t = text.split(None, 1)
    mn, ops = t[0], (t[1] if len(t) > 1 else "")
    while mn.split()[-1] in ("lock", "rep", "repz", "repnz", "data16", "cs") and ops:
        t2 = ops.split(None, 1)
        mn, ops = mn + " " + t2[0], (t2[1] if len(t2) > 1 else "")
    return "%s %s [%s]" % (mn, opkinds(ops.split("<")[0]), enc_class([int(x, 16) for x in bs] + [0] * 4))


run = subprocess.run([exe, elf, os.path.join(out, "lengths.txt")], capture_output=True, text=True)
with open(os.path.join(out, "census.tsv"), "w") as f:
    f.write(run.stdout)
groups = collections.Counter()
fns = collections.defaultdict(set)
first = {}
total = None
for line in run.stdout.splitlines():
    if line.startswith("TOTAL"):
        total = line
        continue
    cols = line.split("\t")
    status, addr = cols[0], (int(cols[1], 16) if cols[1].startswith("0x") else None)
    key = (status, form(addr) if addr is not None else "-")
    groups[key] += 1
    fns[key].add(cols[2] if len(cols) > 2 else "-")
    first.setdefault(key, (addr, cols[4:] if len(cols) > 4 else cols[3:]))
print(total or "TOTAL missing: " + run.stderr.strip())
for key, n in sorted(groups.items(), key=lambda kv: (kv[0][0], -kv[1])):
    addr, rest = first[key]
    bs, text = dis.get(addr, ([], "")) if addr is not None else ([], "")
    print("%s\t%d\t%d\t%s\t%s\t%s\t%s\t%s" % (key[0], n, len(fns[key]), key[1],
          hex(addr) if addr is not None else "-", " ".join(bs), text, " | ".join(rest)[:400]))
sys.exit(0 if run.returncode == 0 and not groups else 1)
