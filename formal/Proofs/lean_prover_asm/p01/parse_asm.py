#!/usr/bin/env python3
"""The pinned prover assembly as Lean programs, read without the ingestion.

Usage: parse_asm.py ASM NAMES FUNCTIONS OUT [--check-only]

ASM: the pinned `prover-x86v3clmul.s`. NAMES: `rustc_prover/ingest/prover-names.txt`. FUNCTIONS: the order of
`proverFunctions` (`StatementX64/Functions.lean`). Writes OUT/<Dir>/<Fn>.json (one directive per element: its Lean
term and its source line) and OUT/index.json (the functions in the spec's order).

It reads AT&T syntax by its own table of forms and fails on a form that the table does not have. It uses neither
`ingest_x64_prover`, nor Kraken's parser, nor `prover-x86_64.aligns`. An alignment that pads no byte has no place in
a Kraken program; which ones pad nothing is read from the object file that clang makes of ASM with a symbol before
and after each alignment.

Shared with the ingestion: the Lean types of the terms, the table NAMES of symbols, Lean names and cut labels, and
the rule that names local labels (`.LBB<n>_<k>` is `.L<Fn>_<k>`, `.Ltmp<k>` is `.L<Fn>_tmp<k>` if an instruction
names it and is dropped otherwise; <Fn> has the directory in front in `Std` and where two directories share a name).
"""
import collections
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

PIN = "643eaaae3eec256f1ad25cbf04b6f53c1f5418cd1f4f1f4310b4449fe56f724a"
W = {"b": ".W8", "w": ".W16", "l": ".W32", "q": ".W64"}
BITS = {".W8": 8, ".W16": 16, ".W32": 32, ".W64": 64}
LANE = {"b": ".W8", "w": ".W16", "d": ".W32", "q": ".W64"}
UNPACK = {"bw": ".W8", "wd": ".W16", "dq": ".W32", "qdq": ".W64"}
FP = {"s": ".W32", "d": ".W64"}
CC = {"o": "o", "no": "no", "b": "c", "ae": "nc", "e": "z", "ne": "nz", "be": "be", "a": "a", "s": "s", "ns": "ns",
      "p": "p", "np": "np", "l": "l", "ge": "ge", "le": "le", "g": "g"}

REGS = {}
for i, (r, h) in enumerate(zip(["rax", "rbx", "rcx", "rdx"], "abcd")):
    REGS |= {r: (r, ".W64"), "e" + r[1:]: (r, ".W32"), r[1:]: (r, ".W16"), h + "l": (r, ".W8"),
             h + "h": (None, ".W8")}
for r in ["rsi", "rdi", "rsp", "rbp"]:
    REGS |= {r: (r, ".W64"), "e" + r[1:]: (r, ".W32"), r[1:]: (r, ".W16"), r[1:] + "l": (r, ".W8")}
for n in range(8, 16):
    REGS |= {f"r{n}": (f"r{n}", ".W64"), f"r{n}d": (f"r{n}", ".W32"), f"r{n}w": (f"r{n}", ".W16"),
             f"r{n}b": (f"r{n}", ".W8")}


class Bad(Exception):
    pass


def need(c, why):
    if not c:
        raise Bad(why)


def num(s):
    v = int(s, 0)
    need(-2**63 <= v < 2**64, f"number {s}")
    v = v - 2**64 if v >= 2**63 else v
    return f"(.int64 ({v}))" if v < 0 else f"(.int64 {v})"


IDENT = r"[A-Za-z_.$][A-Za-z0-9_.$@]*"


def lab(s):
    need(re.fullmatch(IDENT, s), f"label {s}")
    return f'(.label "{s}")'


def const(s):
    if re.fullmatch(r"-?(0x[0-9a-f]+|\d+)", s):
        return num(s)
    m = re.fullmatch(rf"({IDENT})(?:([+-])(\d+))?", s)
    need(m, f"constant {s}")
    if not m[2]:
        return lab(m[1])
    return f"(.{'add' if m[2] == '+' else 'sub'} {lab(m[1])} {num(m[3])})"


def split_ops(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        depth += (ch == "(") - (ch == ")")
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


class Op:
    """One operand: kind `r` (general register), `v` (vector register), `m` (memory), `i` (immediate), `l` (label)."""

    def __init__(self, s):
        self.s = s
        if s.startswith("$"):
            self.k, self.t = "i", const(s[1:])
        elif s.startswith("%"):
            n = s[1:]
            if n in REGS:
                r, self.w = REGS[n]
                self.k, self.t = "r", f"(.low .{r} {self.w})" if r else f".{n}"
            else:
                m = re.fullmatch(r"([xyz])mm(\d+)", n)
                need(m and int(m[2]) < 32, f"register {s}")
                self.k, self.w = "v", {"x": ".W128", "y": ".W256", "z": ".W512"}[m[1]]
                self.t = f"(.{m[1]}mm .mm{m[2]})"
        elif s.endswith(")"):
            self.k = "m"
            disp, _, inner = s[:-1].partition("(")
            parts = [p.strip() for p in inner.split(",")]
            need(len(parts) <= 3, f"address {s}")
            base = "none"
            if parts[0] == "%rip":
                need(len(parts) == 1 and disp, f"address {s}")
                self.t = f"(.mk (some .rip) none (.sub {const(disp)} .after_current_instruction))"
                return
            if parts[0]:
                r, w = REGS[parts[0][1:]]
                need(w == ".W64", f"address {s}")
                base = f"(some (.reg .{r}))"
            idx = "none"
            if len(parts) > 1:
                r, w = REGS[parts[1][1:]]
                sc = {"1": ".W8", "2": ".W16", "4": ".W32", "8": ".W64"}[parts[2] if len(parts) == 3 else "1"]
                need(w == ".W64" and r != "rsp", f"address {s}")
                idx = f"(some (.mk .{r} {sc}))"
            self.t = f"(.mk {base} {idx} {const(disp) if disp else num('0')})"
        else:
            self.k, self.t = "l", s

    def rm(self, w):
        """As a `RegOrMem w`."""
        if self.k == "r":
            need(self.w == w, f"width of {self.s}")
            return f"(.reg {self.t})"
        need(self.k == "m", f"operand {self.s}")
        return f"(.mem {self.t})"

    def reg(self, w):
        need(self.k == "r" and self.w == w, f"register {self.s}")
        return self.t

    def any(self, w):
        """As an `Operand w`."""
        return f"(.imm {self.t})" if self.k == "i" else f"(.regOrMem {self.rm(w)})"

    def imm(self):
        need(self.k == "i", f"immediate {self.s}")
        return self.t

    def vec(self, w):
        need(self.k == "v" and self.w == w, f"vector register {self.s}")
        return self.t

    def vm(self, w):
        """As an `AvxRegOrMem w`."""
        return f"(.avx {self.vec(w)})" if self.k == "v" else f"(.mem {self.mem()})"

    def mem(self):
        need(self.k == "m", f"memory {self.s}")
        return self.t


def gi(w, op):
    return f"(.instr (.regular .W64 {w} {op}))"


def ai(w, op):
    return f"(.instr (.avx .W64 {w} {op}))"


TWO = "mov add adc sub sbb cmp test and or xor bt bts btr btc".split()
ONE = "neg inc dec not mul div idiv".split()
SHIFT = "shl shr sar rol ror".split()
RMREG = "tzcnt lzcnt bsf bsr popcnt blsr".split()
VMOVE = "vmovups vmovaps vmovdqa vmovdqu vmovupd vmovapd vmovntdq".split()
V3 = "vpand vpandn vpor vpxor vpshufb vpermd vpsadbw vpmuludq vsubpd".split()
V3I = "vpalignr vpclmulqdq vperm2i128 vperm2f128".split()
VRI = "vpermq vpermpd vpshufd vpsrldq".split()
SD = "vaddsd vsubsd vmulsd vdivsd".split()
PLAIN = {"retq": "ret", "ud2": "ud2", "pause": "pause"}


def count(o):
    if o.k == "r":
        need(o.s == "%cl", f"count {o.s}")
        return ".cl"
    return f"(.imm8 {o.imm()})"


def width(ops):
    """The width of a vector operation: that of its last vector register."""
    ws = [o.w for o in ops if o.k == "v"]
    need(ws, "no vector register")
    return ws[-1]


def instr(mn, rest):
    if mn == "lock":
        mn, _, rest = rest.replace("\t", " ").partition(" ")
        ops = [Op(s) for s in split_ops(rest)]
        m = re.fullmatch(r"(inc|dec|xadd|cmpxchg)([bwlq])", mn)
        need(m, f"lock {mn}")
        w = W[m[2]]
        if m[1] in ("inc", "dec"):
            return gi(w, f"(.lock .{m[1]} {ops[0].mem()})")
        return gi(w, f"(.lock (.{m[1]} {ops[0].reg(w)}) {ops[1].mem()})")
    if mn == "rep":  # `rep bsf` is `tzcnt`'s encoding
        mn, _, rest = rest.replace("\t", " ").partition(" ")
        m = re.fullmatch(r"bsf([lq])", mn)
        need(m, f"rep {mn}")
        mn = "tzcnt" + m[1]
    if mn in PLAIN:
        need(not rest, mn)
        return gi(".W64", "." + PLAIN[mn])
    if mn == "sfence":
        return gi(".W64", "(.fence .s)")
    if mn == "vzeroupper":
        return ai(".W128", ".vzeroupper")
    if mn in ("callq", "jmpq", "jmp"):
        o = "call" if mn == "callq" else "jmp"
        if rest.startswith("*"):
            t = Op(rest[1:])
            return gi(".W64", f"(.{o} (.{'reg' if t.k == 'r' else 'mem'} {t.reg('.W64') if t.k == 'r' else t.mem()}))")
        return gi(".W64", f"(.{o} (.rel (.sub {lab(rest)} .after_current_instruction)))")
    if mn[0] == "j" and mn[1:] in CC:
        need(re.fullmatch(IDENT, rest), rest)
        return gi(".W64", f'(.jcc .{CC[mn[1:]]} "{rest}")')
    ops = [Op(s) for s in split_ops(rest)]
    if mn[0] != "v":
        return scalar(mn, ops)
    return vector(mn, ops)


def scalar(mn, ops):
    n = len(ops)
    if mn.startswith("set") and mn[3:] in CC:
        return gi(".W8", f"(.setcc .{CC[mn[3:]]} {ops[0].rm('.W8')})")
    if mn == "movabsq":
        return gi(".W64", f"(.mov {ops[1].rm('.W64')} {ops[0].any('.W64')})")
    m = re.fullmatch(r"mov([sz])([bwl])([wlq])", mn)
    if m:
        a, b = W[m[2]], W[m[3]]
        need(BITS[a] < BITS[b], mn)
        return gi(b, f"(.mov{m[1]}x (w' := {a}) {ops[1].rm(b)} {ops[0].rm(a)})")
    m = re.fullmatch(r"cmov(" + "|".join(sorted(CC, key=len, reverse=True)) + r")([wlq])", mn)
    if m:
        w = W[m[2]]
        return gi(w, f"(.cmovcc .{CC[m[1]]} {ops[1].reg(w)} {ops[0].rm(w)})")
    s, w = mn[:-1], W.get(mn[-1])
    need(w, f"mnemonic {mn}")
    if s in TWO and n == 2:
        return gi(w, f"(.{s} {ops[1].rm(w)} {ops[0].any(w)})")
    if s in ONE and n == 1:
        return gi(w, f"(.{s} {ops[0].rm(w)})")
    if s in SHIFT and n in (1, 2):  # one operand: by one
        c = count(ops[0]) if n == 2 else f"(.imm8 {num('1')})"
        return gi(w, f"(.{s} {ops[-1].rm(w)} {c})")
    if s in ("shld", "shrd") and n == 3:
        return gi(w, f"(.{s} {ops[2].rm(w)} {ops[1].reg(w)} {count(ops[0])})")
    if s in RMREG and n == 2:
        return gi(w, f"(.{s} {ops[1].reg(w)} {ops[0].rm(w)})")
    if s == "imul" and n == 2:
        return gi(w, f"(.imul none {ops[1].rm(w)} {ops[0].any(w)})")
    if s == "imul" and n == 3:
        need(ops[2].k == "r", mn)
        return gi(w, f"(.imul (some {ops[2].rm(w)}) {ops[1].rm(w)} {ops[0].any(w)})")
    if s == "lea":
        return gi(w, f"(.lea {ops[1].reg(w)} {ops[0].mem()})")
    if s == "push":
        return gi(w, f"(.push {ops[0].any(w)})")
    if s == "pop":
        return gi(w, f"(.pop {ops[0].rm(w)})")
    if s == "bswap":
        return gi(w, f"(.bswap {ops[0].reg(w)})")
    if s == "xchg":
        need(ops[0].k == "r", mn)
        return gi(w, f"(.xchg {ops[1].rm(w)} {ops[0].reg(w)})")
    if s == "rorx":
        return gi(w, f"(.rorx {ops[2].reg(w)} {ops[1].rm(w)} {ops[0].imm()})")
    if s in ("shlx", "shrx", "sarx", "bzhi"):
        return gi(w, f"(.{s} {ops[2].reg(w)} {ops[1].rm(w)} {ops[0].reg(w)})")
    if s in ("andn", "pdep", "pext"):
        return gi(w, f"(.{s} {ops[2].reg(w)} {ops[1].reg(w)} {ops[0].rm(w)})")
    if s == "mulx":  # AT&T: source, low, high
        return gi(w, f"(.mulx {ops[2].reg(w)} {ops[1].reg(w)} {ops[0].rm(w)})")
    raise Bad(f"form {mn} with {n} operands")


def vector(mn, ops):
    n = len(ops)
    if mn in ("vmovd", "vmovq"):
        g = W["l" if mn == "vmovd" else "q"]
        a, b = ops
        if a.k == "v" and b.k == "v":
            need(mn == "vmovq", mn)
            return ai(".W128", f"(.vmovq {b.vec('.W128')} {a.vec('.W128')})")
        if b.k == "v":
            return ai(".W128", f"(.vmovIn {g} {b.vec('.W128')} {a.rm(g)})")
        return ai(".W128", f"(.vmovOut {g} {b.rm(g)} {a.vec('.W128')})")
    if mn in ("vmovsd", "vmovss"):
        g = FP[mn[-1]]
        if n == 3:
            return ai(".W128", f"(.vmovsMerge {g} {ops[2].vec('.W128')} {ops[1].vec('.W128')} {ops[0].vec('.W128')})")
        if ops[1].k == "v":
            return ai(".W128", f"(.vmovsLoad {g} {ops[1].vec('.W128')} {ops[0].mem()})")
        return ai(".W128", f"(.vmovsStore {g} {ops[1].mem()} {ops[0].vec('.W128')})")
    if mn == "vmovlps" and n == 2:
        return ai(".W128", f"(.vmovlpsStore {ops[1].mem()} {ops[0].vec('.W128')})")
    m = re.fullmatch(r"vmovmskp([sd])", mn)
    if m or mn == "vpmovmskb":
        w = width(ops)
        return ai(w, f"(.vmovmsk {FP[m[1]] if m else '.W8'} {ops[1].reg('.W32')} {ops[0].vec(w)})")
    if mn in ("vextracti128", "vextractf128"):
        w = ops[1].w
        return ai(w, f"(.{mn} {ops[2].vm('.W128')} {ops[1].vm(w)} {ops[0].imm()})")
    m = re.fullmatch(r"vpextr([bwdq])", mn)
    if m or mn == "vextractps":
        lane = LANE[m[1]] if m else None
        dw = ops[2].w if ops[2].k == "r" else (lane or ".W32")
        c = f".vpextr {lane}" if m else ".vextractps"
        return ai(".W128", f"({c} (dw := {dw}) {ops[2].rm(dw)} {ops[1].vec('.W128')} {ops[0].imm()})")
    m = re.fullmatch(r"vpinsr([bwdq])", mn)
    if m:
        sw = ops[1].w if ops[1].k == "r" else LANE[m[1]]
        return ai(".W128", f"(.vpinsr {LANE[m[1]]} (sw := {sw}) {ops[3].vec('.W128')} {ops[2].vec('.W128')} "
                           f"{ops[1].rm(sw)} {ops[0].imm()})")
    if mn == "vcvttsd2si":
        return ai(".W128", f"(.vcvttsd2si {ops[1].w} {ops[1].reg(ops[1].w)} {ops[0].vm('.W128')})")
    if mn in SD:
        return ai(".W128", f"(.{mn} {ops[2].vec('.W128')} {ops[1].vec('.W128')} {ops[0].vm('.W128')})")
    if mn == "vroundsd":
        return ai(".W128", f"(.vroundsd {ops[3].vec('.W128')} {ops[2].vec('.W128')} {ops[1].vm('.W128')} "
                           f"{ops[0].imm()})")
    if mn == "vucomisd":
        return ai(".W128", f"(.vucomisd {ops[1].vec('.W128')} {ops[0].vm('.W128')})")
    w = width(ops)
    d = ops[-1]
    if mn in VMOVE and n == 2:
        return ai(w, f"(.{mn} {d.vm(w)} {ops[0].vm(w)})")
    if mn == "vptest":
        return ai(w, f"(.vptest {d.vm(w)} {ops[0].vm(w)})")
    if mn in ("vmovddup", "vphminposuw"):
        need(w == ".W128", mn)
        return ai(w, f"(.{mn} {d.vm(w)} {ops[0].vm(w)})")
    if mn in ("vbroadcasti128", "vbroadcastsd"):
        return ai(w, f"(.{mn} {d.vm(w)} {ops[0].vm('.W128')})")
    m = re.fullmatch(r"vpbroadcast([bwdq])", mn)
    if m:
        return ai(w, f"(.vpbroadcast {LANE[m[1]]} {d.vm(w)} {ops[0].vm('.W128')})")
    m = re.fullmatch(r"vpmov([sz])x([bwd])([wdq])", mn)
    if m:
        a, b = LANE[m[2]], LANE[m[3]]
        vb = {".W128": 128, ".W256": 256, ".W512": 512}[w]
        sw = ".W128" if vb // BITS[b] * BITS[a] <= 128 else ".W256"
        return ai(w, f"(.vpmov{m[1]}x {a} {b} (sw := {sw}) {d.vec(w)} {ops[0].vm(sw)})")
    m = re.fullmatch(r"vpmaskmov([dq])", mn)
    if m:
        if d.k == "v":
            return ai(w, f"(.vpmaskmovLoad {LANE[m[1]]} {d.vec(w)} {ops[1].vec(w)} {ops[0].mem()})")
        return ai(w, f"(.vpmaskmovStore {LANE[m[1]]} {d.mem()} {ops[1].vec(w)} {ops[0].vec(w)})")
    if mn in ("vinserti128", "vinsertf128"):
        return ai(w, f"(.{mn} {d.vm(w)} {ops[2].vm(w)} {ops[1].vm('.W128')} {ops[0].imm()})")
    m = re.fullmatch(r"vblendvp([sd])", mn)
    if m:
        return ai(w, f"(.vblendvp {FP[m[1]]} {d.vm(w)} {ops[2].vm(w)} {ops[1].vm(w)} {ops[0].vec(w)})")
    if n == 3 and ops[0].k != "i":
        a, b = ops[1], ops[0]
        name = None
        if mn in V3 or mn == "vmovlhps":
            name = f".{mn}"
        for pat, tab, c in ((r"vpunpckl(bw|wd|dq|qdq)", UNPACK, ".vpunpckl"),
                            (r"vpunpckh(bw|wd|dq|qdq)", UNPACK, ".vpunpckh"),
                            (r"vpackss(wb|dw)", {"wb": ".W8", "dw": ".W16"}, ".vpackss"),
                            (r"vpackus(wb|dw)", {"wb": ".W8", "dw": ".W16"}, ".vpackus"),
                            (r"vpadd([bwdq])", LANE, ".vpadd"), (r"vpsub([bwdq])", LANE, ".vpsub"),
                            (r"vpcmpeq([bwdq])", LANE, ".vpcmpeq"), (r"vpcmpgt([bwdq])", LANE, ".vpcmpgt"),
                            (r"vpmaxu([bwd])", LANE, ".vpmaxu"), (r"vpminu([bwd])", LANE, ".vpminu"),
                            (r"vpmull([wd])", LANE, ".vpmull"), (r"vpsllv([dq])", LANE, ".vpsllv"),
                            (r"vpsrlv([dq])", LANE, ".vpsrlv"), (r"vandp([sd])", FP, ".vandp"),
                            (r"vxorp([sd])", FP, ".vxorp"), (r"vunpcklp([sd])", FP, ".vunpcklp"),
                            (r"vunpckhp([sd])", FP, ".vunpckhp")):
            m = re.fullmatch(pat, mn)
            if m:
                name = f"{c} {tab[m[1]]}"
        need(name, f"form {mn} with 3 operands")
        return ai(w, f"({name} {d.vm(w)} {a.vm(w)} {b.vm(w)})")
    if n == 3:
        m = re.fullmatch(r"vps(ll|rl|ra)([wdq])", mn)
        if m:
            return ai(w, f"(.vps{m[1]} {LANE[m[2]]} {d.vm(w)} {ops[1].vm(w)} (.imm8 {ops[0].imm()}))")
        need(mn in VRI, f"form {mn} with an immediate")
        return ai(w, f"(.{mn} {d.vm(w)} {ops[1].vm(w)} {ops[0].imm()})")
    if n == 4:
        a, b, i = ops[2], ops[1], ops[0].imm()
        name = f".{mn}" if mn in V3I else None
        for pat, tab, c in ((r"vpblend([wd])", LANE, ".vpblend"), (r"vblendp([sd])", FP, ".vblendp"),
                            (r"vshufp([sd])", FP, ".vshufp")):
            m = re.fullmatch(pat, mn)
            if m:
                name = f"{c} {tab[m[1]]}"
        need(name, f"form {mn} with 4 operands")
        return ai(w, f"({name} {d.vm(w)} {a.vm(w)} {b.vm(w)} {i})")
    raise Bad(f"form {mn} with {n} operands")


# ---------------------------------------------------------------------------------------------------------------

def label_of(s):
    m = re.fullmatch(r"([A-Za-z0-9_.$]+):", s)
    return m[1] if m else None


def padding(lines):
    """For each line of a `.p2align`, the bytes clang's layout pads there."""
    out = []
    for i, l in enumerate(lines):
        if l.strip().startswith(".p2align"):
            out += [f"p01pad.b{i}:", l, f"p01pad.a{i}:"]
        else:
            out.append(l)
    with tempfile.TemporaryDirectory() as tmp:
        src, obj = os.path.join(tmp, "a.s"), os.path.join(tmp, "a.o")
        open(src, "w", encoding="utf-8").write("\n".join(out))
        subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-c", src, "-o", obj], check=True)
        nm = subprocess.run(["llvm-nm", obj], capture_output=True, text=True, check=True).stdout
    at = {}
    for l in nm.splitlines():
        m = re.fullmatch(r"([0-9a-f]+) \S (p01pad\.[ab]\d+)", l.strip())
        if m:
            at[m[2]] = int(m[1], 16)
    return {i: at[f"p01pad.a{i}"] - at[f"p01pad.b{i}"] for i, l in enumerate(lines) if l.strip().startswith(".p2align")}


def function(lines, start, sym, prefix, cut, pads):
    """The directives of one function: pairs of a Lean term and a source line."""
    kept, end, done = [], False, False
    for i in range(start, len(lines)):
        s = re.split(r"#", lines[i], maxsplit=1)[0].strip().replace("\t", " ")
        if s.startswith(".Lfunc_end"):
            end = True
            break
        need(i == start or not (label_of(s) and not s.startswith(".")), f"{sym}: next symbol before its end")
        if not s or re.match(r"\.(cfi_\w+|loc|file)\b", s):
            continue
        if s.startswith(".p2align"):
            m = re.fullmatch(r"\.p2align (\d+)", s)
            need(m, s)
            if pads[i]:
                kept.append((i, "align", 2 ** int(m[1])))
        elif label_of(s):
            kept.append((i, "label", label_of(s)))
        else:
            need(s[0] != ".", f"{sym}: directive {s}")
            kept.append((i, "instr", s))
        if cut and s == cut + ":":
            done = True
            break
    need(done if cut else end, f"{sym}: no end")
    named = {t for _, k, s in kept if k == "instr" for t in re.findall(r"\.L[A-Za-z0-9_.$]*", s)}
    ren = {}
    for _, k, s in kept:
        if k == "label" and s.startswith(".L"):
            m = re.fullmatch(r"\.LBB\d+_(\w+)", s)
            t = re.fullmatch(r"\.Ltmp(\d+)", s)
            need(m or t or s.startswith(".Lfunc_begin"), f"{sym}: label {s}")
            need(s not in ren, f"{sym}: label {s} twice")
            ren[s] = f".L{prefix}_{m[1]}" if m else f".L{prefix}_tmp{t[1]}" if t and s in named else None
            need(ren[s] or s not in named, f"{sym}: {s} is named")
    out = []
    for i, k, s in kept:
        if k == "align":
            out.append((f"(.align {s} (some 0x90))", i + 1))
        elif k == "label":
            s = ren.get(s, s)
            if s:
                out.append((f'(.label "{s}")', i + 1))
        else:
            s = re.sub(r"\.L[A-Za-z0-9_.$]*", lambda m: ren.get(m[0], m[0]), s)
            mn, _, rest = s.partition(" ")
            try:
                out.append((instr(mn, rest.strip()), i + 1))
            except (Bad, KeyError, IndexError, ValueError) as e:
                raise Bad(f"{sym}: line {i + 1}: {s}: {e!r}") from e
    return out


def main():
    asm, names, functions, out = sys.argv[1:5]
    data = open(asm, "rb").read()
    need(hashlib.sha256(data).hexdigest() == PIN, "the assembly is not the pin")
    lines = data.decode().split("\n")
    rows = [l.split() for l in open(names, encoding="utf-8") if not l.startswith("#")]
    dirs = collections.defaultdict(set)
    for r in rows:
        if r[2] != "Std":
            dirs[r[1]].add(r[2])
    info = {(r[2], r[1]): (r[0], r[4] if len(r) > 4 else None) for r in rows if r[3] == "1"}
    order = re.findall(r"\(ProverX64V3Clmul\.(\w+)\.(\w+)\.entryLabel,", open(functions, encoding="utf-8").read())
    need(len(order) == len(set(order)) and set(order) == set(info), "the spec's functions are not the table's")
    start = {}
    for i, l in enumerate(lines):
        if label_of(l) and l[0] != ".":
            need(l[:-1] not in start, f"{l} twice")
            start[l[:-1]] = i
    pads = padding(lines)
    index, n = [], 0
    for d, f in order:
        sym, cut = info[(d, f)]
        prefix = f if cut else d + f if d == "Std" or len(dirs[f]) > 1 else f
        prog = function(lines, start[sym], sym, prefix, cut, pads)
        os.makedirs(os.path.join(out, d), exist_ok=True)
        json.dump(prog, open(os.path.join(out, d, f + ".json"), "w"))
        k = sum(t.startswith("(.instr") for t, _ in prog)
        n += k
        index.append({"dir": d, "fn": f, "sym": sym, "directives": len(prog), "instructions": k})
    json.dump(index, open(os.path.join(out, "index.json"), "w"), indent=0)
    print(f"{len(index)} functions, {sum(x['directives'] for x in index)} directives, {n} instructions")


if __name__ == "__main__":
    try:
        main()
    except Bad as e:
        sys.exit(f"parse_asm.py: {e}")
