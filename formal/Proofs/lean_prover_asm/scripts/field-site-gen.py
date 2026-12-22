#!/usr/bin/env python3
"""Writes a Lean module for each inlined `F192 * F192` and `F192x4 * F192x4` product of the pinned assembly.

`field-sites.py` finds the product sites of `prover-x86v3clmul.s`. For each reduced single product of the shapes
`E mul` and `F192x4 mul`, this script:

1. cuts the site's program from the assembly: the lines of the site's data flow, the instructions above them that
   build their operands (up to a label, a jump, a memory access or another site), and the stores of the result;
2. runs the program on symbolic values (the `xor` sums of the registers and stack slots it reads before it writes
   them) to find the operands of each carry-less product;
3. finds which coefficient form (`a.c0`, `b.c1 ^^^ b.c2`, ...) each input holds, as the solution of the linear
   systems that make the six products Karatsuba's: `c0 c0'`, `c1 c1'`, `c2 c2'` and the three sums;
4. runs the program on random values with those forms, and keeps the mapping whose result is the product (the
   reference is the model of `FieldE/Model.lean`, written again here); the registers or slots that hold the result
   come out of this run too;
5. writes the module of `FieldLanes64/Sites/`: the program, the mapping as hypotheses, and one `field_e` or
   `field_x4` call.

An `E` site that adds the product into a value it reads (an accumulator `c`, its three qwords in registers or memory,
or its low two with a high coefficient of zero) is stated as `c + a * b`. Two `F192x4` sites whose programs interleave are one program (`field_x4p`), and so is one
`F192x4` site that loads a slot it stored; there a factor's coefficient may be read as the `xor` of two inputs (one
of them a value of its own, an atom `e i`), and a result the program adds inputs to is stated as their sum with the
product's coefficient. Two interleaved `F192x4` sites whose factors' coefficients are gathered lane by lane from
an array of `F192`s (`vpermq`, `vpblendd`, `vpinsrq`, `analyse_gather`) are solved lane by lane as `E` sites, a
coefficient that is not whole in a register stated as a `quad` of its lanes, and the array's qwords held by the
frame (`views` of its wider loads). An `E` site whose first factor is the constant `⟨1, 0, 0⟩` (the first product of an
incomplete four-tuple's, `analyse_one`) is stated as that product, the table section's qwords it reads as
hypotheses. A site the pass cannot handle gets a reason. The pass does not handle sites that multiply by other
constants, that interleave with more than one site, that store a general register or store through a pointer to a
slot they load, that write an address register, or that run through other control flow. An `E` site whose low
coefficients the code between its instructions tests or loops over is split there (`split_parts`), a theorem for each
part (`field_ep`): the low coefficients of `FieldE.mul a b` and the values the second part reads, then the high
coefficient. It handles loads from the stack
and through pointers (`Mem.loadInt` hypotheses at the initial registers' addresses), and aligned stores of vector
registers to the stack: `F192x4` spills (`field_x4s`), and `E` spills and results stored there (`field_es`). A site
that stores owns its slots (`OwnedL`) and its table (`Holds`), so that a load after a store reads the table or
another slot.

The modules go to `FieldLanes64/Sites/Gen/`, which git ignores: run this script before building
`ProverAsmFieldLanes64Gen`. The modules of `FieldLanes64/Sites/` that are committed (the regression set) are not
written again; `--check-known` regenerates them in memory and fails unless each equals its file.

  field-site-gen.py                 write every handled site that has no committed module
  field-site-gen.py --check-known   fail unless the committed modules are what the pass writes for their sites
  field-site-gen.py --report        also print the sites by reason
"""

import argparse
import collections
import importlib.util
import itertools
import pathlib
import random
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("field_sites", HERE / "field-sites.py")
fs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fs)

SITES = fs.SPECS / "Sites"
GEN = SITES / "Gen"
M64 = (1 << 64) - 1
MASKS = [1, 2, 4, 3, 5, 6]            # Karatsuba's six products, as masks of coefficient indices
GSPILL16 = fs.G_SPILL


class Unhandled(Exception):
    """The reason the pass cannot handle a site."""


# --- Operands --------------------------------------------------------------------------------------------

MEM = re.compile(r"^(-?\d+|\.\w+)?\((%\w+)?(?:,(%\w+)(?:,(\d))?)?\)$")


def vreg(op):
    m = fs.VEC.fullmatch(op)
    return (m.group(1), int(m.group(2))) if m else None


def greg(op):
    m = re.fullmatch(r"%(\w+)", op)
    if m and m.group(1) in fs.GPR and not vreg(op):
        return fs.GPR[m.group(1)]
    return None


def mem(op):
    """(displacement or label, base, index, scale) of a memory operand."""
    m = MEM.match(op)
    if not m:
        return None
    disp, base, index, scale = m.groups()
    return disp, base[1:] if base else None, index[1:] if index else None, int(scale or 1)


def imm(op):
    return int(op[1:], 0) if op.startswith("$") else None


def barrier(mn, ops):
    return mn == "label" or mn.startswith(("j", "call", "ret")) or any(
        "(" in o and not o.startswith("$") for o in ops)


# --- The interpreter --------------------------------------------------------------------------------------

class Machine:
    """Runs a program over a value domain `dom`: symbolic `xor` sums, or 64-bit integers.

    A vector register is a sparse map of qword lanes; a lane read before it is written is the domain's
    `livein` value. `xmm` and `ymm` writes clear the lanes above, as VEX does."""

    def __init__(self, dom, consts, forward=False, ptr_stores=False):
        """With `forward`, a load of a stack slot the program stored reads the stored value, a store may be
        unaligned (`vmovdqu`) and a load through a pointer aligned: the programs of `field_x4p`. With `ptr_stores`, a
        store may be through a pointer and unaligned: an `E` result added into memory (`field_es`)."""
        self.dom, self.consts, self.forward, self.ptr_stores = dom, consts, forward, ptr_stores
        self.gpr, self.vec = {}, {}
        self.written_g, self.written_v = {}, {}
        self.reads = []          # first reads, in order: ("v", reg, lane) or ("g", reg)
        self.read_steps = []     # the step of each first read
        self.stores = []         # (offset, width in qwords, lanes)
        self.store_aligned = []  # whether each store is `vmovdqa`
        self.store_keys = []     # the address key of each store: the stack, or (`forward`) a pointer
        self.aligned = set()     # the (address key, displacement) of the aligned loads
        self.store_steps = []
        self.loads = {}          # (address key, displacement) -> byte width
        self.load_widths = {}    # (address key, displacement) -> the byte widths of its loads
        self.load_steps = []     # (address key, displacement, step)
        self.rips = {}           # label -> byte width
        self.ptr_src = {}        # general register -> the stack displacement it was loaded from, unchanged since
        self.vprod = {}          # vector register -> the operands (x, y) of the product it holds, as written
        self.marks = {}          # name -> (step, the vector registers' lanes, the general registers) at a `mark`
        self.step = 0

    # -- registers
    def rg(self, name):
        if name not in self.gpr:
            self.reads.append(("g", name))
            self.read_steps.append(self.step)
            self.gpr[name] = self.dom.livein(("in", "g", name))
        return self.gpr[name]

    def wg(self, name, val):
        self.gpr[name] = val
        self.written_g[name] = self.step
        self.ptr_src.pop(name, None)

    def rv(self, reg, lane):
        lanes = self.vec.setdefault(reg, {})
        if lane not in lanes:
            self.reads.append(("v", reg, lane))
            self.read_steps.append(self.step)
            lanes[lane] = self.dom.livein(("in", "v", reg, lane))
        return lanes[lane]

    def wv(self, reg, vals):
        """Write `vals` (2 or 4 lanes); the lanes above are cleared."""
        n = len(vals)
        self.vec[reg] = {k: (vals[k] if k < n else self.dom.zero()) for k in range(4)}
        self.written_v[reg] = self.step
        self.vprod.pop(reg, None)

    def address(self, op):
        """The key (base, index, scale) and displacement of a memory operand of general registers: the
        registers must hold their initial values, which the hypotheses name."""
        m = mem(op)
        if m is None:
            raise Unhandled("operand " + op)
        disp, base, index, scale = m
        if base is None or (disp is not None and not re.fullmatch(r"-?\d+", disp)):
            raise Unhandled("a memory operand of another form")
        key = (fs.GPR[base], fs.GPR[index] if index else None, scale if index else 1)
        if key[0] in self.ptr_src and not self.forward:
            # A base the program loaded from a stack slot: the slot's value (`q d`, `addr_str`).
            key = (("ld", self.ptr_src[key[0]]),) + key[1:]
        if any(r in self.written_g for r in key[:2] if isinstance(r, str)):
            raise Unhandled("an address register the program writes")
        return key, int(disp or 0)

    def load(self, op, n, aligned=False):
        """The `n` qwords at a memory operand."""
        m = mem(op)
        if m and m[1] == "rip" and m[0] and m[0].startswith(".LCPI") and m[2] is None:
            self.rips[m[0]] = 8 * n
            return [self.dom.rip(m[0], k) for k in range(n)]
        key, disp = self.address(op)
        if aligned and key != ("rsp", None, 1) and not self.forward:
            raise Unhandled("an aligned load through a pointer")
        if self.forward and key == ("rsp", None, 1):
            hit = [st for st, k in zip(self.stores, self.store_keys)
                   if k == key and disp < st[0] + 8 * st[1] and st[0] < disp + 8 * n]
            if hit:
                off, w, lanes = hit[-1]
                if off != disp or w != n or any(st[0] != off for st in hit):
                    raise Unhandled("a load of part of a stored slot")
                if aligned:
                    self.aligned.add((key, disp))
                return list(lanes)
        if aligned:
            self.aligned.add((key, disp))
        self.loads[(key, disp)] = max(8 * n, self.loads.get((key, disp), 0))
        self.load_widths.setdefault((key, disp), set()).add(8 * n)
        self.load_steps.append((key, disp, self.step))
        return [self.dom.mem(key, disp + 8 * k, k) for k in range(n)]

    def operand_lanes(self, op, n, aligned=False):
        """The `n` qword lanes an operand reads: a register or a memory operand."""
        v = vreg(op)
        if v:
            return [self.rv(v[1], k) for k in range(n)]
        return self.load(op, n, aligned)

    # -- instructions
    def run(self, body):
        for self.step, (no, mn, ops) in enumerate(body):
            getattr(self, "i_" + re.sub(r"\W", "_", mn), self.unsupported)(mn, ops)

    def unsupported(self, mn, ops):
        if mn.startswith(("j", "call", "ret")):
            raise Unhandled("control flow")
        raise Unhandled("instruction " + mn)

    def width(self, op):
        v = vreg(op)
        return {"x": 2, "y": 4}[v[0]]

    def i_label(self, mn, ops):
        raise Unhandled("control flow")

    def i_mark(self, mn, ops):
        """The state where a part of a split site ends (`split_parts`)."""
        self.marks[ops[0]] = (self.step, {r: dict(ls) for r, ls in self.vec.items()}, dict(self.gpr))

    def i_poison(self, mn, ops):
        """A location the skipped middle of a split site writes: a value of its own."""
        for l in ops:
            if l.startswith("v"):
                self.wv(int(l[1:]), [self.dom.poison(l)] * 4)
            else:
                self.wg(l, self.dom.poison(l))

    def vec3(self, f):
        def go(mn, ops):
            n = self.width(ops[-1])
            s1 = self.operand_lanes(ops[1], n)
            s2 = self.operand_lanes(ops[0], n)
            self.wv(vreg(ops[-1])[1], [f(s1[k], s2[k]) for k in range(n)])
        return go

    def i_vpxor(self, mn, ops):
        self.vec3(self.dom.xor)(mn, ops)

    def i_vpaddq(self, mn, ops):
        self.vec3(self.dom.add)(mn, ops)

    def i_vmovdqa(self, mn, ops):
        src, dst = ops
        if vreg(dst):
            self.wv(vreg(dst)[1], self.operand_lanes(src, self.width(dst), aligned=mn != "vmovdqu"))
            return
        m = mem(dst)
        free = self.forward or self.ptr_stores
        if m is None or not vreg(src) or ((m[1] != "rsp" or m[2] is not None) and not free):
            raise Unhandled("a store through a pointer")
        if mn != "vmovdqa" and not free:
            raise Unhandled("an unaligned store")
        key, disp = self.address(dst)
        n = self.width(src)
        self.stores.append((disp, n, [self.rv(vreg(src)[1], k) for k in range(n)]))
        self.store_aligned.append(mn == "vmovdqa")
        self.store_keys.append(key)
        if mn == "vmovdqa" and key != ("rsp", None, 1):
            self.aligned.add((key, disp))
        self.store_steps.append(self.step)

    i_vmovdqu = i_vmovdqa

    def i_vpbroadcastq(self, mn, ops):
        src, dst = ops
        val = self.operand_lanes(src, 1)[0]
        self.wv(vreg(dst)[1], [val] * self.width(dst))

    def i_vmovq(self, mn, ops):
        src, dst = ops
        if vreg(dst) and greg(src):
            self.wv(vreg(dst)[1], [self.rg(greg(src))] + [self.dom.zero()])
        elif vreg(src) and greg(dst):
            self.wg(greg(dst), self.rv(vreg(src)[1], 0))
        elif vreg(dst) and mem(src):
            self.wv(vreg(dst)[1], self.load(src, 1) + [self.dom.zero()])
        else:
            raise Unhandled("vmovq operands")

    def i_vpinsrq(self, mn, ops):
        i, g, s1, d = ops
        n = self.width(d)
        lanes = [self.rv(vreg(s1)[1], k) for k in range(n)]
        lanes[imm(i)] = self.rg(greg(g)) if greg(g) else self.load(g, 1)[0]
        self.wv(vreg(d)[1], lanes)

    def i_vpermq(self, mn, ops):
        k, src, d = ops
        a = self.operand_lanes(src, 4)
        self.wv(vreg(d)[1], [a[(imm(k) >> (2 * j)) & 3] for j in range(4)])

    def i_vpblendd(self, mn, ops):
        k, s2, s1, d = ops
        n = self.width(d)
        a = self.operand_lanes(s1, n)
        b = self.operand_lanes(s2, n)
        bits = [(imm(k) >> (2 * j)) & 3 for j in range(n)]
        if any(x not in (0, 3) for x in bits):
            raise Unhandled("vpblendd that splits a qword")
        self.wv(vreg(d)[1], [b[j] if bits[j] else a[j] for j in range(n)])

    def i_vpextrq(self, mn, ops):
        i, s, g = ops
        self.wg(greg(g), self.rv(vreg(s)[1], imm(i)))

    def unpack(self, high):
        def go(mn, ops):
            n = self.width(ops[-1])
            s1 = self.operand_lanes(ops[1], n)
            s2 = self.operand_lanes(ops[0], n)
            out = []
            for j in range(n // 2):
                k = 2 * j + (1 if high else 0)
                out += [s1[k], s2[k]]
            self.wv(vreg(ops[-1])[1], out)
        return go

    def i_vpunpcklqdq(self, mn, ops):
        self.unpack(False)(mn, ops)

    def i_vpunpckhqdq(self, mn, ops):
        self.unpack(True)(mn, ops)

    def shift(self, f):
        def go(mn, ops):
            k, s, d = ops
            n = self.width(d)
            src = self.operand_lanes(s, n)
            self.wv(vreg(d)[1], [f(x, imm(k)) for x in src])
        return go

    def i_vpsrlq(self, mn, ops):
        self.shift(self.dom.shr)(mn, ops)

    def i_vpsllq(self, mn, ops):
        self.shift(self.dom.shl)(mn, ops)

    def i_vpshufd(self, mn, ops):
        k, s, d = ops
        n = self.width(d)
        src = self.operand_lanes(s, n)
        out = []
        for j in range(n // 2):
            dw = [(imm(k) >> (2 * t)) & 3 for t in range(4)]
            if dw[0] % 2 or dw[2] % 2 or dw[1] != dw[0] + 1 or dw[3] != dw[2] + 1:
                raise Unhandled("vpshufd that splits a qword")
            out += [src[2 * j + dw[0] // 2], src[2 * j + dw[2] // 2]]
        self.wv(vreg(d)[1], out)

    def i_vpshufb(self, mn, ops):
        idx_op, tab_op, d = ops
        n = self.width(d)
        tab = self.operand_lanes(tab_op, n)
        idx = self.operand_lanes(idx_op, n)
        out = []
        for j in range(n // 2):
            out += self.dom.shufb(tab[2 * j:2 * j + 2], idx[2 * j:2 * j + 2])
        self.wv(vreg(d)[1], out)

    def i_vpclmulqdq(self, mn, ops):
        i, s2, s1, d = ops
        n = self.width(d)
        a = self.operand_lanes(s1, n)
        b = self.operand_lanes(s2, n)
        out, ops_ = [], []
        for j in range(n // 2):
            x, y = a[2 * j + (imm(i) & 1)], b[2 * j + ((imm(i) >> 4) & 1)]
            out += list(self.dom.clmul(x, y, imm(i), j))
            ops_.append((x, y))
        self.wv(vreg(d)[1], out)
        self.vprod[vreg(d)[1]] = ops_

    # general registers
    def gsrc(self, s):
        """The value of a general register, immediate or memory source operand."""
        if greg(s):
            return self.rg(greg(s))
        if imm(s) is not None:
            return self.dom.const(imm(s) & M64)
        return self.load(s, 1)[0]

    def i_xorq(self, mn, ops):
        s, d = ops
        self.wg(greg(d), self.dom.xor(self.rg(greg(d)), self.gsrc(s)))

    def i_orq(self, mn, ops):
        s, d = ops
        self.wg(greg(d), self.dom.or_(self.rg(greg(d)), self.gsrc(s)))

    def i_xorl(self, mn, ops):
        s, d = ops
        if greg(s) is None or greg(s) != greg(d):
            raise Unhandled("instruction xorl")
        self.wg(greg(d), self.dom.zero())

    def i_movq(self, mn, ops):
        s, d = ops
        if greg(s) and greg(d):
            self.wg(greg(d), self.rg(greg(s)))
        elif imm(s) is not None and greg(d):
            self.wg(greg(d), self.dom.const(imm(s) & M64))
        elif mem(s) and greg(d):
            key, disp = self.address(s) if mem(s)[1] != "rip" else (None, None)
            self.wg(greg(d), self.load(s, 1)[0])
            if key == ("rsp", None, 1):
                self.ptr_src[greg(d)] = disp
        elif greg(s) and mem(d) and not self.forward:
            # A general register stored to the stack: a qword slot the program owns.
            m = mem(d)
            if m[1] != "rsp" or m[2] is not None:
                raise Unhandled("a store through a pointer")
            key, disp = self.address(d)
            self.stores.append((disp, 1, [self.rg(greg(s))]))
            self.store_aligned.append(False)
            self.store_keys.append(key)
            self.store_steps.append(self.step)
        else:
            raise Unhandled("movq operands")

    def i_leaq(self, mn, ops):
        src, dst = ops
        m = mem(src)
        disp, base, index, scale = m
        if disp is not None and not re.fullmatch(r"-?\d+", disp):
            raise Unhandled("leaq of a label")
        b = self.rg(fs.GPR[base]) if base else self.dom.zero()
        x = self.rg(fs.GPR[index]) if index else self.dom.zero()
        self.wg(greg(dst), self.dom.lea(b, x, scale, int(disp or 0)))


# --- The two value domains ---------------------------------------------------------------------------------

class Sym:
    """Values are `xor` sums of atoms (frozensets, `None` once any other operation has touched them)."""

    def __init__(self):
        self.products = []     # (src1 sum, src2 sum, imm)
        self.tables = []       # the lanes of each `vpshufb` table operand

    def livein(self, atom):
        return frozenset([atom])

    def zero(self):
        return frozenset()

    def const(self, v):
        return frozenset([("imm", v)])

    def rip(self, label, lane):
        return frozenset([("rip", label, lane)])

    def mem(self, key, q, lane):
        return frozenset([("mem", key, q, lane)])

    def poison(self, l):
        return None

    def xor(self, x, y):
        return None if x is None or y is None else x ^ y

    def add(self, x, y):
        return None

    or_ = add

    def shl(self, x, k):
        return None

    shr = shl

    def lea(self, b, x, scale, disp):
        return None

    def shufb(self, tab, idx):
        self.tables.append(tab)
        return [None, None]

    def clmul(self, x, y, imm_, j):
        self.products.append((x, y, imm_))
        return None, None


def clmul64(x, y):
    r = 0
    while y:
        if y & 1:
            r ^= x
        x <<= 1
        y >>= 1
    return r


class Conc:
    """Values are 64-bit integers; `init` gives the live-in atoms' values."""

    def __init__(self, init, consts):
        self.init, self.consts = init, consts

    def livein(self, atom):
        return self.init(atom)

    def zero(self):
        return 0

    def const(self, v):
        return v

    def rip(self, label, lane):
        return int.from_bytes(bytes(self.consts[label][8 * lane:8 * lane + 8]), "little")

    def mem(self, key, q, lane):
        return self.init(("mem", key, q, lane))

    def poison(self, l):
        return self.init(("poison", l))

    def xor(self, x, y):
        return x ^ y

    def add(self, x, y):
        return (x + y) & M64

    def or_(self, x, y):
        return x | y

    def shl(self, x, k):
        return (x << k) & M64

    def shr(self, x, k):
        return x >> k

    def lea(self, b, x, scale, disp):
        return (b + x * scale + disp) & M64

    def shufb(self, tab, idx):
        tb = b"".join(t.to_bytes(8, "little") for t in tab)
        ib = b"".join(i.to_bytes(8, "little") for i in idx)
        out = bytes(0 if i & 0x80 else tb[i & 15] for i in ib)
        return [int.from_bytes(out[:8], "little"), int.from_bytes(out[8:], "little")]

    def clmul(self, x, y, imm_, j):
        p = clmul64(x, y)
        return p & M64, p >> 64


# --- The reference product -----------------------------------------------------------------------------------

def gspill_of(n):
    s = n ^ (n >> 1) ^ (n >> 3)
    return s ^ (s << 1) ^ (s << 3) ^ (s << 4)


def reduce_lane(lo, hi):
    """`reduceLanes128` of one lane: `lo ^ z ^ (gs ^ z << 3)` with `z = hi ^ hi << 1`."""
    z = (hi ^ (hi << 1)) & M64
    return (lo ^ z ^ gspill_of(hi >> 60) ^ ((z << 3) & M64)) & M64


def ref_mul(a, b):
    """`FieldE.mul` of the coefficient triples `a` and `b`."""
    p = [clmul64(a[i], b[i]) for i in range(3)]
    s = {k: clmul64(a[i] ^ a[j], b[i] ^ b[j]) for k, (i, j) in {"01": (0, 1), "02": (0, 2), "12": (1, 2)}.items()}
    q = p[0] ^ s["12"]
    d = [q ^ p[1] ^ p[2], q ^ s["01"], p[0] ^ p[1] ^ s["02"]]
    lo = lambda x: x & M64
    hi = lambda x: x >> 64
    return (reduce_lane(lo(d[0]), hi(d[0])), reduce_lane(lo(d[1]), hi(d[1])), reduce_lane(lo(d[2]), hi(d[2])))


# --- Cutting the program --------------------------------------------------------------------------------------

def reads_writes(mn, ops):
    """The locations (`fs.loc`) an instruction reads before it writes, and the ones it writes."""
    locs = [fs.loc(o) for o in ops]
    dst = locs[-1] if ops else None
    srcs = [l for l in locs[:-1] if l]
    if fs.TWO_OPERAND_SOURCE_DEST.match(mn) and not mn.startswith("v") and dst:
        srcs.append(dst)
    if mn in ("vpxor", "xorl", "xorq") and len(set(locs)) == 1:
        srcs = []
    if mn.startswith("vmovdq") and dst and dst.startswith("m:"):
        dst = None
    return srcs, ({dst} if dst and not dst.startswith("m:") else set())


def live_in(body):
    seen, defined = set(), set()
    for _, mn, ops in body:
        r, w = reads_writes(mn, ops)
        seen |= {x for x in r if x not in defined}
        defined |= w
    return seen


def reduction_lines(body, k0):
    """The lines of the basic block above `k0` that depend on a product or on a table lookup: the reduction of
    another product, whose result an operand of this one may be."""
    start = max([k for k in range(k0) if body[k][1] == "label" or body[k][1].startswith("call")] or [-1]) + 1
    taint, out = set(), set()
    for k in range(start, k0):
        no, mn, ops = body[k]
        reads, _ = reads_writes(mn, ops)
        dst = fs.loc(ops[-1]) if ops else None
        hot = mn in ("vpclmulqdq", "pclmulqdq", "vpshufb", "pshufb") or any(x in taint for x in reads)
        if hot:
            out.add(no)
        if dst:
            (taint.add if hot else taint.discard)(dst)
    return out


# The instructions that build a product's operands from the coefficients, in vector registers.
PREP = ("vpbroadcastq", "vpinsrq", "vpxor", "vmovq")


def prep_of_reduction(mn, ops):
    """Whether a line that depends on another product's reduction is still the start of this product."""
    return mn in PREP and vreg(ops[-1]) is not None


def cut(funcs, fi, lo, hi, others, sums, shape):
    """The instructions of the program of a site: its data flow's lines, the instructions above that build
    their operands, and for `F192x4` the stores of the result below."""
    body = funcs[fi][1]
    pos = {no: k for k, (no, _, _) in enumerate(body)}
    k0, k1 = pos[lo], pos[hi]
    if shape == "F192x4 mul":
        while k1 + 1 < len(body):
            no, mn, ops = body[k1 + 1]
            if (mn.startswith("vmovdq") and len(ops) == 2 and vreg(ops[0]) and "(" in ops[1]
                    and no not in others):
                k1 += 1
            else:
                break
    # An `F192x4` product's operands are whole registers (sums of them are computed in the site); only an `E`
    # product's operands, a coefficient pair and a coefficient, are built from the coefficients.
    skipped = 0
    hot = reduction_lines(body, k0)
    while shape == "E mul" and k0 > 0 and skipped <= 2:
        no, mn, ops = body[k0 - 1 - skipped]
        if barrier(mn, ops) or no in others or no in sums or (no in hot and not prep_of_reduction(mn, ops)):
            break
        r, w = reads_writes(mn, ops)
        if w & live_in(body[k0:k1 + 1]):
            k0 = k0 - 1 - skipped
            skipped = 0
        else:
            skipped += 1
    return body[k0:k1 + 1]


# --- Solving the forms ---------------------------------------------------------------------------------------------

def gf2_reduce(rows):
    """The reduced rows of `rows` (each (mask of variables, bit)) by pivot variable, or None when inconsistent;
    a pivot's row holds no other pivot."""
    pivots = {}
    for m, b in rows:
        for p, (pm, pb) in pivots.items():
            if m >> p & 1:
                m ^= pm
                b ^= pb
        if m == 0:
            if b:
                return None
            continue
        p = m.bit_length() - 1
        for q in list(pivots):
            pm, pb = pivots[q]
            if pm >> p & 1:
                pivots[q] = (pm ^ m, pb ^ b)
        pivots[p] = (m, b)
    return pivots


def gf2_atoms(rows, nvars):
    """The solution of `rows` in which each free variable is a value of its own (an atom): each variable's bit and
    the free variables its value adds, or None when inconsistent."""
    pivots = gf2_reduce(rows)
    if pivots is None:
        return None
    sol = [(0, frozenset([v])) for v in range(nvars)]
    for p, (m, b) in pivots.items():
        sol[p] = (b, frozenset(v for v in range(nvars) if v != p and m >> v & 1))
    return sol


def gf2_solutions(rows, nvars):
    """Every solution of `rows` (each (mask of variables, bit)) as a list of bits, or [] when inconsistent."""
    pivots = gf2_reduce(rows)
    if pivots is None:
        return []
    free = [v for v in range(nvars) if v not in pivots]
    if len(free) > 4:
        raise Unhandled("underdetermined operand forms")
    out = []
    for assign in range(1 << len(free)):
        fv = {v: assign >> i & 1 for i, v in enumerate(free)}
        sol = [0] * nvars
        for v, bit in fv.items():
            sol[v] = bit
        for p, (m, b) in pivots.items():
            bit = b
            for v, x in fv.items():
                if m >> v & 1:
                    bit ^= x
            sol[p] = bit
        out.append(sol)
    return out


def grow(g, prods, node):
    """Extend the sides `g` (of nodes) over every product that touches it."""
    changed = True
    while changed:
        changed = False
        for x, y in prods:
            for s, t in ((x, y), (y, x)):
                known = {g[node(v)] for v in s if node(v) in g}
                if len(known) > 1:
                    raise Unhandled("operands of one side mix")
                if known:
                    mine = next(iter(known))
                    for group, want in ((s, mine), (t, 1 - mine)):
                        for v in group:
                            if g.get(node(v), want) != want:
                                raise Unhandled("operands of one side mix")
                            if node(v) not in g:
                                g[node(v)] = want
                                changed = True


def karatsuba_products(recs):
    """The distinct products (operand pairs) of an `F192x4` product's `vpclmulqdq`s `recs` (pair, immediate), and
    for one past the sixth the index of the one it repeats: the high halves' product (`$17`) may read another input
    than the low halves' (`$0`) for a factor, `160(%rsp)` for `%ymm12`, which then holds the same value."""
    def has(ps, p):
        return p in ps or p[::-1] in ps
    prods = []
    for p, _ in recs:
        if not has(prods, p):
            prods.append(p)
    if len(prods) == 6:
        return prods, {}
    lo, hi = [], []
    for p, imm_ in recs:
        ps = lo if imm_ == 0 else hi
        if not has(ps, p):
            ps.append(p)
    u_lo = [p for p in lo if not has(hi, p)]
    u_hi = [p for p in hi if not has(lo, p)]
    if len(lo) != 6 or len(hi) != 6 or len(u_lo) != 1 or len(u_hi) != 1:
        raise Unhandled(f"{len(prods)} distinct products, not six")
    return lo + u_hi, {6: lo.index(u_lo[0])}


def candidates(prods, rank, x4, atoms=False, same=None):
    """The assignments of a coefficient mask to each variable, for which the products are Karatsuba's, and the
    side (0 for `a`, 1 for `b`) of each variable; the side of the first product's first operand is 0. With `atoms`,
    the forms are (mask, atoms): a variable the products leave free is an atom, a value of its own, and the others
    add the atoms of their sums (a factor's coefficient read as the `xor` of two inputs). A product past the sixth
    repeats the one `same` gives (`karatsuba_products`)."""
    same = same or {}
    keys = sorted({v for x, y in prods for v in x | y}, key=lambda v: rank.get(v, len(rank)))
    idx = {v: i for i, v in enumerate(keys)}

    def node(v):
        """The lanes of a register, and the words behind one pointer, are of one side."""
        if v[0] == "mem":
            return v if x4 else v[:2]
        return v[:3] if v[0] == "in" and v[1] == "v" else v

    # Sides, up to a flip of each group of operands that no product joins to the first: the products of a group
    # put one side's registers against the other's.
    first = {node(v): 0 for v in prods[0][0]}
    first.update({node(v): 1 for v in prods[0][1]})
    grow(first, prods, node)
    groups, assigned = [first], set(first)
    for v in keys:
        if node(v) not in assigned:
            g = {node(v): 0}
            grow(g, prods, node)
            groups.append(g)
            assigned |= set(g)
    sides = []
    for flips in itertools.product((0, 1), repeat=len(groups) - 1):
        sd = dict(groups[0])
        for g, fl in zip(groups[1:], flips):
            sd.update({k: v ^ fl for k, v in g.items()})
        sides.append({v: sd[node(v)] for v in keys})
    n = len(keys)
    sols = []
    for perm6 in itertools.permutations(MASKS):
        perm = [perm6[same.get(i, i)] for i in range(len(prods))]
        if atoms:
            planes = []
            for bit in range(3):
                rows = [(sum(1 << idx[v] for v in s), m >> bit & 1)
                        for (x, y), m in zip(prods, perm) for s in (x, y)]
                planes.append(gf2_atoms(rows, n))
            if not all(planes) or not any(planes[0][i][1] for i in range(n)):
                continue
            forms = [(sum(planes[bit][i][0] << bit for bit in range(3)), tuple(keys[j] for j in sorted(planes[0][i][1])))
                     for i in range(n)]
            cost = (sum(bin(m).count("1") + len(a) for m, a in forms), [m for m, _ in forms],
                    [len(a) for _, a in forms])
            sols.append((cost, dict(zip(keys, forms))))
            continue
        planes = []
        for bit in range(3):
            rows = []
            for (x, y), m in zip(prods, perm):
                for s in (x, y):
                    rows.append((sum(1 << idx[v] for v in s), m >> bit & 1))
            planes.append(gf2_solutions(rows, n))
        if not all(planes):
            continue
        for combo in itertools.product(*planes):
            masks = [sum(combo[bit][i] << bit for bit in range(3)) for i in range(n)]
            cost = (sum(10 if m == 0 else bin(m).count("1") for m in masks), masks)
            sols.append((cost, dict(zip(keys, masks))))
    if not sols:
        raise Unhandled("the products are not Karatsuba's")
    sols.sort(key=lambda t: t[0])
    return [f for _, f in sols], sides


# --- One site -----------------------------------------------------------------------------------------------------

class Site:
    """A product site: its shape, the program cut from the assembly and the root of its data flow."""

    def __init__(self, shape, body, root):
        self.shape, self.body, self.root = shape, body, root


def varkey(atom, x4):
    """The variable an atom belongs to: a register's lane for `E`, the whole register or slot for `F192x4`."""
    if atom[0] == "in" and atom[1] == "v" and x4:
        return ("in", "v", atom[2])
    if atom[0] == "mem":
        return ("mem", atom[1], atom[2] - 8 * atom[3] if x4 else atom[2])
    return atom


def find_tables(sym, consts, x4):
    """The `vpshufb` tables: ("v", reg) of a live-in register, or ("rip", label)."""
    tables = set()
    for lanes in sym.tables:
        for lane in lanes:
            atoms = list(lane) if lane is not None else []
            if len(atoms) != 1 or atoms[0][0] not in ("in", "rip") or (atoms[0][0] == "in" and atoms[0][1] != "v"):
                raise Unhandled("a table that is computed")
            a = atoms[0]
            if a[0] == "rip":
                want = GSPILL16 * (2 if x4 else 1)
                if bytes(consts[a[1]])[:len(want)] != want:
                    raise Unhandled("a table that is not G_SPILL")
                tables.add(("rip", a[1]))
            else:
                tables.add(("v", a[2]))
    return tables


def analyse_site(site, consts, rng):
    x4 = site.shape == "F192x4 mul"
    sym = Sym()
    m = Machine(sym, consts, ptr_stores=not x4)
    m.run(site.body)
    tables = find_tables(sym, consts, x4)
    prods, recs = [], []
    for x, y, imm_ in sym.products:
        if x is None or y is None:
            raise Unhandled("a product of a computed value")
        if any(a[0] in ("imm", "rip") for a in x | y) or not x or not y:
            raise Unhandled("constant operand")
        pair = (frozenset(varkey(a, x4) for a in x), frozenset(varkey(a, x4) for a in y))
        recs.append((pair, imm_))
        if pair not in prods and pair[::-1] not in prods:
            prods.append(pair)
    same = {}
    if x4:
        prods, same = karatsuba_products(recs)
    elif len(prods) != 6:
        raise Unhandled(f"{len(prods)} distinct products, not six")
    for kx, ky in prods:
        if any(v[0] == "in" and v[1] == "v" and ("v", v[2]) in tables for v in kx | ky):
            raise Unhandled("a table is a product operand")
    sols, sides = candidates(prods, {v: i for i, v in enumerate(livein_vars(m, x4))}, x4, same=same)
    if x4 and (len(m.stores) < 3 or any(st[1] != 4 for st in m.stores)):
        raise Unhandled("fewer than three stores")
    if any(key == sk and disp < off + 8 * n and off < disp + m.loads[(key, disp)] and ls > ss
           for (key, disp, ls) in m.load_steps
           for (off, n, _), sk, ss in zip(m.stores, m.store_keys, m.store_steps)):
        raise Unhandled("a load of a stored slot")
    for side in sides:
        for f in sols:
            res = simulate(site, f, side, tables, consts, rng, x4)
            if res is not None:
                return finish(site, f, side, tables, m, res, x4, consts)
    inputs = [k for k in livein_vars(m, x4) if not (k[0] == "in" and k[1] == "v" and ("v", k[2]) in tables)]
    inputs += [("mem", key, disp + 8 * q) for (key, disp), w in m.loads.items() for q in range(w // 8)
               if ("mem", key, disp + 8 * q) not in inputs]
    if all(known_input(k, sols[0], x4) for k in inputs):
        raise Unhandled("no mapping reproduces the product")
    # An accumulator `c`: the three qwords that no product reads are `c`'s coefficients, and the site computes
    # `c + a * b` in `E`.
    if x4:
        raise Unhandled("the product is added to a value the program reads")
    for side in sides:
        for f in sols:
            # The qwords of a load are one input: a dead qword of an operand's load is the operand's.
            rest = [k for k in inputs if not known_input(k, f, x4) and not (
                k[0] == "mem" and any(("mem", key, d + 8 * q) in f for (key, d), w in m.loads.items()
                                      if key == k[1] and d <= k[2] < d + w for q in range(w // 8)))]
            # Three of them; another is a load the result does not read (a dead load). Or two, the low coefficients
            # of `c`, whose high one is zero (`acc=2`).
            for size, acc in ((3, True), (2, 2)):
                for some in itertools.combinations(rest, size):
                    for perm in itertools.permutations(range(size)):
                        fa = dict(f)
                        sa = dict(side)
                        for k, i in zip(some, perm):
                            fa[k], sa[k] = 1 << i, 2
                        res = simulate(site, fa, sa, tables, consts, rng, x4, acc=acc)
                        if res is not None:
                            return finish(site, fa, sa, tables, m, res, x4, consts, acc=acc)
    raise Unhandled("the product is added to a value the program reads")


def analyse_one(site, consts, rng):
    """An `E` site whose first factor is the constant `⟨1, 0, 0⟩` (the first product of `Iterator::product` over an
    incomplete four-tuple, which starts from one): each product's operand of that side is zero (a register `xor`ed
    with itself), a qword of the table section, or an input that holds `1` or `0`. The second factor's forms are
    Karatsuba's, as for any site, and the table section's qwords are hypotheses."""
    sym = Sym()
    m = Machine(sym, consts, ptr_stores=True)
    m.run(site.body)
    tables = find_tables(sym, consts, False)
    if len(sym.products) != 6 or m.stores:
        raise Unhandled("constant operand")
    if any(x is None or y is None for x, y, _ in sym.products):
        raise Unhandled("a product of a computed value")

    def constant(op):
        return not op or (len(op) == 1 and next(iter(op))[0] == "rip")
    choices = []
    for x, y, _ in sym.products:
        if constant(x) and constant(y):
            raise Unhandled("a product of two constants")
        choices.append([(x, y)] if constant(x) else [(y, x)] if constant(y) else [(x, y), (y, x)])
    order = {v: i for i, v in enumerate(livein_vars(m, False))}
    for pick in itertools.product(*choices):
        cvars = {varkey(t, False) for c, _ in pick for t in c if t[0] != "rip"}
        if any(len(c) > 1 for c, _ in pick if c and next(iter(c))[0] != "rip"):
            continue
        bkeys = sorted({varkey(t, False) for _, b in pick for t in b}, key=lambda v: order.get(v, len(order)))
        if cvars & set(bkeys) or any(t[0] in ("imm", "rip") for _, b in pick for t in b):
            continue
        for perm in itertools.permutations(MASKS):
            # The constant operand of a product of form `m` is `m`'s first-factor coefficients at `⟨1, 0, 0⟩`.
            want = [mk & 1 for mk in perm]
            cval, ok = {}, True
            for (c, _), w in zip(pick, want):
                if not c:
                    ok = ok and w == 0
                elif next(iter(c))[0] == "rip":
                    _, label, lane = next(iter(c))
                    ok = ok and int.from_bytes(bytes(consts[label][8 * lane:8 * lane + 8]), "little") == w
                else:
                    k = varkey(next(iter(c)), False)
                    ok = ok and cval.setdefault(k, w) == w
            if not ok:
                continue
            # The second factor's forms, of the products by `1`: an operand of a product by zero is a free value.
            nz = [(b, mk) for (_, b), mk, w in zip(pick, perm, want) if w]
            keys = sorted({varkey(t, False) for b, _ in nz for t in b}, key=lambda v: order.get(v, len(order)))
            idx = {v: i for i, v in enumerate(keys)}
            planes = []
            for bit in range(3):
                rows = [(sum(1 << idx[varkey(t, False)] for t in b), mk >> bit & 1) for b, mk in nz]
                planes.append(gf2_solutions(rows, len(keys)))
            if not all(planes):
                continue
            for combo in itertools.product(*planes):
                f = {k: sum(combo[bit][i] << bit for bit in range(3)) for k, i in idx.items()}
                if any(mk == 0 for mk in f.values()):
                    continue
                side = {k: 1 for k in f}
                for k, w in cval.items():
                    # `a.c0` or `a.c1` at `⟨1, 0, 0⟩`: `1` or `0`.
                    f[k], side[k] = (1 if w else 2), 0
                res = simulate(site, f, side, tables, consts, rng, False, one=True)
                if res is not None:
                    data = finish(site, f, side, tables, m, res, False, consts, one=True)
                    qword = lambda label, q: int.from_bytes(bytes(consts[label][8 * q:8 * q + 8]), "little")
                    data["rip_consts"] = [(label, f"pair {qword(label, 0):#x} {qword(label, 1):#x}")
                                          for label in sorted(m.rips) if ("rip", label) not in tables]
                    return data
    raise Unhandled("constant operand")


def known_input(k, f, x4):
    """Whether an input is a product operand, or a lane whose other lane is one."""
    if k in f:
        return True
    return not x4 and k[0] == "in" and k[1] == "v" and k[:-1] + (1 - k[-1],) in f


def livein_vars(m, x4):
    """The inputs the program reads: register lanes, gprs and stack slots, in first-read order, as variables."""
    out = []
    for r in m.reads:
        if r[0] == "g":
            k = ("in", "g", r[1])
        else:
            k = varkey(("in", "v", r[1], r[2]), x4)
        if k not in out:
            out.append(k)
    return out


def simulate(site, f, side, tables, consts, rng, x4, acc=False, split=False, one=False):
    """Run the program on random coefficients; the result's place if every trial matches, else None. With `acc`,
    the variables of side 2 are an accumulator's coefficients, which the result adds; with `acc=2`, its high
    coefficient is zero."""
    lanes = 4 if x4 else 1
    found = None
    for trial in range(4):
        coef = [[[rng.getrandbits(64) for _ in range(lanes)] for _ in range(3)] for _ in range(3)]
        if acc == 2:
            coef[2][2] = [0] * lanes
        if one:
            coef[0] = [[1] * lanes, [0] * lanes, [0] * lanes]
        junk = {}

        def init(atom):
            if atom[0] == "mem":
                key = varkey(atom, x4)
                lane = atom[3] if x4 else 0
            elif atom[0] == "in" and atom[1] == "v":
                key = varkey(atom, x4)
                lane = atom[3] if x4 else 0
                if ("v", atom[2]) in tables:
                    data = GSPILL16 * 2
                    return int.from_bytes(data[8 * (atom[3] % 2):8 * (atom[3] % 2) + 8], "little")
            else:
                key, lane = atom, 0
            if key in f:
                return form_value(f[key], side[key], coef, lane)
            v = None if one else partner_value(key, f, side, coef, lane, x4)
            if v is None:
                v = junk.setdefault((key, lane), rng.getrandbits(64))
            return v

        dom = Conc(init, consts)
        mm = Machine(dom, consts, ptr_stores=not x4)
        mm.run(site.body)
        ref = [ref_mul([coef[0][i][e] for i in range(3)], [coef[1][i][e] for i in range(3)])
               for e in range(lanes)]
        if acc:
            ref = [tuple(r ^ coef[2][i][e] for i, r in enumerate(ref[e])) for e in range(lanes)]
        if x4:
            res = x4_result(mm, ref)
        elif split:
            res = e_result_split(mm, ref[0])
        else:
            res = e_result(mm, ref[0])
        if res is None:
            return None
        if found is not None and found != res:
            return None
        found = res
    return found


def form_value(mask, side, coef, lane):
    v = 0
    for i in range(3):
        if mask >> i & 1:
            v ^= coef[side][i][lane]
    return v


def partner_value(key, f, side, coef, lane, x4):
    """A live-in that no product reads: the other lane's form (a dead lane), else `None`."""
    if not x4 and key[0] == "in" and key[1] == "v":
        other = key[:-1] + (1 - key[-1],)
        if other in f:
            return form_value(f[other], side[other], coef, lane)
    if not x4 and key[0] == "mem":
        for other in (key[:2] + (key[2] + 8,), key[:2] + (key[2] - 8,)):
            if other in f:
                return form_value(f[other], side[other], coef, lane)
    return None


def e_result(mm, ref):
    """The result's place: ("v", register) or ("m", index of the store) of its low two coefficients, and the general
    register of its high one; a register before a store. Else ("g", (general register, general register)) of the
    low two."""
    offs = [off for off, _, _ in mm.stores]
    if any(abs(a - b) < 16 for i, a in enumerate(offs) for b in offs[i + 1:]):
        return None
    best = None
    for g in mm.written_g:
        if mm.gpr[g] != ref[2]:
            continue
        for reg in mm.written_v:
            lanes = mm.vec[reg]
            if (lanes.get(0), lanes.get(1)) == ref[:2]:
                score = (1, mm.written_v[reg] + mm.written_g[g])
                if best is None or score > best[0]:
                    best = (score, ("v", reg), g)
        for i, (_, n, lanes) in enumerate(mm.stores):
            if n == 2 and tuple(lanes) == ref[:2]:
                score = (0, mm.written_g[g])
                if best is None or score > best[0]:
                    best = (score, ("m", i), g)
    if best is None:
        # All three coefficients in general registers (an accumulator's, `xorq` into them): the last written.
        gs = []
        for k in range(3):
            hit = sorted((mm.written_g[g], g) for g in mm.written_g if mm.gpr[g] == ref[k])
            if not hit:
                return None
            gs.append(hit[-1][1])
        return ("g", (gs[0], gs[1])), gs[2]
    return (best[1], best[2])


def x4_result(mm, ref):
    """The stores as (offset, result index or None for a spill), if the results are stored in order."""
    out, k = [], 0
    for off, n, lanes in mm.stores:
        if n != 4:
            return None
        if k < 3 and lanes == [ref[e][k] for e in range(4)]:
            out.append((off, k))
            k += 1
        else:
            out.append((off, None))
    offs = [o for o, _ in out]
    if k != 3 or any(abs(a - b) < 32 for i, a in enumerate(offs) for b in offs[i + 1:]):
        return None
    return tuple(out)


# --- Writing the module -------------------------------------------------------------------------------------------

def coef_str(mask, side, paren=False):
    name = "abc"[side]
    parts = [f"{name}.c{i}" for i in range(3) if mask >> i & 1]
    if not parts:
        return "0#64"
    s = " ^^^ ".join(parts)
    return f"({s})" if paren and len(parts) > 1 else s


def vec_str(mask, side, paren=False):
    name = "ab"[side]
    parts = [f"{name} {i}" for i in range(3) if mask >> i & 1]
    s = " ^^^ ".join(parts)
    return f"({s})" if paren and len(parts) > 1 else s


def reg_name(kind, n, width=None):
    return f"%{'xmm' if width == 2 else 'ymm'}{n}" if kind == "v" else f"%{n}"


def finish(site, f, side, tables, m, res, x4, consts, acc=False, one=False):
    """The data of the module: the inputs by side, the tables, the result's place. With `one`, the first factor is
    the constant `⟨1, 0, 0⟩` and a lane no product reads is a value of its own."""
    order = livein_vars(m, x4)
    tab_regs = sorted(t[1] for t in tables if t[0] == "v")
    rips = sorted(t[1] for t in tables if t[0] == "rip")
    if x4:
        mems = [(f[k], side[k], k) for k in f if k[0] == "mem"]
        regs = [(f[k], side[k], k) for k in order if k in f and k[0] == "in"]
        items = sorted(regs + mems, key=lambda t: (t[1], t[0], order.index(t[2]) if t[2] in order else 1000 + t[2][2]))
        if any(k is None for _, k in res) and len(rips) > 1:
            raise Unhandled("a site that stores and loads two tables")
        return dict(x4=True, items=items, dead=dead_loads(m, f, x4), tab_regs=tab_regs, rips=rips, res=res, m=m,
                    consts=consts)
    vecs, gprs = [[], [], []], [[], [], []]
    seen_regs = set()
    for k in order:
        if k[0] == "in" and k[1] == "v":
            if k[2] in {t for t in tab_regs}:
                continue
            if k[2] in seen_regs:
                continue
            seen_regs.add(k[2])
            masks = []
            sd = None
            for lane in (0, 1):
                key = ("in", "v", k[2], lane)
                if key in f:
                    masks.append(f[key])
                    sd = side[key]
                else:
                    masks.append(None)
            if sd is None and one:
                # A register only products by zero read: values of their own.
                sd = 1
            if sd is None:
                continue
            if masks[0] is None and not one:
                masks[0] = masks[1]
            if masks[1] is None and not one:
                masks[1] = masks[0]
            vecs[sd].append((k[2], masks[0], masks[1], sd))
        elif k[0] == "in" and k[1] == "g":
            if k not in f:
                continue
            gprs[side[k]].append((k[2], f[k], side[k]))
    for g in gprs:
        g.sort(key=lambda t: t[1])
    mems = []
    for (key, disp), w in m.loads.items():
        qs = [("mem", key, disp + 8 * k) for k in range(w // 8)]
        sd = next((side[q] for q in qs if q in f), None)
        if sd is None:
            continue
        masks = [f.get(q) for q in qs]
        # A narrower load at the same address reads the first qwords.
        for w2 in sorted(m.load_widths[(key, disp)]):
            mems.append((key, disp, w2, masks[:w2 // 8], sd))
    hal = any(a and key == ("rsp", None, 1) for a, key in zip(m.store_aligned, m.store_keys)) or any(
        key == ("rsp", None, 1) and w >= 16 for (key, _), w in m.loads.items())
    if m.stores and len(rips) > 1:
        raise Unhandled("a site that stores and loads two tables")
    # A load through a pointer after a store reads a region the frame of `hmem` holds (`HoldsL`), apart from the
    # owned slots.
    first_store = min(m.store_steps, default=None)
    # A load of an owned slot before the program stores to it reads the value the slot held at the start: a
    # hypothesis, which a load past the stores to other slots reads (`apartAll_of`).
    owned = {(key, disp) for key, disp, st in m.load_steps for (off, n, _), sk, ss in
             zip(m.stores, m.store_keys, m.store_steps)
             if sk == key and off == disp and m.load_widths[(key, disp)] == {8 * n} and st < ss}
    held = {(key, disp) for key, disp, st in m.load_steps
            if key != ("rsp", None, 1) and first_store is not None and st > first_store and (key, disp) not in owned}
    # A held region apart from the owned slots, or `hmem` would be false.
    if any(hk == sk and hd < off + 8 * n and off < hd + m.loads[(hk, hd)]
           for hk, hd in held for (off, n, _), sk in zip(m.stores, m.store_keys)):
        raise Unhandled("a load of a slot the program stores to later")
    return dict(x4=False, vecs=vecs, gprs=gprs, mems=mems, acc=acc, held=held, one=one,
                dead=dead_loads(m, f, x4), hal=hal, tab_regs=tab_regs, rips=rips, res=res, m=m, consts=consts)


def dead_loads(m, f, x4):
    """The loads that no product reads (a reloaded spill): (address key, displacement, bits)."""
    out = []
    for (key, disp), w in m.loads.items():
        qs = [("mem", key, disp)] if x4 else [("mem", key, disp + 8 * k) for k in range(w // 8)]
        if not any(q in f for q in qs):
            out.append((key, disp, 8 * w))
    return out


def addr_str(key, disp):
    """The address of a load, as a site's hypotheses write it: `addrIdx` for an indexed one."""
    base, index, scale = key
    d = f"({disp})" if disp < 0 else f"{disp}"
    b = f"q{base[1]}" if isinstance(base, tuple) else f"s.regs.{base}.toBitVec"
    if index:
        return f"addrIdx {b} s.regs.{index}.toBitVec {scale} {d}"
    return f"{b} " + (f"- {-disp}" if disp < 0 else f"+ {disp}")


def prog_text(body):
    return "\n".join("  " + mn + (" " + ", ".join(ops) if ops else "") for _, mn, ops in body)


def clobbers(m):
    gs = sorted(m.written_g)
    vs = sorted(m.written_v)
    return gs, vs


def render(site, data, ns_prefix):
    if data.get("pair"):
        return render_pair(data["site"], data, ns_prefix)
    if data.get("split"):
        return render_split(data["site"], data, ns_prefix)
    x4 = data["x4"]
    start, end = site.body[0][0], site.body[-1][0]
    n = len(site.body)
    tag = f"{'X4' if x4 else 'E'}_{start}"
    pname = f"{'s' if x4 else 'e'}{start}Prog"
    tname = f"{'s' if x4 else 'e'}{start}_spec"
    gs, vs = clobbers(data["m"])
    out = []
    ap = out.append
    thm = []
    ap("module\n")
    ap("public import ProverAsm.FieldLanes64.Tactic\n")
    kind = "F192x4 * F192x4" if x4 else "F192 * F192"
    tac = "field_x4" if x4 else "field_e"
    ap(f"/-! A variant of `{kind}` of the pinned assembly, proved by `{tac}`. -/\n")
    ap(f"namespace {ns_prefix}.{tag}\n")
    if x4:
        ap("open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes\n"
           "  ProverAsm.FieldLanes64.Tactic Kraken.Stack\n")
    else:
        ap("open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE\n"
           "  ProverAsm.FieldLanes64.Tactic\n")
    ap("@[expose] public section\n")
    ap(f"/-- Lines {start} to {end} of the pinned `prover-x86v3clmul.s`. -/\n"
       f"def {pname} : Program := ⸨prog|\n{prog_text(site.body)}⸩\n")
    hn = []   # hypothesis names for the call
    hy = []   # hypothesis text
    holds = []    # the regions the frame of `hmem` holds, and the rest of the memory `R`
    if x4:
        cnt = [0, 0]
        for mask, sd, key in data["items"]:
            nm = f"h{'ab'[sd]}{cnt[sd]}"
            cnt[sd] += 1
            if key[0] == "in":
                hy.append(f"({nm} : s.zmms.get (⸨reg| %ymm{key[2]} ⸩) = {vec_str(mask, sd)})")
            else:
                hy.append(f"({nm} : Mem.loadInt s.dmem ({addr_str(key[1], key[2])}) 32 = "
                          f"some (({vec_str(mask, sd)}).toNat : Int))")
            hn.append(nm)
        for r in data["tab_regs"]:
            nm = f"hT{r}" if len(data["tab_regs"]) > 1 else "hT"
            hy.append(f"({nm} : s.zmms.get (⸨reg| %ymm{r} ⸩) = gSpillTable .W256)")
            hn.append(nm)
    else:
        i = 0

        def add(text):
            nonlocal i
            hy.append(f"(h{i} : {text})")
            hn.append(f"h{i}")
            i += 1
        free = []    # a qword of an operand's load that no product reads: a free value

        def lane_str(mk, sd, paren=True):
            """A lane's value: its form, the constant first factor's coefficient (`one`), or a free value."""
            if mk is None:
                free.append(f"e{len(free)}")
                return free[-1]
            if data.get("one") and sd == 0:
                return "1" if mk & 1 else "0"
            return coef_str(mk, sd, paren)
        for vs_, gs_ in zip(data["vecs"], data["gprs"]):
            for r, m0, m1, sd in vs_:
                add(f"s.zmms.get (⸨reg| %xmm{r} ⸩) = pair {lane_str(m0, sd)} {lane_str(m1, sd)}")
            for g, mask, sd in gs_:
                add(f"s.regs.get (⸨reg| %{g} ⸩) = {lane_str(mask, sd, False)}")
        for key, disp, w, masks, sd in sorted(data["mems"], key=lambda t: t[4]):
            qs = []
            for mk in masks:
                if mk is None:
                    qs.append(f"e{len(free)}")
                    free.append(qs[-1])
                else:
                    qs.append(coef_str(mk, sd, True))
            val = qs[0] if w == 8 else f"(pair {qs[0]} {qs[1]})"
            if (key, disp) in data["held"]:
                holds.append(f"({w}, {addr_str(key, disp)}, ({val}.toNat : Int))")
            else:
                add(f"Mem.loadInt s.dmem ({addr_str(key, disp)}) {w} = some ({val}.toNat : Int)")
        for r in data["tab_regs"]:
            add(f"s.zmms.get (⸨reg| %xmm{r} ⸩) = FieldE.gSpill")
        for text in data.get("extra", []):
            add(text)
        for t, (label, val) in enumerate(data.get("rip_consts", [])):
            hy.append(f"(hk{t} : Mem.loadInt s.dmem (Kraken.label! \"{label}\").toBitVec 16 = some (({val}).toNat : Int))")
            hy.append(f"(hkal{t} : isAligned 16 (Kraken.label! \"{label}\").toBitVec = true)")
            hn += [f"hk{t}", f"hkal{t}"]
    # A site that spills owns its table in the frame of `hmem`, so that a load of it after a store reads it.
    spill = any(k is None for _, k in data["res"]) if x4 else bool(data["m"].stores)
    for t, label in enumerate(data["rips"]):
        w = 32 if x4 else 16
        suf = "" if t == 0 else str(t + 1)
        gname = "(gSpillTable .W256)" if x4 else "FieldE.gSpill"
        if spill:
            holds.append(f"({w}, (Kraken.label! \"{label}\").toBitVec, ({gname}.toNat : Int))")
        else:
            hy.append(f"(ht{suf} : Mem.loadInt s.dmem (Kraken.label! \"{label}\").toBitVec {w} = "
                      f"some ({gname}.toNat : Int))")
            hn.append(f"ht{suf}")
        hy.append(f"(htal{suf} : isAligned {w} (Kraken.label! \"{label}\").toBitVec = true)")
        hn.append(f"htal{suf}")
    params = "" if x4 or not free else "    (" + " ".join(free) + " : BitVec 64)\n"
    ptrs = {b[1] for (b, _, _), _ in data["m"].loads if isinstance(b, tuple)}
    for i, (key, disp, bits) in enumerate(data["dead"]):
        if not x4 and key == ("rsp", None, 1) and disp in ptrs:
            # A pointer the program loads and then reads through.
            params += f"    (q{disp} : BitVec {bits})\n"
            hy.append(f"(hq{disp} : Mem.loadInt s.dmem ({addr_str(key, disp)}) {bits // 8} = some (q{disp}.toNat : Int))")
            hn.append(f"hq{disp}")
            continue
        params += f"    (d{i} : BitVec {bits})\n"
        if not x4 and (key, disp) in data["held"]:
            holds.append(f"({bits // 8}, {addr_str(key, disp)}, (d{i}.toNat : Int))")
            continue
        hy.append(f"(hd{i} : Mem.loadInt s.dmem ({addr_str(key, disp)}) {bits // 8} = some (d{i}.toNat : Int))")
        hn.append(f"hd{i}")
    mm_line = "(∀ r : RegMm, " + " → ".join(f"r ≠ .mm{v}" for v in vs) + " → z.get512 r = s.zmms.get512 r)"
    thm.append((f"set_option maxHeartbeats {HEARTBEATS} in\n" if n > LONG else "") + f"theorem {tname} [Kraken.Labels] (n : Fin {n} → Nat) (s : MachineData) (pc : Int64)\n"
       f"    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) "
       + ("(a b : Fin 3 → BitVec 256)\n    (R : Mem 64 → Prop) (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)\n"
          if x4 else f"({'' if data.get('one') else 'a '}b{' c' if data['acc'] else ''} : F192)\n"
          + ("    (R : Mem 64 → Prop)\n" if data["m"].stores else "")
          + ("    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)\n" if data["hal"] else "")) + params)
    for h in hy:
        thm.append(f"    {h}\n")
    if x4:
        stores = data["res"]
        slot = lambda off: f"(s.regs.rsp.toBitVec + {off})"
        spills = [o for o, k in stores if k is None]
        dm, w = "s.dmem", 0
        for off, k in stores:
            if k is None:
                val, w = f"(w {w}).toInt", w + 1
            else:
                val = f"(v {k}).toInt"
            dm = f"Mem.storeInt {dm if dm == 's.dmem' else '(' + dm + ')'} {slot(off)} 32 {val}"
        if spills:
            # `field_x4s` reads the table through `loadInt_ownedL`: `Holds` alone in the frame.
            frame = "R" if not holds else "(Holds " + holds[0][1:-1].replace(", ", " ", 2) + " ⋆ R)"
            thm.append("    (hmem : OwnedL [" + ", ".join(f"(32, s.regs.rsp.toBitVec + {o})" for o, _ in stores)
                       + f"] {frame} s.dmem)\n")
            thm.append(f"    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256) (w : Fin {len(spills)} → BitVec 256), "
                       "v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →\n")
        else:
            thm.append(f"    (hmem : Owned3 {slot(stores[0][0])} {slot(stores[1][0])} {slot(stores[2][0])} R s.dmem)\n")
            thm.append("    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →\n")
        thm.append(f"      {mm_line} →\n"
                   "      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)\n"
                   f"        {{ s with zmms := z, dmem := ({dm}) }}).All post) :\n")
        call = (f"  field_x4s {pname} hpost hmem hal {len(spills)} [{', '.join(hn)}]\n" if spills else
                f"  {tac} {pname} hpost hmem hal [{', '.join(hn)}]\n")
    else:
        (kind, where), gp = data["res"]
        gl = "".join(f"r ≠ .{g} → " for g in gs)
        stores = data["m"].stores
        binders = "(regs : Reg64s) (z : RegZmms) (st : StatusFlags)"
        # The accumulator: `c`, or (`acc=2`) its low two coefficients, its high one zero.
        acc_e = {False: "", True: "c.toE + ", 2: "(⟨c.c0, c.c1, 0⟩ : F192).toE + "}[data["acc"]]
        if kind == "v":
            lows = [f"(z.get (⸨reg| %xmm{where} ⸩)).lane 64 {i}" for i in (0, 1)]
        elif kind == "g":
            lows = [f"regs.get (⸨reg| %{g} ⸩)" for g in where]
        else:
            lows = [f"v.lane 64 {i}" for i in (0, 1)]
            binders += " (v : BitVec 128)"
        # The other stored values: `w` of the vector registers', `g` of the general registers'.
        k = sum(1 for i, st in enumerate(stores) if st[1] == 2 and not (kind == "m" and i == where))
        k8 = sum(1 for st in stores if st[1] == 1)
        if k:
            binders += f" (w : Fin {k} → BitVec 128)"
        if k8:
            binders += f" (g : Fin {k8} → BitVec 64)"
        dm, j, j8 = "s.dmem", 0, 0
        keys = data["m"].store_keys
        for i, ((off, nq, _), key) in enumerate(zip(stores, keys)):
            if kind == "m" and i == where:
                val = "v.toInt"
            elif nq == 1:
                val, j8 = f"(g {j8}).toInt", j8 + 1
            else:
                val, j = f"(w {j}).toInt", j + 1
            dm = (f"Mem.storeInt {dm if dm == 's.dmem' else '(' + dm + ')'} ({addr_str(key, off)}) {8 * nq} "
                  f"{val}")
        if stores:
            thm.append("    (hmem : OwnedL [" + ", ".join(f"({8 * nq}, {addr_str(key, o)})"
                                                     for (o, nq, _), key in zip(stores, keys))
                       + f"] (HoldsL [{', '.join(holds)}] R) s.dmem)\n")
        value = (f"      F192.toE ⟨{lows[0]}, {lows[1]},\n"
                 f"        regs.get (⸨reg| %{gp} ⸩)⟩ = {acc_e}{'(⟨1, 0, 0⟩ : F192)' if data.get('one') else 'a'}.toE * b.toE →\n")
        if "facts" in data:
            value = "".join(f"      {fact} →\n" for fact in data["facts"])
        thm.append(f"    (hpost : ∀ {binders},\n"
           f"      (∀ r : Reg64, {gl}regs.get64 r = s.regs.get64 r) →\n"
           f"      {mm_line} →\n"
           + value +
           "      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)\n"
           "        { s with regs, zmms := z, status := st"
           + (f", dmem := ({dm}) }}).All post) :\n" if stores else " }).All post) :\n"))
        if stores:
            call = (f"  field_es {pname} hpost hmem {'hal ' if data['hal'] else ''}{int(kind == 'm')} {k}"
                    f"{f' {k8}' if k8 else ''} "
                    f"[{', '.join(hn)}]\n")
        elif "facts" in data:
            call = f"  field_ep {pname} hpost {'hal ' if data['hal'] else ''}{len(data['facts'])} [{', '.join(hn)}]\n"
        else:
            call = f"  {tac} {pname} hpost {'hal ' if data['hal'] else ''}[{', '.join(hn)}]\n"
    thm.append(f"    (Directives.interp (List.zipWith Kraken.Sized.mk {pname} (List.ofFn n)) s pc ret).All post := by\n")
    thm.append(call)
    ap("".join(thm))
    if data.get("part"):
        # A part of a split site (`render_split`): its program and its theorem.
        return out[-2], out[-1]
    ap("end\n")
    ap(f"end {ns_prefix}.{tag}\n")
    text = "\n".join(out)
    return tag, text


# --- A site split at a branch -----------------------------------------------------------------------------------

def control(mn):
    return mn == "label" or mn.startswith("j") or mn in ("testq", "testl", "cmpq", "cmpl")


def split_parts(site, line_root):
    """An `E` site whose low coefficients the code between its products' instructions tests or loops over: the
    instructions up to the low coefficients (`A`), the ones between that the site skips, and the ones from its last
    product to the high coefficient (`B`), with the `xorq`s after it up to a compare (the compiler folds the last
    `xorq` of the reduction into the compare)."""
    body = site.body
    mine = [k for k, (no, _, _) in enumerate(body) if line_root.get(no) == site.root]
    cf = [k for k, (_, mn, _) in enumerate(body) if control(mn)]
    last = max(k for k, (_, mn, _) in enumerate(body) if mn == "vpclmulqdq")
    before = [k for k in cf if k < last]
    if not cf or not before:
        raise Unhandled("control flow")
    a_end = max(k for k in mine if k < cf[0])
    b_start = min(k for k in mine if k > before[-1])
    func = site.func
    pos = {no: k for k, (no, _, _) in enumerate(func)}
    k0, k1 = pos[body[b_start][0]], pos[body[b_start][0]]
    while k1 + 1 < len(func) and not control(func[k1 + 1][1]) and (
            func[k1 + 1][0] <= body[-1][0] or (func[k1 + 1][1] == "xorq" and all(greg(o) for o in func[k1 + 1][2]))):
        k1 += 1
    a, b = body[:a_end + 1], func[k0:k1 + 1]
    mid = func[pos[a[-1][0]] + 1:k0]
    if any(control(mn) for _, mn, _ in b):
        raise Unhandled("control flow after the last product")
    return a, mid, b


def skipped(mid):
    """The instructions that stand for the skipped ones in a run of a split site: its `G_SPILL` table loads, and a
    value of its own (`poison`) in each other register it writes."""
    out, tables, written = [], {}, set()
    for no, mn, ops in mid:
        if mn == "label" or mn.startswith("j") or not ops:
            continue
        if mn == "vmovdqa" and ops[0].startswith(".LCPI") and vreg(ops[1]):
            out.append((no, mn, ops))
            tables[vreg(ops[1])[1]] = ops[0].split("(")[0]
            written.discard(f"v{vreg(ops[1])[1]}")
            continue
        dst = fs.loc(ops[-1])
        if dst and dst.startswith("m:") and mn not in ("testq", "testl", "cmpq", "cmpl"):
            raise Unhandled("a skipped store")
        if dst and not dst.startswith("m:") and mn not in ("testq", "testl", "cmpq", "cmpl"):
            out.append((no, "poison", [dst]))
            written.add(dst)
            if dst.startswith("v"):
                tables.pop(int(dst[1:]), None)
    return out, tables, written


def e_result_split(mm, ref):
    """The places of a split site's result: the register of the low coefficients where `A` ends, and the two general
    registers whose `xor` is the high one at the end."""
    step, vec, _ = mm.marks["A"]
    lows = sorted(r for r, ls in vec.items() if (ls.get(0), ls.get(1)) == tuple(ref[:2]))
    late = sorted(g for g, st in mm.written_g.items() if st > step)
    highs = [(g, h) for i, g in enumerate(late) for h in late[i + 1:] if mm.gpr[g] ^ mm.gpr[h] == ref[2]]
    if not lows or not highs:
        return None
    return ("v", lows[0]), highs[0]


def form_of(atoms, f, side):
    """The coefficient form (mask, side) of a value that is the `xor` of inputs, by the mapping."""
    keys = [varkey(a, False) for a in atoms]
    if not keys or any(k not in f for k in keys) or len({side[k] for k in keys}) != 1:
        raise Unhandled("a split site's value of another form")
    mask = 0
    for k in keys:
        mask ^= f[k]
    return mask, side[keys[0]]


def analyse_split(site, consts, rng, line_root):
    """A site split at a branch (`split_parts`): the whole of its products is solved on the run of `A`, the skipped
    instructions (`skipped`) and `B`; each part is a theorem, `B`'s hypotheses on what `A` leaves its facts."""
    a, mid, b = split_parts(site, line_root)
    run, mid_tables, mid_written = skipped(mid)
    whole = Site(site.shape, a + [(None, "mark", ["A"])] + run + b, site.root)
    sym = Sym()
    m = Machine(sym, consts, ptr_stores=True)
    m.run(whole.body)
    tables = find_tables(sym, consts, False)
    prods = []
    for x, y, imm_ in sym.products:
        if x is None or y is None:
            raise Unhandled("a product of a computed value")
        if any(t[0] in ("imm", "rip") for t in x | y) or not x or not y:
            raise Unhandled("constant operand")
        pair = (frozenset(varkey(t, False) for t in x), frozenset(varkey(t, False) for t in y))
        if pair not in prods and pair[::-1] not in prods:
            prods.append(pair)
    if len(prods) != 6:
        raise Unhandled(f"{len(prods)} distinct products, not six")
    if m.stores:
        raise Unhandled("a split site that stores")
    sols, sides = candidates(prods, {v: i for i, v in enumerate(livein_vars(m, False))}, False)
    for sd in sides:
        for f in sols:
            res = simulate(whole, f, sd, tables, consts, rng, False, split=True)
            if res is not None:
                return finish_split(site, (a, mid_tables, mid_written, b), f, sd, m, res, consts)
    raise Unhandled("no mapping reproduces the product")


def finish_split(site, parts, f, side, m, res, consts):
    a, mid_tables, mid_written, b = parts
    (_, lo), (g1, g2) = res
    _, vec_a, gpr_a = m.marks["A"]
    sym_a, sym_b = Sym(), Sym()
    ma, mb = Machine(sym_a, consts), Machine(sym_b, consts)
    ma.run(a)
    mb.run(b)
    # What `B` reads that `A` writes: a product, or a value of the inputs, `A`'s fact and `B`'s hypothesis.
    facts, extra, written = [], [], set()

    def value(r):
        if r in ma.vprod:
            (x, y), = ma.vprod[r]
            (mx, sx), (my, sy) = sorted([form_of(x, f, side), form_of(y, f, side)], key=lambda t: t[1])
            return f"BitVec.clmul {coef_str(mx, sx, True)} {coef_str(my, sy, True)}"
        lanes = [form_of(vec_a[r][k], f, side) for k in (0, 1)]
        return "pair " + " ".join(coef_str(mk, sd, True) for mk, sd in lanes)
    for r in sorted({rd[1] for rd in mb.reads if rd[0] == "v"}, key=lambda r: mb.reads.index(
            next(rd for rd in mb.reads if rd[0] == "v" and rd[1] == r))):
        if r in mid_tables or f"v{r}" in mid_written and r not in mid_tables:
            if r not in mid_tables:
                raise Unhandled("a split site's part reads a skipped value")
            continue
        if r in ma.written_v:
            v = value(r)
            facts.append(f"z.get (⸨reg| %xmm{r} ⸩) = {v}")
            extra.append(f"s.zmms.get (⸨reg| %xmm{r} ⸩) = {v}")
            written.add(r)
    for rd in mb.reads:
        if rd[0] == "g" and (rd[1] in ma.written_g or rd[1] in mid_written):
            raise Unhandled("a split site's part reads a general register its first part writes")
    # `B`'s own reads of the inputs, by the mapping without what `A` wrote.
    fb = {k: v for k, v in f.items() if not (k[0] == "in" and k[1] == "v" and k[2] in written)}
    tables_a = find_tables(sym_a, consts, False)
    tables_b = {t for t in find_tables(sym_b, consts, False) if not (t[0] == "v" and t[1] not in mid_tables
                                                                     and t[1] in ma.written_v)}
    dummy = (("v", lo), g1)
    da = finish(Site(site.shape, a, site.root), f, side, tables_a, ma, dummy, False, consts)
    db = finish(Site(site.shape, b, site.root), fb, side, tables_b, mb, dummy, False, consts)
    da["facts"] = [f"(z.get (⸨reg| %xmm{lo} ⸩)).lane 64 0 = (FieldE.mul a b).c0",
                   f"(z.get (⸨reg| %xmm{lo} ⸩)).lane 64 1 = (FieldE.mul a b).c1"] + facts
    db["facts"] = [f"regs.get (⸨reg| %{g1} ⸩) ^^^ regs.get (⸨reg| %{g2} ⸩) = (FieldE.mul a b).c2"]
    db["extra"] = extra
    da["part"] = db["part"] = True
    return dict(split=True, a=(Site(site.shape, a, site.root), da), b=(Site(site.shape, b, site.root), db))


def render_split(site, data, ns_prefix):
    """The module of a split site: `A`'s theorem and `B`'s, whose hypotheses on what `A` leaves are `A`'s facts."""
    tag = f"E_{site.body[0][0]}"
    pieces = [render(s_, d_, ns_prefix) for s_, d_ in (data["a"], data["b"])]
    out = ["module\n", "public import ProverAsm.FieldLanes64.Tactic\n",
           "/-! A variant of `F192 * F192` of the pinned assembly that code between its instructions branches on, in "
           "two parts, proved by `field_ep`: the low coefficients of the product (`FieldE.mul`) and the values the "
           "second part reads, then the high coefficient. -/\n",
           f"namespace {ns_prefix}.{tag}\n",
           "open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE\n"
           "  ProverAsm.FieldLanes64.Tactic\n",
           "@[expose] public section\n"]
    for d_, t_ in pieces:
        out += [d_, t_]
    out += ["end\n", f"end {ns_prefix}.{tag}\n"]
    return tag, "\n".join(out)


# --- Two interleaved `F192x4` products --------------------------------------------------------------------------

STACK = ("rsp", None, 1)


def pair_sides(side, g):
    """The sides of a product's variables, `a b` for the first, `c d` for the second."""
    return {k: v + 2 * g for k, v in side.items()}


def simulate_pair(site, f, side, tables, consts, rng, alias, use=None):
    """Run the program of two products on random coefficients, a shared factor's (`alias`) the first product's;
    each store's (product, coefficient, accumulator) or None for another value, and the results left in registers
    ((product, coefficient), register, accumulator), if every trial agrees, else None. A form is (mask, atoms); an
    accumulator is the set of atoms or other inputs (at most two) that the program adds to the coefficient."""
    found = None
    for trial in range(4):
        coef = [[[rng.getrandbits(64) for _ in range(4)] for _ in range(3)] for _ in range(4)]
        for t, s0 in alias.items():
            coef[t] = coef[s0]
        junk, av = {}, {}

        def init(atom):
            if use is not None and atom[0] in ("mem", "in") and not (atom[0] == "in" and atom[1] == "g"):
                # A gathered site: a variable per qword, of the lane whose products read it.
                key = varkey(atom, False)
                if atom[0] == "in" and ("v", atom[2]) in tables:
                    data = GSPILL16 * 2
                    return int.from_bytes(data[8 * (atom[3] % 2):8 * (atom[3] % 2) + 8], "little")
                if key in f:
                    return form_value(f[key][0], side[key], coef, use[key])
                return junk.setdefault((key, 0), rng.getrandbits(64))
            if atom[0] in ("mem", "in") and not (atom[0] == "in" and atom[1] == "g"):
                key, lane = varkey(atom, True), atom[3]
                if atom[0] == "in" and ("v", atom[2]) in tables:
                    data = GSPILL16 * 2
                    return int.from_bytes(data[8 * (lane % 2):8 * (lane % 2) + 8], "little")
            else:
                key, lane = atom, 0
            if key in f:
                mask, atoms = f[key]
                v = form_value(mask, side[key], coef, lane)
                for a in atoms:
                    v ^= av.setdefault((a, lane), rng.getrandbits(64))
                return v
            return junk.setdefault((key, lane), rng.getrandbits(64))

        mm = Machine(Conc(init, consts), consts, forward=True)
        mm.run(site.body)
        refs = [[ref_mul([coef[2 * g][i][e] for i in range(3)], [coef[2 * g + 1][i][e] for i in range(3)])
                 for e in range(4)] for g in range(2)]
        # The values of the inputs, by lane: those of a form, and the others (`junk`).
        values = {}
        for key in (f if use is None else ()):
            if key[0] == "in" and key[1] == "v":
                values[key] = tuple(init(("in", "v", key[2], e)) for e in range(4))
            elif key[0] == "mem":
                values[key] = tuple(init(("mem", key[1], key[2] + 8 * e, e)) for e in range(4))
        lanes_of = collections.defaultdict(dict)
        for (a, lane), v in junk.items():
            lanes_of[a][lane] = v
        if use is None:
            values.update({a: tuple(ls[e] for e in range(4)) for a, ls in lanes_of.items() if len(ls) == 4})
        by_value = {}
        for a, v in values.items():
            by_value.setdefault(v, a)

        def acc(lanes, want):
            """The inputs (at most two) the program adds to `want` to leave `lanes`, or None."""
            if any(x is None for x in lanes):
                return None
            d = tuple(x ^ y for x, y in zip(lanes, want))
            if not any(d):
                return frozenset()
            if d in by_value:
                return frozenset([by_value[d]])
            for (a, va), (b, vb) in itertools.combinations(values.items(), 2):
                if tuple(x ^ y for x, y in zip(va, vb)) == d:
                    return frozenset([a, b])
            return None

        def hits(lanes):
            out = []
            for g in range(2):
                for k in range(3):
                    s = acc(lanes, [refs[g][e][k] for e in range(4)])
                    if s is not None:
                        out.append((len(s), (g, k, s)))
            return min(out, key=lambda t: t[0])[1] if out else None
        tags = [hits(lanes) for _, _, lanes in mm.stores]
        # A result no store holds, in a register at the end: the last written.
        regs = []
        stored = {t[:2] for t in tags if t}
        for g in range(2):
            for k in range(3):
                if (g, k) in stored:
                    continue
                want = [refs[g][e][k] for e in range(4)]
                rs = []
                for r in mm.written_v:
                    s = acc([mm.vec[r].get(e) for e in range(4)], want)
                    if s is not None:
                        rs.append((mm.written_v[r], -len(s), r, s))
                if rs:
                    _, _, r, s = max(rs, key=lambda t: t[:3])
                    regs.append(((g, k), r, s))
        res = (tuple(tags), tuple(regs))
        if found is not None and found != res:
            return None
        found = res
    return found


def covered(res, gs=(0, 1)):
    """Whether the stores and the registers of `simulate_pair`'s result hold every coefficient of the products
    `gs`."""
    tags, regs = res
    have = {t[:2] for t in tags if t} | {gk for gk, _, _ in regs}
    return all((g, k) in have for g in gs for k in range(3))


def analyse_pair(site, consts, rng, line_root):
    """Two `F192x4` products whose programs interleave, as one program; or one (`site.roots` of one root) that
    loads a slot it stored, which `analyse_site` does not handle."""
    sym = Sym()
    m = Machine(sym, consts, forward=True)
    steps = []
    clmul = sym.clmul

    def tagged(x, y, imm_, j):
        steps.append(m.step)
        return clmul(x, y, imm_, j)
    sym.clmul = tagged
    m.run(site.body)
    tables = find_tables(sym, consts, True)
    if len([t for t in tables if t[0] == "rip"]) > 1:
        raise Unhandled("two tables")
    groups = []
    sames = []
    for root in site.roots:
        recs = []
        for (x, y, imm_), st in zip(sym.products, steps):
            if line_root.get(site.body[st][0]) != root:
                continue
            if x is None or y is None:
                raise Unhandled("a product of a computed value")
            if any(a[0] in ("imm", "rip") for a in x | y) or not x or not y:
                raise Unhandled("constant operand")
            recs.append(((frozenset(varkey(a, True) for a in x), frozenset(varkey(a, True) for a in y)), imm_))
        prods, same = karatsuba_products(recs)
        for kx, ky in prods:
            if any(v[0] == "in" and v[1] == "v" and ("v", v[2]) in tables for v in kx | ky):
                raise Unhandled("a table is a product operand")
        groups.append(prods)
        sames.append(same)
    # The products may share a factor (`a * b` and `c * b`): a variable both read is one side of both.
    vs = [set().union(*[x | y for x, y in ps]) for ps in groups]
    shared = vs[0] & vs[1] if len(vs) == 2 else set()
    if len(m.stores) < 3 * len(groups) or any(st[1] != 4 for st in m.stores):
        raise Unhandled(f"fewer than {3 * len(groups)} stores")
    slots = []
    for (off, _, _), key in zip(m.stores, m.store_keys):
        if (key, off) not in slots:
            slots.append((key, off))
    if any(ka == kb and abs(a - b) < 32 for i, (ka, a) in enumerate(slots) for kb, b in slots[i + 1:]):
        raise Unhandled("stores to overlapping slots")
    if any(key != STACK and any(lk == STACK and ls > ss for lk, _, ls in m.load_steps)
           for key, ss in zip(m.store_keys, m.store_steps)):
        raise Unhandled("a stack load after a store through a pointer")
    # A pointer load of an owned slot before the program stores to it reads the value the slot held at the start: a
    # hypothesis, which a load past the stores to other slots reads (`apartAll_of`).
    first_store = {}
    for (off, _, _), key, st in zip(m.stores, m.store_keys, m.store_steps):
        first_store.setdefault((key, off), st)
    owned = {(lk, d) for lk, d, st in m.load_steps
             if lk != STACK and (lk, d) in first_store and m.load_widths[(lk, d)] == {32} and st < first_store[(lk, d)]}
    # Another pointer load the frame holds is apart from the slots the program owns: a load of a stored slot would
    # make the statement's memory hypothesis false.
    if any(lk != STACK and lk == sk and d < off + 32 and off < d + w and (lk, d) not in owned
           for (lk, d), w in m.loads.items() for sk, off in slots):
        raise Unhandled("a pointer load of a slot the program stores to")
    # The inputs in the order the program first reads them, registers and loads: a variable read earlier is the
    # free one, an atom, when the products leave one of a sum free.
    first = sorted([(st, 0, i, ("in", "g", r[1]) if r[0] == "g" else ("in", "v", r[1]))
                    for i, (r, st) in enumerate(zip(m.reads, m.read_steps))]
                   + [(st, 1, i, ("mem", key, disp)) for i, (key, disp, st) in enumerate(m.load_steps)])
    rank = {}
    for *_, v in first:
        rank.setdefault(v, len(rank))
    cands = []
    for ps, same in zip(groups, sames):
        try:
            plain = candidates(ps, {v: i for i, v in enumerate(livein_vars(m, True))}, True, same=same)
        except Unhandled:
            plain = ([], None)
        try:
            atoms = candidates(ps, rank, True, atoms=True, same=same)
        except Unhandled:
            atoms = ([], None)
        if not plain[0] and not atoms[0]:
            raise Unhandled("the products are not Karatsuba's")
        sides = plain[1] or atoms[1]
        cands.append(([{k: (v, ()) for k, v in f.items()} for f in plain[0]], atoms[0], sides))

    def merged(trial):
        """Both products' forms and sides. A variable both products read is a factor they share: the second
        product's side of it is the first's (`alias`, `{2 + t: s}`), and it has one form in both."""
        ff, ss = dict(trial[0][0]), dict(trial[0][1])
        alias = {}
        if len(trial) == 1:
            return ff, ss, alias
        for k in shared:
            if ff[k] != trial[1][0][k] or alias.setdefault(trial[1][1][k], ss[k]) != ss[k]:
                return None
        for k, v in trial[1][0].items():
            if k not in shared:
                ff[k], ss[k] = v, alias.get(trial[1][1][k], trial[1][1][k])
        return ff, ss, alias
    chosen = None
    # The cheapest forms first (`candidates` sorts them), then a product's forms with atoms (a factor read as a
    # sum of inputs, an accumulator); a bound keeps the search to seconds.
    for pass_ in range(2):
        fs_ = [c[0][:6] if pass_ == 0 or not c[1] else c[1][:6] for c in cands]
        for trial in itertools.product(*[itertools.product(c[2], fc) for c, fc in zip(cands, fs_)]):
            mg = merged([(fg, pair_sides(sg, g)) for g, (sg, fg) in enumerate(trial)])
            if mg is None:
                continue
            res = simulate_pair(site, mg[0], mg[1], tables, consts, rng, mg[2])
            if res is not None and covered(res, range(len(groups))):
                chosen = mg
                break
        if chosen:
            break
    if chosen is None:
        raise Unhandled("no mapping reproduces the products")
    f, side, alias = chosen
    res = simulate_pair(site, f, side, tables, consts, rng, alias)
    if res is None or not covered(res, range(len(groups))):
        raise Unhandled("no mapping reproduces the products")
    tags, inregs = res
    if len({t[:2] for t in tags if t}) != len({t for t in tags if t}):
        raise Unhandled("a coefficient stored with two accumulators")
    dead = dead_loads(m, f, True)
    named = set(f) | {("mem", key, disp) for key, disp, _ in dead}
    if any(a not in named and not (a[0] == "in" and a[1] == "v")
           for s in [t[2] for t in tags if t] + [s for _, _, s in inregs] for a in s):
        raise Unhandled("an accumulator of another input")
    order = livein_vars(m, True)
    mems = [(f[k], side[k], k) for k in f if k[0] == "mem"]
    regs = [(f[k], side[k], k) for k in order if k in f and k[0] == "in"]
    items = sorted(regs + mems, key=lambda t: (t[1], t[0][0], len(t[0][1]),
                                               order.index(t[2]) if t[2] in order else 1000 + t[2][2]))
    hal = any(a and k == STACK for a, k in zip(m.store_aligned, m.store_keys)) or any(key == STACK for key, _ in m.aligned)
    return dict(pair=True, items=items, dead=dead, tables=tables, tags=tags, inregs=inregs, slots=slots,
                hal=hal, m=m, alias=alias, rank=rank, groups=len(groups), owned=owned)


def render_pair(site, data, ns_prefix):
    m = data["m"]
    start, end = site.body[0][0], site.body[-1][0]
    n = len(site.body)
    tag = f"X4_{start}"
    pname, tname = f"s{start}Prog", f"s{start}_spec"
    gs, vs = clobbers(m)
    # The atoms: a dead load is `d i`, another input `e i`, named in the order of the hypotheses.
    names = {("mem", key, disp): f"d{i}" for i, (key, disp, _) in enumerate(data["dead"])}
    atom_params = []

    def atom(a):
        if a not in names:
            names[a] = f"e{len(atom_params)}"
            atom_params.append(a)
        return names[a]
    for (_, atoms), _, _ in data["items"]:
        for a in atoms:
            atom(a)
    forms = {k: (form, sd) for form, sd, k in data["items"]}
    accs = [t[2] for t in data["tags"] if t] + [s for _, _, s in data["inregs"]]
    for s in accs:
        for a in sorted(s, key=lambda a: data["rank"].get(a, len(data["rank"]))):
            if a not in forms:
                atom(a)

    def vname(form, sd):
        mask, atoms = form
        return " ^^^ ".join([f"{'abcd'[sd]} {i}" for i in range(3) if mask >> i & 1] + [names[a] for a in atoms])

    def acc_str(s):
        """The inputs an accumulator adds, by their values: a form's, or the input's name."""
        parts = []
        for a in sorted(s, key=lambda a: data["rank"].get(a, len(data["rank"]))):
            v = vname(*forms[a]) if a in forms else names[a]
            parts.append(f"({v})" if "^^^" in v else v)
        return "".join(f"{p} ^^^ " for p in parts)
    hy, hn, holds = [], [], []
    cnt = [0, 0, 0, 0]
    for form, sd, key in data["items"]:
        nm = f"h{'abcd'[sd]}{cnt[sd]}"
        cnt[sd] += 1
        val = vname(form, sd)
        if key[0] == "in":
            hy.append(f"({nm} : s.zmms.get (⸨reg| %ymm{key[2]} ⸩) = {val})")
            hn.append(nm)
        elif key[1] == STACK or key[1:] in data["owned"]:
            hy.append(f"({nm} : Mem.loadInt s.dmem ({addr_str(key[1], key[2])}) 32 = some (({val}).toNat : Int))")
            hn.append(nm)
        else:
            holds.append(f"(32, {addr_str(key[1], key[2])}, (({val}).toNat : Int))")
    params = ""
    for i, (key, disp, bits) in enumerate(data["dead"]):
        params += f"    (d{i} : BitVec {bits})\n"
        if key == STACK or (key, disp) in data["owned"]:
            # `hl`, as the hypotheses of the fourth factor are `hd`.
            hy.append(f"(hl{i} : Mem.loadInt s.dmem ({addr_str(key, disp)}) {bits // 8} = some (d{i}.toNat : Int))")
            hn.append(f"hl{i}")
        else:
            holds.append(f"({bits // 8}, {addr_str(key, disp)}, (d{i}.toNat : Int))")
    if atom_params:
        params += "    (" + " ".join(names[a] for a in atom_params) + " : BitVec 256)\n"
    for a in atom_params:
        if a not in forms:
            hy.append(f"(h{names[a]} : s.zmms.get (⸨reg| %ymm{a[2]} ⸩) = {names[a]})")
            hn.append(f"h{names[a]}")
    if data.get("gather"):
        hy, hn, holds, params = list(data["g_hy"]), list(data["g_hn"]), list(data["g_holds"]), data["g_params"]
    for r in sorted(t[1] for t in data["tables"] if t[0] == "v"):
        hy.append(f"(hT{r} : s.zmms.get (⸨reg| %ymm{r} ⸩) = gSpillTable .W256)")
        hn.append(f"hT{r}")
    for t in sorted(t[1] for t in data["tables"] if t[0] == "rip"):
        holds.append(f"(32, (Kraken.label! \"{t}\").toBitVec, ((gSpillTable .W256).toNat : Int))")
        hy.append(f"(htal : isAligned 32 (Kraken.label! \"{t}\").toBitVec = true)")
        hn.append("htal")
    for i, (key, disp) in enumerate(sorted(k for k in m.aligned if k[0] != STACK)):
        hy.append(f"(hpal{i} : isAligned 32 ({addr_str(key, disp)}) = true)")
        hn.append(f"hpal{i}")
    dm, w = "s.dmem", 0
    for (off, _, _), key, t in zip(m.stores, m.store_keys, data["tags"]):
        if t is None:
            val, w = f"(w {w}).toInt", w + 1
        else:
            val = f"{'vu'[t[0]]}{t[1]}.toInt"
        dm = f"Mem.storeInt {dm if dm == 's.dmem' else '(' + dm + ')'} ({addr_str(key, off)}) 32 {val}"
    mm_line = "(∀ r : RegMm, " + " → ".join(f"r ≠ .mm{v}" for v in vs) + " → z.get512 r = s.zmms.get512 r)"
    out = ["module\n", "public import ProverAsm.FieldLanes64.Tactic\n",
           ("/-! Two variants of `F192x4 * F192x4` of the pinned assembly whose programs interleave, proved by "
            "`field_x4p`. -/\n" if data["groups"] == 2 else
            "/-! A variant of `F192x4 * F192x4` of the pinned assembly that reloads a value it stored, proved by "
            "`field_x4p`. -/\n"),
           f"namespace {ns_prefix}.{tag}\n",
           "open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes\n"
           "  ProverAsm.FieldLanes64.Tactic Kraken.Stack\n",
           "@[expose] public section\n",
           f"/-- Lines {start} to {end} of the pinned `prover-x86v3clmul.s`. -/\n"
           f"def {pname} : Program := ⸨prog|\n{prog_text(site.body)}⸩\n"]
    # A gathered site's steps rewrite its views and the gather's lane lemmas too: twice the budget per instruction.
    beats = HEARTBEATS * (n // LONG + 1) * (2 if data.get("gather") else 1)
    thm = [f"set_option maxHeartbeats {beats} in\n"
           f"theorem {tname} [Kraken.Labels] (n : Fin {n} → Nat) (s : MachineData) (pc : Int64)\n"
           "    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) ("
           + " ".join(x for i, x in enumerate("abcd"[:2 * data["groups"]]) if i not in data["alias"])
           + " : Fin 3 → BitVec 256)\n"
           "    (R : Mem 64 → Prop)" + (" (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)" if data["hal"] else "") + "\n"
           + params]
    thm += [f"    {h}\n" for h in hy]
    k = sum(t is None for t in data["tags"])
    thm.append("    (hmem : OwnedL [" + ", ".join(f"(32, {addr_str(k, o)})" for k, o in data["slots"])
               + "]\n      (HoldsL [" + ", ".join(holds) + "] R) s.dmem)\n")
    # A stored coefficient is a variable `v i` (`u i` for the second product), equal to the product's; one left
    # in a register is that register's value.
    stored = sorted({t for t in data["tags"] if t}, key=lambda t: t[:2])
    cd = ["abcd"[data["alias"].get(t, t)] for t in (2, 3)]
    mul = ["(F192x4.mul ⟨a⟩ ⟨b⟩).regs", f"(F192x4.mul ⟨{cd[0]}⟩ ⟨{cd[1]}⟩).regs"]
    facts = [f"{'vu'[g]}{i} = {acc_str(s)}{mul[g]} {i}" for g, i, s in stored]
    facts += [f"z.get (⸨reg| %ymm{r} ⸩) = {acc_str(s)}{mul[g]} {i}" for (g, i), r, s in data["inregs"]]
    thm.append("    (hpost : ∀ (z : RegZmms)"
               + (" (" + " ".join(f"{'vu'[g]}{i}" for g, i, _ in stored) + " : BitVec 256)" if stored else "")
               + (f" (w : Fin {k} → BitVec 256)" if k else "")
               + ",\n      " + " → ".join(facts) + " →\n"
               f"      {mm_line} →\n"
               "      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)\n"
               f"        {{ s with zmms := z, dmem := ({dm}) }}).All post) :\n")
    thm.append(f"    (Directives.interp (List.zipWith Kraken.Sized.mk {pname} (List.ofFn n)) s pc ret).All post := by\n")
    views = data.get("g_views", [])
    thm += [text for _, text in views]
    thm.append(f"  field_x4p {pname} hpost hmem {'hal ' if data['hal'] else ''}{len(stored)} {k} {len(facts)} "
               f"[{', '.join(hn)}]" + (f" views [{', '.join(nm for nm, _ in views)}]" if views else "") + "\n")
    out += ["".join(thm), "end\n", f"end {ns_prefix}.{tag}\n"]
    return tag, "\n".join(out)


# --- `F192x4` products whose factors' lanes are gathered ---------------------------------------------------------

def lane_of_product(imm_, j):
    """The qword lane a `vpclmulqdq` of immediate `imm_` multiplies in its 128-bit block `j`."""
    return 2 * j + (imm_ & 1)


def analyse_gather(site, consts, rng, line_root):
    """`F192x4` products whose factors' coefficients are gathered lane by lane (`vpermq`, `vpblendd`, `vpinsrq` of
    qwords of an array of `F192`s, `F192x4::load`): each lane is a product of its own in `E`, solved as an `E` site's
    is, its inputs register lanes and memory qwords; the forms agree across the lanes and the products. A factor's
    coefficient is stated as its whole register where every lane of it holds the coefficient, else by its lanes
    (`quad`), and each qword of a pointer's array the program loads as a region the frame holds."""
    sym = Sym()
    m = Machine(sym, consts, forward=True)
    steps = []
    clmul = sym.clmul

    def tagged(x, y, imm_, j):
        steps.append((m.step, lane_of_product(imm_, j)))
        return clmul(x, y, imm_, j)
    sym.clmul = tagged
    m.run(site.body)
    tables = find_tables(sym, consts, True)
    if len([t for t in tables if t[0] == "rip"]) > 1:
        raise Unhandled("two tables")
    roots = site.roots
    # The products of each root, by lane, as sets of variables (register lanes and memory qwords).
    prods = {}
    use = {}       # variable -> the lane whose products read it
    for (x, y, imm_), (st, e) in zip(sym.products, steps):
        g = roots.index(line_root.get(site.body[st][0]))
        if x is None or y is None or not x or not y or any(a[0] in ("imm", "rip") for a in x | y):
            raise Unhandled("a gathered product of a computed value")
        pair = (frozenset(varkey(a, False) for a in x), frozenset(varkey(a, False) for a in y))
        for v in pair[0] | pair[1]:
            if use.setdefault(v, e) != e:
                raise Unhandled("an input two lanes read")
        ps = prods.setdefault((g, e), [])
        if pair not in ps and pair[::-1] not in ps:
            ps.append(pair)
    if any(len(ps) != 6 for ps in prods.values()) or len(prods) != 4 * len(roots):
        raise Unhandled("a lane with other than six products")
    rank = {}
    for r in m.reads:
        rank.setdefault(("in", "v", r[1], r[2]) if r[0] == "v" else ("in", "g", r[1]), len(rank))
    for key, disp, _ in m.load_steps:
        for q in range(0, m.loads[(key, disp)], 8):
            rank.setdefault(("mem", key, disp + q), len(rank))
    if len(m.stores) < 3 * len(roots) or any(st[1] != 4 for st in m.stores):
        raise Unhandled(f"fewer than {3 * len(roots)} stores")
    slots = []
    for (off, _, _), key in zip(m.stores, m.store_keys):
        if key != STACK:
            raise Unhandled("a gathered site that stores through a pointer")
        if (key, off) not in slots:
            slots.append((key, off))
    if any(abs(a - b) < 32 for i, (_, a) in enumerate(slots) for _, b in slots[i + 1:]):
        raise Unhandled("stores to overlapping slots")

    def node(v):
        return v[:3] if v[0] == "in" and v[1] == "v" else v
    # Per root and lane, its forms (cheapest first) and its sides; a lane's sides are the root's (0, 1), and a
    # register is of one side. A qword of memory is of its own: one array holds the elements of both products.
    per = {}
    for (g, e), ps in prods.items():
        sols, sides = candidates(ps, rank, False)
        per[(g, e)] = (sols, sides[0])

    def regmask(fe, se, g):
        """A lane's forms of the registers: a register holds one coefficient form in every lane."""
        return {v[2]: (mk, se[v] + 2 * g) for v, mk in fe.items() if v[0] == "in" and v[1] == "v"}

    def agree(x, y):
        return all(y[r] == x[r] for r in x.keys() & y.keys())

    def root_forms(g, fixed):
        """Each choice of a root's lane-0 forms, with the other lanes' forms that agree with it on the registers
        (and with `fixed`, the other root's), as (forms, sides, register forms)."""
        for f0 in per[(g, 0)][0]:
            regs = regmask(f0, per[(g, 0)][1], g)
            out = [(f0, per[(g, 0)][1])]
            for e in range(1, 4):
                fs_, se = per[(g, e)]
                hit = next((fe for fe in fs_ if agree(regs, regmask(fe, se, g))), None)
                if hit is None:
                    break
                regs.update(regmask(hit, se, g))
                out.append((hit, se))
            else:
                yield out, regs

    def merged(lanes_by_root, regs_by_root):
        f, side, alias = {}, {}, {}
        # A register both roots read is a factor they share: the second root's side of it is the first's.
        if len(regs_by_root) == 2:
            for r in regs_by_root[0].keys() & regs_by_root[1].keys():
                (m0, s0), (m1, s1) = regs_by_root[0][r], regs_by_root[1][r]
                if m0 != m1 or alias.setdefault(s1, s0) != s0:
                    return None
        for g, lanes in enumerate(lanes_by_root):
            for fe, se in lanes:
                for v, mk in fe.items():
                    sd = se[v] + 2 * g
                    sd = alias.get(sd, sd)
                    if f.setdefault(v, mk) != mk or side.setdefault(v, sd) != sd:
                        return None
        return f, side, alias
    for l0, r0 in root_forms(0, {}):
        for l1, r1 in (root_forms(1, r0) if len(roots) == 2 else [([], {})]):
            c = merged([l0, l1] if len(roots) == 2 else [l0], [r0, r1] if len(roots) == 2 else [r0])
            if c is None:
                continue
            f, side, alias = c
            ff = {v: (mk, ()) for v, mk in f.items()}
            res = simulate_pair(site, ff, side, tables, consts, rng, alias, use=use)
            if res is not None and covered(res, range(len(roots))) and not any(t and t[2] for t in res[0]) and not any(
                    s_ for _, _, s_ in res[1]):
                return finish_gather(site, m, f, side, alias, use, tables, res, len(roots), rank)
    raise Unhandled("no mapping reproduces the gathered products")


def finish_gather(site, m, f, side, alias, use, tables, res, groups, rank):
    """The data of `render_pair` for a gathered site: the hypotheses of its registers, its stack loads and the
    qwords of its arrays."""
    tags, inregs = res
    free = {}

    def qword(v):
        """A qword's value: lane `e` of its form, or a free value."""
        if v in f:
            e = use[v]
            parts = [f"({'abcd'[side[v]]} {i}).lane 64 {e}" for i in range(3) if f[v] >> i & 1]
            return " ^^^ ".join(parts)
        return free.setdefault(v, f"e{len(free)}")

    def whole(vs):
        """The register or slot of qwords `vs`, lanes 0 to 3, as one coefficient form, if every lane holds it."""
        if all(v in f for v in vs) and len({(f[v], side[v]) for v in vs}) == 1 and [use[v] for v in vs] == [0, 1, 2, 3]:
            return " ^^^ ".join(f"{'abcd'[side[vs[0]]]} {i}" for i in range(3) if f[vs[0]] >> i & 1)
        return None

    def vec(vs):
        w = whole(vs) if len(vs) == 4 else None
        if w:
            return w
        qs = [qword(v) for v in vs]
        qs = [f"({q})" if " " in q else q for q in qs]
        return {1: qs[0], 2: f"pair {' '.join(qs)}", 4: f"quad {' '.join(qs)}"}[len(vs)]
    hy, hn, holds = [], [], []
    regs = []
    for r in m.reads:
        if r[0] == "v" and r[1] not in regs and ("v", r[1]) not in tables:
            regs.append(r[1])
    for r in regs:
        vs = [("in", "v", r, k) for k in range(4)]
        if not any(v in f for v in vs):
            continue
        hy.append(f"(hr{r} : s.zmms.get (⸨reg| %ymm{r} ⸩) = {vec(vs)})")
        hn.append(f"hr{r}")
    for (key, disp), w in sorted(m.loads.items(), key=lambda kv: rank.get(("mem", kv[0][0], kv[0][1]), 0)):
        vs = [("mem", key, disp + 8 * k) for k in range(w // 8)]
        if key == STACK:
            hy.append(f"(hs{disp} : Mem.loadInt s.dmem ({addr_str(key, disp)}) {w} = some (({vec(vs)}).toNat : Int))")
            hn.append(f"hs{disp}")
    # Each qword of a pointer's array: a region the frame holds, so that the program's overlapping loads of it read
    # it after its stores to the stack.
    seen = set()
    for (key, disp), w in sorted(m.loads.items(), key=lambda kv: rank.get(("mem", kv[0][0], kv[0][1]), 0)):
        if key == STACK:
            continue
        for k in range(w // 8):
            v = ("mem", key, disp + 8 * k)
            if v not in seen:
                seen.add(v)
                holds.append(f"(8, {addr_str(key, disp + 8 * k)}, (({qword(v)}).toNat : Int))")
    # A wider load of an array: a view of its qwords (`loadInt_pair_of`, `loadInt_quad_of`), proved before the tactic
    # from the frame of `hmem`.
    views = []

    def entry(key, d):
        return f"(8, {addr_str(key, d)}, (({qword(('mem', key, d))}).toNat : Int))"

    def get(key, d):
        return (f"holdsAll_get (holdsAll_of hmem m hm) (n := 8) (q := {addr_str(key, d)}) "
                f"(v := (({qword(('mem', key, d))}).toNat : Int)) (by simp) (by decide)")

    def pair_view(key, d):
        return (f"(loadInt_pair_of (B := {addr_str(key, d + 8)}) (addrIdx_add _ _ _ _ _ _ (by decide))\n"
                f"        ({get(key, d)})\n        ({get(key, d + 8)}))")

    def qs(key, d, n):
        out = [qword(("mem", key, d + 8 * k)) for k in range(n)]
        return " ".join(f"({q})" if " " in q else q for q in out)
    for (key, disp), w in sorted(m.loads.items(), key=lambda kv: rank.get(("mem", kv[0][0], kv[0][1]), 0)):
        if key == STACK or w == 8:
            continue
        name = f"hv{len(views)}"
        if w == 16:
            stmt, proof = f"FieldE.pair {qs(key, disp, 2)}", pair_view(key, disp)
        elif w == 32:
            stmt = f"quad {qs(key, disp, 4)}"
            proof = (f"(loadInt_quad_of (B := {addr_str(key, disp + 16)}) (addrIdx_add _ _ _ _ _ _ (by decide))\n"
                     f"      {pair_view(key, disp)}\n      {pair_view(key, disp + 16)})")
        else:
            raise Unhandled("a gathered load of another width")
        views.append((name, f"  have {name} : ∀ m, _ → Mem.loadInt m ({addr_str(key, disp)}) {w} = some (({stmt}).toNat : Int) :=\n"
                            f"    fun m hm ↦ {proof}\n"))
    params = "    (" + " ".join(free.values()) + " : BitVec 64)\n" if free else ""
    hal = any(a for a in m.store_aligned) or any(key == STACK for key, _ in m.aligned)
    return dict(pair=True, gather=True, items=[], dead=[], tables=tables, tags=tags, inregs=inregs, slots=slots_of(m),
                hal=hal, m=m, alias=alias, rank=rank, groups=groups, owned=set(), g_hy=hy, g_hn=hn, g_holds=holds,
                g_params=params, g_views=views)


def slots_of(m):
    slots = []
    for (off, _, _), key in zip(m.stores, m.store_keys):
        if (key, off) not in slots:
            slots.append((key, off))
    return slots


# --- The sites ----------------------------------------------------------------------------------------------------

NS = "ProverAsm.FieldLanes64.Sites"

# Sites the pass handles whose module `Tactic.lean` does not prove yet, with what fails. `--with-gaps` writes them.
TACTIC_GAPS = {
}

# A program over this many instructions needs more than Lean's default heartbeats for the tactic's stepping.
LONG = 66
HEARTBEATS = 400000


def find_sites(lines):
    """Every reduced single product of the two shapes: (shape, program, error)."""
    funcs, consts = fs.read_asm(lines)
    sites = fs.analyse(funcs, consts)
    line_root = {}
    for r in sites.lines:
        if sites.find(r) == r:
            for l in sites.lines[r]:
                line_root[l] = r
    where = {no: (fi, k) for fi, (_, body) in enumerate(funcs) for k, (no, _, _) in enumerate(body)}
    out = []
    for root, prods in sites.clmuls.items():
        if sites.find(root) != root:
            continue
        shape = fs.classify(prods, root in sites.karatsuba, len(sites.lookups[root]))
        if not shape or shape[0] not in ("E mul", "F192x4 mul") or shape[1] != 1:
            continue
        if not sites.lookups[root] and not any(r for _, _, _, r, _ in prods):
            continue
        ls = sorted(sites.lines[root])
        lo, hi = ls[0], ls[-1]
        if where[lo][0] != where[hi][0]:
            continue
        body = cut(funcs, where[lo][0], lo, hi, {l for l, r in line_root.items() if r != root}, sites.sums, shape[0])
        out.append(Site(shape[0], body, root))
        out[-1].func = funcs[where[lo][0]][1]
    return out, consts, line_root


def merge(first, second):
    """The program of two sites whose programs interleave: the instructions from the first's first to the last
    one of either."""
    pos = {no: k for k, (no, _, _) in enumerate(first.func)}
    k1 = max(pos[first.body[-1][0]], pos[second.body[-1][0]])
    site = Site(first.shape, first.func[pos[first.body[0][0]]:k1 + 1], first.root)
    site.roots = (first.root, second.root)
    return site


def generate(lines, rng):
    """Each site's tag, program and either its module's data or the reason it is not handled. Two `F192x4` sites
    whose programs interleave share one module (`field_x4p`)."""
    sites, consts, line_root = find_sites(lines)
    byroot = {s.root: s for s in sites}
    # Each site draws from a generator of its own, seeded by its first line and `rng`'s seed, so that its mapping
    # does not depend on the sites before it.
    seed = rng.getrandbits(32)
    pairs = {}

    def site_rng(no):
        return random.Random(seed ^ no)

    def partners(site):
        return {line_root[no] for no, _, _ in site.body if line_root.get(no, site.root) != site.root}
    results = []
    for site in sites:
        try:
            others = partners(site)
            if others:
                p = byroot.get(next(iter(others))) if len(others) == 1 else None
                if p is None or p.shape != "F192x4 mul" or site.shape != "F192x4 mul" or partners(p) != {site.root}:
                    raise Unhandled("interleaved with another site")
                first, second = sorted([site, p], key=lambda x: x.body[0][0])
                key = (first.root, second.root)
                if key not in pairs:
                    merged = merge(first, second)
                    try:
                        data = analyse_pair(merged, consts, site_rng(merged.body[0][0]), line_root)
                        data["site"] = merged
                        pairs[key] = (data, None)
                    except Unhandled as e:
                        try:
                            data = analyse_gather(merged, consts, site_rng(merged.body[0][0]), line_root)
                            data["site"] = merged
                            pairs[key] = (data, None)
                        except Unhandled as e2:
                            pairs[key] = (None, f"{e}; gathered: {e2}")
                data, err = pairs[key]
                if err:
                    raise Unhandled("interleaved, " + err)
                results.append((site, data, None))
                continue
            try:
                data = analyse_site(site, consts, site_rng(site.body[0][0]))
            except Unhandled as e:
                if site.shape == "E mul" and str(e) == "constant operand":
                    results.append((site, analyse_one(site, consts, site_rng(site.body[0][0])), None))
                    continue
                if site.shape == "E mul" and (str(e).startswith("instruction test") or str(e) == "control flow"):
                    data = analyse_split(site, consts, site_rng(site.body[0][0]), line_root)
                    data["site"] = site
                    results.append((site, data, None))
                    continue
                if site.shape != "F192x4 mul" or str(e) != "a load of a stored slot":
                    raise
                site.roots = (site.root,)
                data = analyse_pair(site, consts, site_rng(site.body[0][0]), line_root)
                data["site"] = site
            results.append((site, data, None))
        except Unhandled as e:
            results.append((site, None, str(e)))
    return results


def kind_of(site):
    return "X4" if site.shape == "F192x4 mul" else "E"


def committed():
    return {p.stem: p for p in sorted(SITES.glob("*.lean"))}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check-known", action="store_true",
                    help="fail unless the committed modules are what the pass writes for their sites")
    ap.add_argument("--report", action="store_true", help="print the sites by reason")
    ap.add_argument("--site", type=int, help="print the outcome for the sites that hold this line")
    ap.add_argument("--with-gaps", action="store_true", help="also write the sites of `TACTIC_GAPS`")
    ap.add_argument("--asm", type=pathlib.Path, default=fs.ASM, help="the pinned assembly")
    args = ap.parse_args()
    if not args.asm.exists():
        raise SystemExit(f"{args.asm}: missing; run formal/Bridge/rustc_prover/build.sh")
    if args.asm == fs.ASM and fs.sha256(args.asm) != fs.pinned_hash():
        raise SystemExit(f"{args.asm}: SHA-256 is not the pinned one")
    lines = args.asm.read_text().splitlines()
    results = generate(lines, random.Random(0))
    if args.site:
        for site, data, err in results:
            if site.body and site.body[0][0] <= args.site <= site.body[-1][0] + 8:
                print(site.shape, site.body[0][0], site.body[-1][0], err or "handled")
        return 0
    known = committed()
    failed = collections.Counter()
    handled = []
    for site, data, err in results:
        if data is None:
            failed[(site.shape, err)] += 1
            continue
        tag, text = render(site, data, NS)
        if tag in TACTIC_GAPS and not args.with_gaps:
            failed[(site.shape, "the tactic fails: " + TACTIC_GAPS[tag].split(":")[0])] += 1
            continue
        handled.append((site, tag, data))
    if args.check_known:
        bad = 0
        tags = {t: (s, d) for s, t, d in handled}
        for name, path in known.items():
            if name not in tags:
                print(f"{name}: the pass does not handle this site", file=sys.stderr)
                bad += 1
                continue
            site, data = tags[name]
            text = render(site, data, NS)[1]
            if text != path.read_text():
                (pathlib.Path("/tmp") / f"{name}.generated").write_text(text)
                print(f"{name}: differs from {path} (written to /tmp/{name}.generated)", file=sys.stderr)
                bad += 1
        return 1 if bad else 0
    GEN.mkdir(parents=True, exist_ok=True)
    for old in GEN.glob("*.lean"):
        old.unlink()
    written, done = 0, set()
    for site, tag, data in handled:
        if tag in known or tag in done or (tag in TACTIC_GAPS and not args.with_gaps):
            continue
        done.add(tag)
        (GEN / f"{tag}.lean").write_text(render(site, data, NS + ".Gen")[1])
        written += 1
    total = collections.Counter(s.shape for s, _, _ in results)
    ok = collections.Counter(s.shape for s, _, _ in handled)
    print(f"{written} modules written to {GEN.relative_to(fs.REPO)}; "
          f"{sum(1 for _, t, _ in handled if t in known)} handled sites have a committed module")
    for shape in total:
        print(f"  {shape}: {ok[shape]} of {total[shape]} sites handled")
    if args.report:
        for (shape, err), n in sorted(failed.items(), key=lambda kv: (kv[0][0], -kv[1])):
            print(f"  {shape}: {n} x {err}")
        if args.report:
            seen = collections.defaultdict(list)
            for site, data, err in results:
                if data is None:
                    seen[(site.shape, err)].append(site.body[0][0])
            for (shape, err), ls in sorted(seen.items()):
                print(f"    {shape}, {err}: {ls[:6]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
