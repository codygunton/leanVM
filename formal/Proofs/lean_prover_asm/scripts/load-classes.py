#!/usr/bin/env python3
"""Every load of the pool's code, by view class (the pool's invariant, `Inv/LOADS.md`).

Run from `formal/Proofs/lean_prover_asm` (after a build of the imported modules):

    python3 scripts/load-classes.py            # the table, markdown, on stdout
    python3 scripts/load-classes.py --dump     # the regions' directives, shortened

For each region (the workers' loop, `drain`, one site's dispatch of each shape, the three wake loops) it prints
every directive with a memory operand that is not a `lea` (a load, a locked read-modify-write, an indirect call or
jump through memory) and the class `RULES` gives it: private (`Cls.pv`, read through `Cls.sm`), tracked (`Trk`),
read-only (`Cls.ro`), own (a free worker's bytes, the value feeding control only), shared (a `ShW` word), excluded
(a path no phase stands on), start (the start's relational slot), start-Once (a word a worker's start
completes and the bytes it publishes, read by thread 0: a `ShW` whose owner is a start), before S0 / after out /
no dispatch (thread 0's code outside the invariant's window). A load no rule classifies is printed as
`NO CLASS`: a hole of the invariant (a view of memory the classification cannot speak of). A code change that adds
or moves a load shows up there; the rules name directives, so a moved directive shows up too.
"""
import os
import re
import subprocess
import sys
import tempfile

# (name, Lean imports, code expression, first directive, last directive): the workers' loop (its park path
# included), `drain`, `execute_once`'s dispatch (one site of the kit's head and tail shape, with its wake loop), and
# the two other wake loops (`XWake`, `SkipSite`); all 71 dispatches share the head and tail shapes.
REGIONS = [
    ("W", ["Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12"],
     "ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code", 0, 10 ** 6),
    ("D", ["Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain"],
     "ProverX64V3Clmul.Pool.ParallelDrain.code", 0, 10 ** 6),
    ("E", ["Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce"],
     "ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code", 231, 450),
    ("X", ["ProverX64V3Clmul.Trace.Append.Body.XWake"],
     "ProverX64V3Clmul.Trace.Append.Body.xwakeSeg", 134, 165),
    ("K", ["Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer"],
     "ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code", 5092, 5120),
]

LEAN = """{imports}
{evals}
"""

EVAL = '#eval IO.println ("@@{name}" ++ ((({code}).zipIdx.filter fun (_, i) => {lo} ≤ i ∧ i ≤ {hi}).map fun (d, i) => \
s!"\\n@{{i}}: {{(repr d).pretty 100000}}").foldl (· ++ ·) "")'


def dump():
    imports = sorted({m for r in REGIONS for m in r[1]})
    src = LEAN.format(imports="\n".join(f"import {m}" for m in imports),
                      evals="\n".join(EVAL.format(name=n, code=c, lo=lo, hi=hi) for n, _, c, lo, hi in REGIONS))
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=".", delete=False) as f:
        f.write(src)
        path = f.name
    try:
        out = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True, check=True).stdout
    finally:
        os.unlink(path)
    regions, cur = {}, None
    for line in out.splitlines():
        if line.startswith("@@"):
            cur = line[2:].strip()
            regions[cur] = []
        elif line.startswith("@") and cur:
            i, d = line[1:].split(": ", 1)
            regions[cur].append((int(i), short(d)))
    return regions


def short(s):
    s = re.sub(r"\s+", " ", s)
    # Kraken's addresses carry a segment; the pool's code uses none
    s = s.replace(", seg := none }", " }")
    s = s.replace("Kraken.Directive.", "").replace("Kraken.X64.Operation.", "")
    s = s.replace("Instr.regular (Width.W64) (Width.W64) ", "")
    s = re.sub(r"\(RegOrMem\.reg \(Reg\.low \(Reg64\.(\w+)\) \(Width\.W(\d+)\)\)\)", r"\1:\2", s)
    s = re.sub(r"\(Reg\.low \(Reg64\.(\w+)\) \(Width\.W(\d+)\)\)", r"\1:\2", s)
    s = re.sub(r"\{ base := some \(RegOrRip\.reg \(Reg64\.(\w+)\)\), idx := none, disp := ConstExpr\.int64 \(?(-?\d+)\)? \}",
               r"[\1+\2]", s)
    s = re.sub(r"\{ base := some \(RegOrRip\.reg \(Reg64\.(\w+)\)\), idx := some \{ reg := Reg64\.(\w+), scale := Width\.W(\d+) \}, "
               r"disp := ConstExpr\.int64 \(?(-?\d+)\)? \}", r"[\1+\2*W\3+\4]", s)
    s = re.sub(r"\{ base := some \(RegOrRip\.reg \(Reg64\.(\w+)\)\), idx := none, disp := ConstExpr\.label \"([^\"]+)\" \}",
               r"[\1+@\2]", s)
    s = re.sub(r"\{ base := some \(RegOrRip\.rip\), idx := none, disp := ConstExpr\.sub \(ConstExpr\.label \"([^\"]+)\"\) "
               r"\(ConstExpr\.after_current_instruction\) \}", r"[rip:\1]", s)
    s = re.sub(r"\{ base := some \(RegOrRip\.rip\), idx := none, disp := ConstExpr\.sub \(ConstExpr\.add \(ConstExpr\.label "
               r"\"([^\"]+)\"\) \(ConstExpr\.int64 (\d+)\)\) \(ConstExpr\.after_current_instruction\) \}", r"[rip:\1+\2]", s)
    s = re.sub(r"\(RegOrMem\.mem (\[[^\]]*\])\)", r"\1", s)
    s = re.sub(r"\(Operand\.regOrMem ([^()]*?)\)", r"\1", s)
    s = re.sub(r"\(Operand\.imm \(ConstExpr\.int64 \(?(-?\d+)\)?\)\)", r"$\1", s)
    s = re.sub(r"\(RelRegOrMem\.rel \(ConstExpr\.sub \(ConstExpr\.label \"([^\"]+)\"\) \(ConstExpr\.after_current_instruction\)\)\)",
               r"<\1>", s)
    return s.replace("instr ", "")


def loads(d):
    """The memory operands a directive reads (a `lea` reads none; a plain store to memory is a write only)."""
    if "[" not in d or "(lea " in d:
        return []
    ops = re.findall(r"\[[^\]]*\]", d)
    if re.search(r"\(mov \[|\(vmov\w* \(AvxRegOrMem\.mem ", d):
        return []  # a store: its first operand is the memory
    return ops


# The rules, per region: (directives, operand regex, class, note). The first that matches wins. `None` as the
# directives: every directive of the region.
STACK = (None, r"^\[rsp\+", "private", "stack")
GOT = (None, r"@GOTPCREL\]$", "read-only", "GOT slot")
RULES = {
    "W": [
        STACK, GOT,
        ({12, 13, 24}, r"@DTPOFF\]$", "private", "TLS (`WORKER_ID`, `IN_TASK`, `CURRENT`)"),
        ({80, 111, 113, 125, 144}, r"^\[r(ax|cx)\+0\]$", "private", "TLS (`CURRENT`, `id::ID`, through `[rsp+16]`/`[rsp+48]`)"),
        ({177}, r"^\[rax\+0\]$", "private", "`errno` (`__errno_location`'s answer)"),
        ({51, 63, 76, 103, 191, 207}, r"^\[r14\+0\]$", "tracked", "generation `p`"),
        ({195, 201}, r"^\[r14\+256\]$", "tracked", "entry word `p+256`"),
        ({205}, r"^\[r14\+384\]$", "tracked", "exited `p+384`"),
        ({14, 21, 69, 72, 95, 98}, r"^\[r14\+57[6]\]$|^\[r14\+584\]$", "read-only", "array pointer/length `p+576`/`p+584`"),
        ({75, 102}, r"\*W64\+16\]$", "own", "parked byte, slot `i` + 16 (thread 0 reads it)"),
        ({86, 145, 154, 160}, r"^\[r1[23]\+(40|0)\]$", "own", "parker word `h+40` (also thread 0's wake)"),
        ({27, 39, 83, 89, 139, 261, 274}, r"^\[r(ax|di|12)\+(-16|0)\]$", "private",
         "`Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`)"),
        ({116, 122}, r"COUNTER\]$", "excluded", "`ThreadId::new` (only when `id::ID` is 0)"),
        ({131}, r"DTORS\]$", "excluded", "`DTORS` (only on `Thread::new`'s path, `CURRENT` ≤ 2)"),
        ({31, 244}, r"^\[r13\+8\]$", "start", "slot `i`'s `Once` +8"),
    ],
    "D": [
        STACK, GOT,
        ({8, 12, 13}, r"^\[rdi\+5(12|20|28)\]$", "read-only", "the job `p+512..535` (per site)"),
        ({54}, r"^\[r13\+40\]$", "read-only", "the vtable's `call` word"),
        ({14, 18, 19}, r"TOPOLOGY", "read-only", "`TOPOLOGY` and its `Once` word"),
        ({20, 48, 57, 84, 93}, r"^\[rbx\+128\]$", "tracked", "counter `p+128`"),
        (set(range(124, 212)), r".", "excluded", "landing pad (unwinding; `noPanic`)"),
    ],
}


def wake(par, onc, hdl, prk, arr, got):
    """A wake loop's loads: slot `j`'s parked byte, then its `Once` word, then (only at `0`) its handle."""
    return [
        ({par}, r"\+40\]$", "own", "slot `j`'s parked byte (worker `j`'s; the value picks the branch)"),
        ({onc}, r"\+32\]$", "start-Once", "slot `j`'s `Once` word (worker `j`'s start completes it)"),
        ({hdl}, r"\+24\]$", "start-Once",
         f"slot `j`'s handle, published by that `Once`: read only at `0` (the test at {onc + 1}, skip at {onc + 2})"),
        ({prk}, r"^\[rsi\+40\]$", "own", "worker `j`'s parker word (the handle + 40)"),
        ({arr}, r"\+576\]$", "read-only", "array pointer `p+576`"),
        ({got}, r"GOTPCREL", "read-only", "`syscall`'s GOT slot"),
    ]


RULES.update({
    "E": [
        STACK,
        ({244}, r"@DTPOFF\]$", "private", "TLS `IN_TASK`"),
        ({249, 255, 256}, r"TOPOLOGY", "read-only", "`TOPOLOGY` and its `Once` word"),
        ({259, 263}, r"POOL", "read-only", "`POOL` and its `Once` word"),
        (set(range(231, 286)), r".", "before S0", "the opening up to its tail (`SitePrem.tail`): not in the invariant"),
        ({289}, r"^\[r15\+0\]$", "tracked", "generation `p` (the bump)"),
        ({290}, r"^\[r15\+584\]$", "read-only", "array length `p+584`"),
        ({300, 307}, r"^\[r15\+256\]$", "tracked", "entry word `p+256` (the close)"),
        ({311, 317}, r"^\[r15\+384\]$", "tracked", "exited `p+384` (the wait)"),
        (set(range(320, 371)), r".", "after out", "the release: after `out`, not in the invariant"),
        (set(range(371, 418)), r".", "no dispatch", "the inline path (fewer than two tasks)"),
        GOT,
    ] + wake(430, 433, 436, 438, 419, 421),
    "X": wake(146, 149, 152, 154, 135, 137),
    "K": wake(5103, 5106, 5109, 5111, 5093, 5119),
})


def classify(region, i, op):
    for ds, rx, cls, note in RULES.get(region, []):
        if (ds is None or i in ds) and re.search(rx, op):
            return cls, note
    return "NO CLASS", ""


def main():
    regions = dump()
    if "--dump" in sys.argv:
        for name, ds in regions.items():
            print(f"== {name}")
            for i, d in ds:
                print(f"{i}: {d}")
        return
    print("| region | directive | operand | class | what |")
    print("| --- | --- | --- | --- | --- |")
    holes = 0
    for name, ds in regions.items():
        for i, d in ds:
            for op in loads(d):
                cls, note = classify(name, i, op)
                holes += cls == "NO CLASS"
                print(f"| {name} | {i} | `{op}` | {'**NO CLASS**' if cls == 'NO CLASS' else cls} | {note} |")
    print(f"\n{holes} load(s) in no class.")
    sys.exit(1 if holes else 0)


if __name__ == "__main__":
    main()
