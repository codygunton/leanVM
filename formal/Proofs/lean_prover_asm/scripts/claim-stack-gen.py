#!/usr/bin/env python3
"""The stack of the pool's claims and of a worker's start, as Lean data, from the pinned assembly.

Usage: claim-stack-gen.py [--check]

Writes three modules to `ProverAsm/Runtime/X64/Spawn/` (git ignores them):

- `ClaimStackData.lean`: `claimTable`, for each function in the call closure of the claims (`dispatchedClaims`, and
  `build_leaves`' claim) its frame, the deepest chain of frames `a` and the offset `b` of the deepest call into the C
  library; `chainTable` and `offTable`, the functions from the worker's start closure to `drain` and the others of its
  closure; `stopLabels`, the callees that a run which returns does not enter (panics, aborts, the unwinder);
- `ClaimStackOk.lean`: the code of each function of the table that the ingestion has, and the theorem that the kernel
  checks the table against it (`claimTable_ok`);
- `WorkerChain.lean`: the same for the worker's chain (`chain_ok`).

`dispatchedClaims` are the shims in the vtables that the dispatch sites take, found from the targets of calls and address
loads in the first 3748 directives of `prove_execution` (`scripts/claim-stack-roots.txt`, from the ingested code) and the
functions and the read-only tables that they reach, cut at nothing. The vtables are in relocated read-only data, which
the ingestion has not: the kernel does not check this list.

Nothing else rests on this program: `ClaimStack.lean` defines the frame and the calls of a function from its code, and the
kernel checks each entry of each table against it. `--check` writes nothing and fails if a module is not what the script
writes.
"""
import glob
import os
import re
import sys

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMAL = os.path.dirname(os.path.dirname(PKG))
ASM = os.path.join(FORMAL, "Bridge", "rustc_prover", "shim", "asm", "prover-x86v3clmul.s")
CODE = os.path.join(FORMAL, "Bridge", "ProverX64V3Clmul", "Code")
OUT = os.path.join(PKG, "ProverAsm", "Runtime", "X64", "Spawn")
ROOTS = os.path.join(PKG, "scripts", "claim-stack-roots.txt")
STOP = ["9panicking", "expect_failed", "slice_index_fail", "unwrap_failed", "handle_error", "assert_failed",
        "handle_alloc_error", "Unwind_Resume", "rust_panic", "7unwrap", "3fmt", "unreachable", "panic_already_borrowed",
        "panic_access_error", "abort_internal", "7process5abort", "len_mismatch_fail", "key4unix4fail",
        "stdio4unix6Stderr"]
FUNC = re.compile(r"^(_R[A-Za-z0-9_.$]*|[A-Za-z_][A-Za-z0-9_.$]*):\s*$")
ANON = re.compile(r"^(\.Lanon[^\s:]*):\s*$")


def need(ok, msg):
    if not ok:
        sys.exit("claim-stack-gen.py: " + msg)


def stop(label):
    return any(k in label for k in STOP)


def parse():
    """The functions of the assembly: frame parts and calls; the read-only tables' words; the address loads."""
    funcs, tabs, leas = {}, {}, {}
    cur = curf = None
    for line in open(ASM, errors="ignore"):
        m = ANON.match(line)
        if m:
            cur = m.group(1)
            tabs[cur] = []
            curf = None
            continue
        m = FUNC.match(line)
        if m and not m.group(1).startswith(".L"):
            curf = m.group(1)
            cur = None
            funcs[curf] = {"push": 0, "sub": 0, "calls": [], "n": 0, "ext": set(), "ind": 0}
            continue
        s = line.strip()
        if cur is not None:
            m = re.match(r"\.quad\s+([^\s,#]+)", s)
            if m:
                tabs[cur].append(m.group(1).split("+")[0])
            continue
        if curf is None:
            continue
        f = funcs[curf]
        m = re.match(r"leaq\s+([^\s(,]+)\(%rip\)", s)
        if m:
            leas.setdefault(curf, set()).add(m.group(1).split("@")[0])
        if not s or s.startswith((".", "#")):
            continue
        f["n"] += 1
        if f["n"] <= 80:
            if s.startswith("pushq"):
                f["push"] += 1
            m = re.match(r"subq\s+\$(\d+),\s*%r11", s)
            if m:
                f["sub"] += int(m.group(1))
                f["skip"] = True
            m = re.match(r"leaq\s+-(\d+)\(%rsp\),\s*%r11", s)
            if m:
                f["sub"] += int(m.group(1))
                f["skip"] = True
            m = re.match(r"subq\s+\$(\d+),\s*%rsp", s)
            if m:
                if f.get("skip") and int(m.group(1)) == 4096:
                    pass
                else:
                    f["sub"] += int(m.group(1))
                    f["skip"] = False
            m = re.match(r"andq\s+\$-(\d+),\s*%rsp", s)
            if m:
                f["sub"] += int(m.group(1)) - 8
        m = re.match(r"(?:call|callq)\s+\*([^\s#]+)", s)
        if m:
            g = re.match(r"([A-Za-z_][\w.]*)@GOTPCREL\(%rip\)", m.group(1))
            if g:
                f["ext"].add(g.group(1))
            else:
                f["ind"] += 1
        else:
            m = re.match(r"(?:call|callq)\s+([^\s*#]+)", s)
            if m:
                t = m.group(1)
                f["calls"].append(t.replace("@PLT", ""))
                if t.endswith("@PLT"):
                    f["ext"].add(t[:-4])
        m = re.match(r"jmp\s+(_R\S+|[A-Za-z_]\w*)\s*(#.*)?$", s)
        if m and not m.group(1).startswith(".L"):
            f["calls"].append(m.group(1))
    return funcs, tabs, leas


def ingested():
    """The labels of the ingested functions, and their modules."""
    m = {}
    for f in glob.glob(os.path.join(CODE, "*", "*.lean")):
        for mm in re.finditer(r'ingest_x64_prover "(\w+)" "([^"]+)" "(\w+)" "(\w+)"', open(f).read()):
            m[mm.group(2)] = (os.path.basename(os.path.dirname(f)), mm.group(3))
    return m


def q(s):
    return '"' + s + '"'


def build():
    funcs, tabs, leas = parse()
    mods = ingested()
    need(os.path.isfile(ROOTS), f"{ROOTS}: missing")
    roots = [l[2:].strip() for l in open(ROOTS) if l[:2] in ("C ", "J ", "L ")]
    drain = [x for x in funcs if x.endswith("8parallel5drain")]
    need(len(drain) == 1, "parallel::drain is not one function of the assembly")
    drain = drain[0]

    def own(x):
        f = funcs[x]
        return 8 * f["push"] + f["sub"] + 8

    def kids(x):
        return [c for c in sorted(set(funcs[x]["calls"])) if c in funcs]

    # What a run to `ood_sample` can dispatch: the shims in the tables that functions reaching `drain` load.
    seen, work = set(), list(roots)
    while work:
        x = work.pop()
        if x in seen:
            continue
        seen.add(x)
        if x in funcs:
            work += funcs[x]["calls"]
            work += list(leas.get(x, ()))
        if x in tabs:
            work += tabs[x]
    rev = {}
    for f, v in funcs.items():
        for c in v["calls"]:
            rev.setdefault(c, set()).add(f)
    reaching, work = set(), [drain]
    while work:
        x = work.pop()
        for p in rev.get(x, ()):
            if p not in reaching:
                reaching.add(p)
                work.append(p)

    def tshims(t, vis):
        out = set()
        if t in vis:
            return out
        vis.add(t)
        for x in tabs.get(t, ()):
            if x in funcs and "call_once6vtable" in x:
                out.add(x)
            elif x in tabs:
                out |= tshims(x, vis)
        return out

    claims = set()
    for f in seen:
        if f in reaching:
            for l in leas.get(f, ()):
                claims |= tshims(l, set())
    claims = sorted(claims)
    bl = [x for x in funcs if "call_once6vtable" in x and "build_leavess6_0" in x]
    shim = [x for x in funcs if "spawn_unchecked" in x and "call_once6vtable" in x and "8parallel4pool" in x]
    ts = [x for x in funcs if x.endswith("Thread3new12thread_start")]
    need(len(bl) == 1 and len(shim) == 1 and len(ts) == 1, "build_leaves' claim, the start closure or thread_start is not one function")
    bl, shim, ts = bl[0], shim[0], ts[0]

    stops = set()

    def nonstop(x):
        out = []
        for c in kids(x):
            if stop(c):
                stops.add(c)
            else:
                out.append(c)
        return out

    order, done = [], set()

    def visit(x, st=()):
        if x in done:
            return
        need(x not in st, "a cycle of direct calls at " + x)
        for c in nonstop(x):
            visit(c, st + (x,))
        done.add(x)
        order.append(x)

    for r in claims + [bl]:
        visit(r)
    tab = {}
    for x in order:
        o = own(x)
        a, b = o, None
        if funcs[x]["ext"]:
            b = o + 8
        for c in nonstop(x):
            a = max(a, o + tab[c][1])
            if tab[c][2] is not None:
                b = max(b or 0, o + tab[c][2])
        tab[x] = (o, a, b)

    closure, work = set(), [shim]
    while work:
        x = work.pop()
        if x in closure or x not in funcs:
            continue
        closure.add(x)
        work += [c for c in funcs[x]["calls"] if c in funcs and not stop(c)]
    reach = {}

    def reaches(x, st=()):
        if x in reach:
            return reach[x]
        if x in st:
            return False
        r = x == drain or any(reaches(c, st + (x,)) for c in nonstop(x))
        reach[x] = r
        return r

    chain = [x for x in sorted(closure) if reaches(x)]
    cmap = {}

    def cval(x):
        if x in cmap:
            return cmap[x]
        v = own(x) if x == drain else None
        for c in nonstop(x):
            if c in chain and c != x:
                cv = cval(c)
                if cv is not None:
                    v = max(v or 0, own(x) + cv)
        cmap[x] = v
        return v

    for x in chain:
        cval(x)
    off = [x for x in sorted(closure) if x not in chain]
    for x in off:
        for c in nonstop(x):
            need(c in off, "a function off the chain calls the chain: " + x)

    def row(x):
        o, a, b = tab[x]
        return "  (%s, %d, %d, %s)" % (q(x), o, a, ("some %d" % b) if b is not None else "none")

    outside = [x for x in order if x not in mods]
    data = ["module\n\n/-! Written by `scripts/claim-stack-gen.py`. Do not edit. `ClaimStackOk.lean` and `WorkerChain.lean` check "
            "every entry against the placed code. -/\n\nnamespace ProverAsm.Runtime.X64.Spawn\n\n@[expose] public section\n",
            "def stopLabels : List String := [\n" + ",\n".join("  " + q(s) for s in sorted(stops)) + "]\n",
            "def claimTable : List (String × Nat × Nat × Option Nat) := [\n" + ",\n".join(row(x) for x in order) + "]\n",
            "def outsideTable : List (String × Nat × Nat × Option Nat) := [\n" + ",\n".join(row(x) for x in outside) + "]\n",
            "def dispatchedClaims : List String := [\n" + ",\n".join("  " + q(x) for x in claims) + "]\n",
            "def buildLeavesClaim : String := " + q(bl) + "\n",
            "def chainTable : List (String × Nat) := [\n" + ",\n".join("  (%s, %d)" % (q(x), cmap[x]) for x in chain) + "]\n",
            "def offTable : List String := [\n" + ",\n".join("  " + q(x) for x in off) + "]\n",
            "def workerShim : String := " + q(shim) + "\ndef drainLabel : String := " + q(drain)
            + "\ndef threadStartName : String := " + q(ts) + "\n",
            "end\n\nend ProverAsm.Runtime.X64.Spawn\n"]

    def mod(l):
        return "ProverX64V3Clmul.%s.%s" % mods[l]

    def imports(ls):
        return ["public import Bridge.ProverX64V3Clmul.Code.%s.%s" % mods[l] for l in sorted(set(ls), key=lambda l: mods[l])]

    def in_pieces(name, table, pred, n, chunk=8):
        """`table.all pred` checked in pieces of `chunk` entries (`table` has `n`), each a declaration `name<j>` of its
        own: the kernel keeps what one check evaluated until its declaration ends. The pieces, and the proof of the
        whole from them."""
        starts = list(range(0, max(n, 1), chunk))
        pieces = "\n".join(
            "theorem %s%d : ((%s.drop %d).take %d).all %s = true := by decide +kernel" % (name, j, table, s, chunk, pred)
            for j, s in enumerate(starts[:-1]))
        pieces += "\ntheorem %s%d : (%s.drop %d).all %s = true := by decide +kernel" % (name, len(starts) - 1, table, starts[-1], pred)
        proof = "%s%d" % (name, len(starts) - 1)
        for j in reversed(range(len(starts) - 1)):
            proof = "ProverAsm.all_drop_of %d %d %s%d (%s)" % (starts[j], chunk, name, j, proof)
        return pieces.lstrip("\n"), proof

    ins = [x for x in order if x in mods]
    pieces, proof = in_pieces("claimTable_ok", "claimTable", "entryOkAt", len(order))
    ok = ["module\n"] + imports(ins) + ["public import ProverAsm.Runtime.X64.Spawn.ClaimStack", "import ProverAsm.Heavy", """
namespace ProverAsm.Runtime.X64.Spawn

@[expose] public section

/-- The code of each function of `claimTable` that the inventory has, by its module. -/
def claimCode : List (String × Program) := [""",
        ",\n".join("  (%s.entryLabel, %s.code)" % (mod(l), mod(l)) for l in ins) + "]", """
/-- One entry of the table, at its code; a function that the inventory has not is one of `outsideTable`. -/
def entryOkAt (e : String × Nat × Nat × Option Nat) : Bool :=
  match claimCode.lookup e.1 with
  | some c => entryOkC c e
  | none => outsideTable.contains e

/-- The functions of the closure that have an indirect call. -/
def indirectSites : List String :=
  claimTable.filterMap fun e ↦ match claimCode.lookup e.1 with
    | some c => if (callKinds c).any (fun k ↦ match k with | .indirect => true | _ => false) then some e.1 else none
    | none => none

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

""" + pieces + """

/-- The table is true of the placed code. -/
theorem claimTable_ok : claimTable.all entryOkAt = true :=
  """ + proof + """

end

#guard_axioms claimTable_ok

end ProverAsm.Runtime.X64.Spawn
"""]
    inch = [x for x in chain if x in mods]
    inoff = [x for x in off if x in mods]
    outoff = [x for x in off if x not in mods]
    allin = inch + inoff
    chainPieces, chainProof = in_pieces("chainTable_ok", "chainTable", "chainOk", len(chain))
    offPieces, offProof = in_pieces("offTable_ok", "offTable", "offOk", len(off))
    wc = ["module\n"] + imports(allin) + ["public import ProverAsm.Runtime.X64.Spawn.ClaimStackOk", "import ProverAsm.Heavy", """
namespace ProverAsm.Runtime.X64.Spawn

open Kraken.X64

@[expose] public section

/-- The code of each function of `chainTable` and `offTable` that the inventory has. -/
def chainCode : List (String × Program) := [""",
          ",\n".join("  (%s.entryLabel, %s.code)" % (mod(l), mod(l)) for l in allin) + "]", """
/-- The functions of `offTable` that the inventory has not (their callees are not checked: a premise). -/
def offOutside : List String := [""",
          ",\n".join('  "%s"' % l for l in outoff) + "]", """
/-- A function of the chain from the worker's start closure to `drain`: its frame, and each direct callee is on the chain, off it, or a
stop; `c` is at least its frame plus the chain callee's, and at `drain` at least `drain`'s own frame. -/
def chainOk (e : String × Nat) : Bool :=
  match chainCode.lookup e.1 with
  | none => false
  | some c =>
    (e.1 != drainLabel || ownFrame c ≤ e.2) &&
      (callKinds c).all fun k ↦ match k with
        | .direct g =>
          stopLabels.contains g || offTable.contains g ||
            match chainTable.find? (·.1 == g) with
            | some (_, cg) => ownFrame c + cg ≤ e.2
            | none => false
        | _ => true

/-- A function off the chain: its direct callees are off the chain too, or stops. -/
def offOk (l : String) : Bool :=
  match chainCode.lookup l with
  | none => offOutside.contains l
  | some c =>
    (callKinds c).all fun k ↦ match k with
      | .direct g => stopLabels.contains g || offTable.contains g
      | _ => true

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

""" + chainPieces + "\n" + offPieces + """
theorem chain_ok3 : offTable.contains drainLabel = false := by decide +kernel

/-- **No function between the worker's start closure and `drain` but the chain's**: each function of the chain calls only the
chain, functions that never reach `drain`, and stops; `drain` is not among those. -/
theorem chain_ok : chainTable.all chainOk = true ∧ offTable.all offOk = true ∧ offTable.contains drainLabel = false :=
  ⟨""" + chainProof + ", " + offProof + """, chain_ok3⟩

end

#guard_axioms chain_ok

end ProverAsm.Runtime.X64.Spawn
"""]
    return {"ClaimStackData.lean": "\n".join(data), "ClaimStackOk.lean": "\n".join(ok), "WorkerChain.lean": "\n".join(wc)}


def main():
    check = sys.argv[1:] == ["--check"]
    need(sys.argv[1:] in ([], ["--check"]), "usage: claim-stack-gen.py [--check]")
    need(os.path.isfile(ASM), f"{ASM}: missing (run Bridge/rustc_prover/build.sh)")
    files = build()
    for name, text in files.items():
        p = os.path.join(OUT, name)
        old = open(p, encoding="utf-8").read() if os.path.exists(p) else None
        if check and old != text:
            sys.exit(f"claim-stack-gen.py --check: {os.path.relpath(p, FORMAL)} is stale (run claim-stack-gen.py)")
        if not check and old != text:
            open(p, "w", encoding="utf-8").write(text)
    print("claim-stack-gen.py: " + ("the modules are up to date" if check else "written") + ": " + ", ".join(files))


if __name__ == "__main__":
    main()
