#!/usr/bin/env python3
"""The stack of the pool's claims and of a worker's start, as Lean data, from the pinned assembly.

Usage: claim-stack-gen.py [--check]

Writes four modules to `ProverAsm/Runtime/X64/Spawn/` (git ignores them):

- `ClaimStackData.lean`: `claimTable`, for each function in the call closure of the claims (`dispatchedClaims`, and
  `build_leaves`' claim) its frame, the deepest chain of frames `a` and the offset `b` of the deepest call into the C
  library; `chainTable` and `offTable`, the functions from the worker's start closure to `drain` and the others of its
  closure; `stopLabels`, the callees that a run which returns does not enter (panics, aborts, the unwinder);
- `ClaimStackOk.lean`: the code of each function of the table that the ingestion has, and the theorem that the kernel
  checks the table against it (`claimTable_ok`);
- `WorkerChain.lean`: the same for the worker's chain (`chain_ok`);
- `BusStackOk.lean`: the stack of `leaf::prove_balance` and of `table_sumcheck::prove` (`busTable`), each with the functions that it calls, `drain` and the claims that it dispatches on the caller's stack, and the theorem that the kernel
  checks (`busTable_code`, `busTable_frames`, `busTable_enough`). The list of the claims of a dispatching function (`busClaims`) is not checked, as for `dispatchedClaims`.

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
            funcs[curf] = {"push": 0, "sub": 0, "calls": [], "kinds": [], "n": 0, "ext": set(), "ind": 0}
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
                f["kinds"].append(t)
        m = re.match(r"(?:call|callq)\s+\*", s)
        if m:
            f["kinds"].append(None if re.match(r"(?:call|callq)\s+\*[^\s(]+\(%rip\)", s) else "*")
        m = re.match(r"jmp\s+([^\s*#]+)", s)
        if m and not m.group(1).startswith(".L"):
            f["kinds"].append(m.group(1))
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

    ins = [x for x in order if x in mods]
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

/-- The table is true of the placed code. -/
theorem claimTable_ok : claimTable.all entryOkAt = true := by decide +kernel

end

#guard_axioms claimTable_ok

end ProverAsm.Runtime.X64.Spawn
"""]
    inch = [x for x in chain if x in mods]
    inoff = [x for x in off if x in mods]
    outoff = [x for x in off if x not in mods]
    allin = inch + inoff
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

/-- **No function between the worker's start closure and `drain` but the chain's**: each function of the chain calls only the
chain, functions that never reach `drain`, and stops; `drain` is not among those. -/
theorem chain_ok : chainTable.all chainOk = true ∧ offTable.all offOk = true ∧ offTable.contains drainLabel = false := by
  decide +kernel

end

#guard_axioms chain_ok

end ProverAsm.Runtime.X64.Spawn
"""]
    # The bus and the table sumcheck: a dispatch runs its claims on the caller's stack too, below `drain`'s frame.
    broots = [x for x in funcs if x.endswith("4leaf13prove_balance") or x.endswith("14table_sumcheck5prove")]
    need(len(broots) == 2, "prove_balance or table_sumcheck::prove is not one function")
    border, bdone, bclaims, bcut = [], {}, {}, {}

    def recursive(x):
        seen, work = set(), kids(x)
        while work:
            c = work.pop()
            if c == x:
                return True
            if c not in seen and not stop(c) and c != drain:
                seen.add(c)
                work += kids(c)
        return False

    def cut(x):
        """The stack of a callee that the table does not go into: a sort or another recursive function, or a setup of the pool, whose contract has the C library's stack."""
        return 23040 if "5slice4sort" in x or recursive(x) else 0 if "OnceLock" in x and "initialize" in x else None

    def bdepth(x, st=()):
        if x in bdone:
            return bdone[x]
        need(x not in st, "a cycle of direct calls at " + x)
        v = own(x) + (8 if funcs[x]["ext"] else 0)
        cs = sorted(set().union(*[tshims(l, set()) for l in leas.get(x, ())]))
        need(cs or drain not in funcs[x]["calls"], "a dispatch with no claim found: " + x)
        if cs:
            bclaims[x] = cs
            v = max([v] + [own(x) + 128 + bdepth(k, st + (x,)) for k in cs])
        for c in nonstop(x):
            if c == drain:
                continue
            if cut(c) is not None:
                bcut[c] = cut(c)
                v = max(v, own(x) + cut(c))
            else:
                v = max(v, own(x) + bdepth(c, st + (x,)))
        bdone[x] = v
        border.append(x)
        return v

    for x in broots:
        bdepth(x)
    def direct(x):
        return [c for c in funcs[x]["kinds"] if c not in (None, "*") and not c.endswith("@PLT")]

    bin_, bout = [x for x in border if x in mods], [x for x in border if x not in mods]
    bstop = sorted({c for x in bin_ for c in direct(x) if stop(c)})
    gives = [(x, "some %d" % bdone[x]) for x in border] + [(x, "some %d" % bcut[x]) for x in sorted(bcut)] + [(drain, "some 0")] + [(x, "none") for x in bstop]
    at = {x: i for i, (x, _) in enumerate(gives)}
    need(len(at) == len(gives), "a function is twice in the table of the bus's stack")
    for x in bin_:
        for c in direct(x):
            need(c in at, "the table of the bus's stack misses " + c)

    def nums(l):
        return "[" + ", ".join(str(at[c]) for c in l) + "]"

    bs = ["module\n"] + imports(bin_) + ["public import ProverAsm.Runtime.X64.Spawn.ClaimStack", "public import Bridge.ProverAsm.Statement.Runtime.Pool", "import ProverAsm.Witness.ImageSplit", "import ProverAsm.Heavy", """
/-! Written by `scripts/claim-stack-gen.py`. Do not edit. -/

namespace ProverAsm.Runtime.X64.Spawn

@[expose] public section

/-- A call in the code of a function: of a function of ours, as a place in `busGives`; of the C library, by the procedure linkage table or by the global offset table; through a register. -/
inductive BusCall where
  | to (i : Nat)
  | plt (l : String)
  | lib
  | indirect

/-- A function in the table of the stack of the bus and of the table sumcheck.

- `own`: its frame; `deep`: the deepest way from its entry, through its callees, through a dispatch with its claims, and to a call into the C library, whose own stack comes below;
- `calls`: its calls and its jumps to other functions, in the order of the code;
- `claims`: the claims that it dispatches, as places in `busGives`. They come from the tables whose addresses the function loads, and are not checked;
- `known`: the inventory has the function. -/
structure BusEntry where
  label : String
  own : Nat
  deep : Nat
  calls : List BusCall
  claims : List Nat
  known : Bool := true
deriving Inhabited

/-- **The stack of the bus and of the table sumcheck**, each function after those that it calls. -/
def busTable : List BusEntry := [""",
          ",\n".join("  ⟨%s, %d, %d, [%s], %s, %s⟩" % (q(x), own(x), bdone[x], ", ".join(".lib" if c is None else ".indirect" if c == "*" else ".plt " + q(c) if c.endswith("@PLT") else ".to %d" % at[c] for c in funcs[x]["kinds"]) if x in mods else "", nums(bclaims.get(x, [])), "true" if x in mods else "false") for x in border) + "]", """
/-- The code of each function of `busTable`, in its order; `none` for one that the inventory has not. -/
def busCode : List (Option (String × Program)) := [""",
          ",\n".join("  some (%s.entryLabel, %s.code)" % (mod(x), mod(x)) if x in mods else "  none" for x in border) + "]", """
/-- The functions that the inventory has not: their entries are not checked. -/
def busOutside : List String := [""",
          ",\n".join("  " + q(x) for x in bout) + "]", """
/-- **The callees that the table does not go into**, with the stack that they get: the sorts and the other recursive functions 23040 bytes each, as `LayoutCall.sortStack` has; the setups of the pool none but the C library's, as their contracts say. -/
def busCut : List (String × Nat) := [""",
          ",\n".join("  (%s, %d)" % (q(x), bcut[x]) for x in sorted(bcut)) + "]", """
/-- The callees that a run which returns does not enter: panics, aborts, the unwinder. -/
def busStops : List String := [""",
          ",\n".join("  " + q(x) for x in bstop) + "]", """
/-- The place of `drain` in `busGives`. -/
def drainAt : Nat := busTable.length + busCut.length

/-- Each callee with its stack; `none` for one that does not return. A dispatch counts with its claims, and not here. -/
def busGives : List (String × Option Nat) := busTable.map (fun e ↦ (e.label, some e.deep)) ++ busCut.map (fun e ↦ (e.1, some e.2)) ++ (drainLabel, some 0) :: busStops.map (·, none)

/-- The calls and tail jumps of a function's code, each with its name if it has one. As `callKinds`, but for the names of the procedure linkage table: to look for `@PLT` in a long name is slow in the kernel (`busNames_plt`). -/
def namedCalls (c : List Directive) : List (Option String × Bool) :=
  c.filterMap fun d ↦ match d with
    | .instr (.regular _ _ (.call (.rel (.sub (.label l) _)))) => some (some l, false)
    | .instr (.regular _ _ (.call (.mem ⟨some .rip, none, .sub (.label _) _⟩))) => some (none, true)
    | .instr (.regular _ _ (.call _)) => some (none, false)
    | .instr (.regular _ _ (.jmp (.rel (.sub (.label l) _)))) => if isLocalLabel l then none else some (some l, false)
    | _ => none

/-- The entry with the names of its calls, as the code has them. -/
def BusEntry.named (e : BusEntry) : Option (String × List (Option String × Bool)) :=
  if e.known then some (e.label, e.calls.map fun c ↦ match c with | .to i => (some (busGives.getD i default).1, false) | .plt l => (some l, false) | .lib => (none, true) | .indirect => (none, false)) else none

/-- `deep` is enough for each call of the entry and for its claims. -/
def BusEntry.enough (e : BusEntry) : Bool :=
  !e.known || e.own ≤ e.deep &&
    (e.calls.all fun c ↦ match c with
      | .to i => (i != drainAt || !e.claims.isEmpty) && match busGives[i]? with | some (_, some y) => e.own + y ≤ e.deep | some (_, none) => true | none => false
      | .plt _ | .lib => e.own + 8 ≤ e.deep
      | .indirect => true) &&
    e.claims.all fun i ↦ match busGives[i]? with | some (_, some y) => e.own + drainFrame + y ≤ e.deep | _ => false

/-- The names of the code: its label and its calls. -/
def codeNames (x : Option (String × Program)) : Option (String × List (Option String × Bool)) := x.map fun x ↦ (x.1, namedCalls x.2)

"""] + ["set_option maxHeartbeats 2000000 in\nprivate theorem busNames_%d : codeNames (busCode.getD %d none) = (busTable.getD %d default).named := by kernel_rfl\n" % (i, i, i) for i in range(len(border))] + ["""/-- **The table is true of the placed code**: of each function that the inventory has, the label, the frame and the names of its calls; the others are those of `busOutside`. -/
theorem busTable_code : ∀ i < busTable.length, codeNames (busCode.getD i none) = (busTable.getD i default).named := fun i hi ↦ match i, hi with
""" + "\n".join("  | %d, _ => busNames_%d" % (i, i) for i in range(len(border))) + "\n  | k + %d, h => absurd (show k + %d < %d from h) (by omega)" % ((len(border),) * 3) + """

/-- The names of the calls `plt` are of the procedure linkage table. That no other call is one needs no check: the names of `busGives` are the labels of the table's own functions (`busTable_code`), of `busCut` and of `busStops`. -/
theorem busNames_plt : busTable.all (fun e ↦ e.calls.all fun c ↦ match c with | .plt l => isPltLabel l | _ => true) = true := by decide +kernel

theorem busTable_frames : busTable.length = busCode.length ∧ (busTable.zip busCode).all (fun x ↦ match x.2 with | some (_, c) => x.1.known && ownFrame c == x.1.own | none => !x.1.known && busOutside.contains x.1.label) = true := by decide +kernel

/-- **Each `deep` is enough** for the function's calls and claims. -/
theorem busTable_enough : busTable.all BusEntry.enough = true := by decide +kernel

/-- **`leaf::prove_balance` and `table_sumcheck::prove` need at most 73728 bytes of stack** above the C library's: the number of `busStack`. -/
theorem bus_stack : [""" + ", ".join(q(x) for x in broots) + """].all (fun l ↦ busTable.any fun e ↦ e.label == l && e.deep ≤ 73728) = true := by decide +kernel

end

#guard_axioms busTable_code
#guard_axioms busNames_plt
#guard_axioms busTable_frames
#guard_axioms busTable_enough
#guard_axioms bus_stack

end ProverAsm.Runtime.X64.Spawn
"""]
    return {"BusStackOk.lean": "\n".join(bs), "ClaimStackData.lean": "\n".join(data), "ClaimStackOk.lean": "\n".join(ok), "WorkerChain.lean": "\n".join(wc)}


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
