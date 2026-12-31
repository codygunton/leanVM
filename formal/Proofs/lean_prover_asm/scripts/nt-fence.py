#!/usr/bin/env python3
"""Does every path from a non-temporal store reach a fence before the job that stores ends?

Text heuristic over the assembly; not a proof of fencing. It reads the pinned `x86v3clmul` prover assembly
(`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`, checked against `SHA256SUMS`) with the directive reader of
`inventory-gen.py`: a *directive index* is the index in the ingested `<Dir>.<Name>.code` of `Bridge/ProverX64V3Clmul/Code/`.

- A STREAM is a store of `movnt*` or `vmovnt*` (`vmovntdq` in the pin).
- A FENCE is `sfence` or `mfence` (STRONG: the job's own obligation, the Rust's `Stream` rule), or a `lock`-prefixed
  instruction or an `xchg` with a memory operand (WEAK: AMD64 APM vol. 2 7.1.3, "a locked instruction ... or an XCHG
  instruction ... must complete after all previous reads and writes"; Intel SDM vol. 3A 8.2.2, "Reads or writes cannot
  be reordered with ... locked instructions"). `cmpxchg` and `xadd` without `lock` are not fences.
- Each function is a control-flow graph of its directives. A conditional jump has both successors, `jmp .L` its target,
  `jmpq *%r` every label of the jump tables (`.LJTI`) that the function names (none: an unresolved end). A call to a
  function of the pin passes through; it is a fence if the callee is FENCED (every path from its entry to a `ret` or a
  tail jump out meets a fence; STRONG and WEAK kept apart). A call that can unwind has an edge to its landing pad, from the
  call-site table of the function's `.gcc_except_table`. A call to a C function, or through a register or a vtable, passes
  through and is listed on a path. `_Unwind_Resume`, `abort`, `exit`, `_exit`, `__stack_chk_fail`, `__assert_fail`,
  `pthread_exit`, `ud2` and a call to a pin function that cannot return end a path with no obligation.
- A byte on the stack that is written once (`movb %r, N(%rsp)`) and otherwise only tested (`cmpb $0/1, N(%rsp)` and a
  `je`/`jne`, moves between) is a FLAG, a `bool`: the walk tracks it along a path, so that the streaming branch of
  `if flag { stream } ... if flag { sfence }` is followed to the fence (`Ntt.RunClosure0`, `Ntt.WithMessageClosure1`).
- The paths of a store: from the store to a `ret` or a tail jump. An unfenced `ret` is followed into every caller of the
  function in the pin (the call's normal return and its landing pad), and so on up, until a fence, or a function that no
  call of the pin reaches (a ROOT: a job run through a vtable or a pointer); an unfenced root is reported.
- Verdicts: `all fenced by sfence/mfence` (every path; `in callers` if the fence is after a return into callers);
  `fenced, but a path only by a lock/xchg` (the job does not fence itself; a lock does); `SOME PATH UNFENCED` with a
  shortest path: the directives where it enters a block, its end and the roots.

The table `nt-fence.tsv` (next to this script; git ignores it) has one row per stream store. The script prints the counts,
the per-function verdicts and the unfenced paths. `--check` compares the counts with `nt-fence.counts`. `--selftest` is a
mutation test: the `sfence`s of three functions turn into `nop`s and their stores, and the callee stores that only they
fence, must be reported. `--glibc LIBC` runs the same analysis on the functions of a C library that hold a non-temporal
store (found by the ranges of `.eh_frame`; calls and tail jumps out of a function count as leaving it).

  nt-fence.py            write the table, print the counts and the lists
  nt-fence.py --check    fail unless the counts are those of `nt-fence.counts`
  nt-fence.py --update   write `nt-fence.counts`
  nt-fence.py --selftest
  nt-fence.py --glibc /lib/x86_64-linux-gnu/libc.so.6
"""

import argparse
import collections
import importlib.util
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
OUT = HERE / "nt-fence.tsv"
COUNTS = HERE / "nt-fence.counts"
HEADLINE = "Text heuristic over the assembly; not a proof of fencing."

NORETURN_EXT = {"_Unwind_Resume", "abort", "exit", "_exit", "__stack_chk_fail", "__assert_fail", "pthread_exit",
                "__cxa_throw", "_Exit"}
STREAM = re.compile(r"v?movnt\w*\b")
LOCKED = re.compile(r"(lock\b|sfence\b|mfence\b)")


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def lsda(lines, at, table):
    """The call-site table of a function: `[(first, end, pad)]`, the instruction counts of the `.Ltmp` labels of its landing
    pads' ranges (`pad` None: no landing pad). Instruction `k` of the function is its `k`-th instruction line."""
    pos, k = {".Lfunc_begin": 0}, 0
    for i in range(at + 1, len(lines)):
        s = lines[i].split("#")[0].strip().replace("\t", " ")
        if s.startswith(".Lfunc_end"):
            pos[".Lfunc_end"] = k
            break
        m = re.fullmatch(r"(\.Ltmp\d+):", s)
        if m:
            pos[m[1]] = k
        elif re.match(r"\.Lfunc_begin\d+:", s):
            pos[".Lfunc_begin"] = 0
        elif s and not re.match(r"\.(cfi_\w+|loc|file|p2align)\b", s) and not s.endswith(":"):
            k += 1
    toks = []
    inside = False
    for s in table:
        if re.match(r"\.Lcst_begin\d+:", s):
            inside = True
        elif re.match(r"\.Lcst_end\d+:", s):
            break
        elif inside:
            m = re.fullmatch(r"\.(uleb128|byte)\s+(.*)", s)
            toks.append((m[1], m[2]) if m else None)
    label = lambda e: pos[".Lfunc_begin"] if e.startswith(".Lfunc_begin") else pos[".Lfunc_end"] if e.startswith(".Lfunc_end") else pos[e]
    out = []
    j = 0
    while j + 3 < len(toks) + 0 and j + 4 <= len(toks):
        s0, ln, pad = toks[j][1], toks[j + 1][1], toks[j + 2]
        j += 4
        a = label(s0.split("-")[0])
        b = label(ln.split("-")[0]) if False else None
        ends = re.fullmatch(r"(\S+)-(\S+)", ln)
        end = label(ends[1])
        p = None
        if pad[0] == "uleb128":
            p = label(pad[1].split("-")[0])
        out.append((a, end, p))
    return out


def read():
    """`(functions, tables, pads)`: `{symbol: (dir, name, program)}`, `{.LJTIn_m: [k of .LBBn_k]}` and the call-site tables."""
    ig = load("inventory_gen", "inventory-gen.py")
    ig.instr = lambda mn, rest: f"{mn} {rest}".strip()
    config = json.loads(ig.TABLES.read_text())
    labels = list(dict.fromkeys(l for x in config["lists"] for l in x["labels"]))
    labels = list(dict.fromkeys(labels + config["constants"] + config["relro_targets"]))
    lines = ig.assembly()
    asm = ig.Assembled(lines, labels + config["relro_locals"])
    first, more = ig.read_functions(lines, asm.pads)
    tables, cur = {}, None
    for l in lines:
        s = l.split("#")[0].strip()
        m = re.fullmatch(r"(\.LJTI\w+):", s)
        if m:
            cur = tables.setdefault(m[1], [])
        elif cur is not None:
            m = re.fullmatch(r"\.long\s+\.LBB\d+_(\w+)-\.LJTI\w+", s)
            if m:
                cur.append(m[1])
            else:
                cur = None
    start = {l[:-1]: i for i, l in enumerate(lines) if l and l[0] != "." and l[0] not in " \t#" and l.endswith(":")}
    exc, cur = collections.defaultdict(list), None
    for l in lines:
        m = re.match(r"\s*\.section\s+(\S+?),", l)
        if m:
            cur = m[1][len(".gcc_except_table."):] if m[1].startswith(".gcc_except_table.") else None
        elif cur and l.strip():
            exc[cur].append(l.split("#")[0].strip())
    pads = {}
    for sym in {f.symbol for f in first + more}:
        pads[sym] = lsda(lines, start[sym], exc.get(sym, []))
    fns = {f.symbol: (f.dir, f.name, [re.sub(r'^\(\.label "(.*)"\)$', r"\1:", p) for p in f.program])
           for f in first + more}
    return fns, tables, pads


class Fn:
    def __init__(self, sym, d, n, program, tables, pads):
        self.sym, self.name, self.prog = sym, f"{d}.{n}", program
        self.label = {}
        for i, p in enumerate(program):
            if p.endswith(":") and not p.startswith("("):
                self.label[p[:-1]] = i
        self.nodes = [i for i, p in enumerate(program) if not p.endswith(":") and not p.startswith("(.align")]
        refs = {t for p in program for t in re.findall(r"\.LJTI\w+", p)}
        suffix = {}
        for l, i in self.label.items():
            m = re.fullmatch(r"\.L.*?_(\w+)", l)
            if m:
                suffix.setdefault(m[1], []).append(i)
        self.pad = {}         # a call's node -> the node of its landing pad
        for lo, hi, p in pads:
            if p is not None and p < len(self.nodes):
                for k in range(lo, min(hi, len(self.nodes))):
                    self.pad.setdefault(self.nodes[k], self.nodes[p])
        self.table = sorted({suffix[k][0] for t in refs for k in tables.get(t, []) if k in suffix})

    def next(self, i):
        """The next node after directive `i`."""
        j = i + 1
        while j < len(self.prog) and (self.prog[j].endswith(":") or self.prog[j].startswith("(.align")):
            j += 1
        return j if j < len(self.prog) else None

    def _node_from(self, i):
        while i < len(self.prog) and (self.prog[i].endswith(":") or self.prog[i].startswith("(.align")):
            i += 1
        return i if i < len(self.prog) else None


def classify(p):
    """(kind, detail) of instruction `p`."""
    mn = p.split()[0]
    if mn.startswith(("ret",)):
        return "ret", None
    if mn in ("ud2", "hlt"):
        return "stop", None
    m = re.fullmatch(r"(call|jmp)q?\s+(.*)", p)
    if m:
        op = m[2].strip()
        if m[1] == "call":
            if op.startswith("*"):
                g = re.fullmatch(r"\*([\w.$]+)@GOTPCREL\(%rip\)", op)
                return "call", ("ext", g[1]) if g else ("ind", op)
            return "call", ("sym", re.sub(r"@PLT$", "", op))
        if op.startswith("*%"):
            return "jmpreg", None
        if op.startswith("*"):
            g = re.fullmatch(r"\*([\w.$]+)@GOTPCREL\(%rip\)", op)
            return "jmpind", ("ext", g[1]) if g else ("ind", op)
        if op.startswith(".L"):
            return "jmp", op
        return "tail", ("sym", re.sub(r"@PLT$", "", op))
    if re.match(r"j\w+\s+\.L", p) and mn != "jmp":
        return "jcc", p.split()[1]
    return "other", None


def is_fence(p, strong=False):
    """A fence; `strong`: `sfence` or `mfence` only (the job's own obligation), not a locked instruction."""
    mn = p.split()[0]
    if mn in ("sfence", "mfence"):
        return True
    if strong:
        return False
    if LOCKED.match(mn):
        return True
    if mn.startswith("xchg"):
        return "(" in p       # a memory operand locks
    return False


def glibc(lib):
    """`(raw, tables, pads)` of the functions of `lib` (by the ranges of `.eh_frame`) that hold a non-temporal store."""
    import subprocess
    frames = subprocess.run(["readelf", "-W", "--debug-dump=frames", lib], capture_output=True, text=True,
                            check=True).stdout
    ranges = sorted({(int(a, 16), int(b, 16)) for a, b in re.findall(r"pc=([0-9a-f]+)\.\.([0-9a-f]+)", frames)})
    ins = []
    for l in subprocess.run(["objdump", "-d", "-w", "--no-show-raw-insn", lib], capture_output=True, text=True,
                            check=True).stdout.splitlines():
        m = re.match(r"\s+([0-9a-f]+):\s+(.*)", l)
        if m:
            ins.append((int(m[1], 16), re.sub(r"\s+", " ", re.sub(r"<.*?>", "", m[2]).strip())))
    import bisect
    addrs = [a for a, _ in ins]
    raw = {}
    for lo, hi in ranges:
        body = ins[bisect.bisect_left(addrs, lo):bisect.bisect_left(addrs, hi)]
        if not any(STREAM.match(x.split()[-1] if False else re.sub(r"^(bnd |notrack |rep[nz]? )", "", x).split()[0])
                   for _, x in body):
            continue
        jump = re.compile(r"(j\w+|call) ([0-9a-f]+)$")
        targets = {int(m[2], 16) for _, x in body if (m := jump.match(re.sub(r"^(bnd |notrack )", "", x).split("#")[0].strip()))}
        prog = []
        for a, x in body:
            x = re.sub(r"^(bnd |notrack )", "", x.split("#")[0].strip())
            if re.match(r"(data16 |cs )*nop|xchg %ax,%ax|endbr64", x):
                continue
            if a in targets and a != lo:
                prog.append(f".LG_{a:x}:")
            m = jump.match(x)
            if m:
                tgt = int(m[2], 16)
                if m[1] == "call":
                    x = f"callq ext_{tgt:x}"
                elif lo <= tgt < hi:
                    x = f"{m[1]} .LG_{tgt:x}"
                else:
                    x = f"jmp ext_{tgt:x}"
            x = re.sub(r"^rep(z)? ret", "ret", x)
            prog.append(x)
        raw[f"glibc_{lo:x}"] = ("glibc", f"{lo:x}", prog)
    return raw, {}, {s: [] for s in raw}


class Program:
    def __init__(self, data=None):
        raw, tables, pads = data or read()
        self.fns = {s: Fn(s, d, n, prog, tables, pads[s]) for s, (d, n, prog) in raw.items()}
        self.noreturn, self.fenced, self.fenced_strong = set(), set(), set()
        self._flags = {}
        self.kinds = {s: {i: classify(f.prog[i]) for i in f.nodes} for s, f in self.fns.items()}
        self.solve()

    def flags(self, f):
        """Stack bytes that are written once (`movb %r, OP`) and otherwise only tested (`cmpb $c, OP` and a `je`/`jne`):
        `{test node: (OP, c, jump taken when the byte equals c)}` and `{write node: OP}`. The byte is a `bool` (0 or 1)."""
        if f.sym in self._flags:
            return self._flags[f.sym]
        ref = collections.defaultdict(list)
        for i in f.nodes:
            for op in re.findall(r"-?\d+\(%r[sb]p\)", f.prog[i]):
                ref[op].append(i)
        tests, writes = {}, {}
        for op, nodes in ref.items():
            ws = [i for i in nodes if re.fullmatch(rf"movb %\w+, {re.escape(op)}", f.prog[i])]
            ts = []
            for i in nodes:
                m = re.fullmatch(rf"cmpb \$([01]), {re.escape(op)}", f.prog[i])
                nj = f._node_from(i + 1)
                for _ in range(4):      # moves and address loads leave the flags alone
                    if nj is not None and re.match(r"(mov|lea)", f.prog[nj]):
                        nj = f._node_from(nj + 1)
                if m and nj is not None and re.match(r"jn?e\s+\.L", f.prog[nj]):
                    ts.append((i, nj, int(m[1]), f.prog[nj].startswith("je")))
            if len(ws) == 1 and len(ws) + len(ts) == len(nodes):
                writes[ws[0]] = op
                for i, nj, c, je in ts:
                    tests[nj] = (op, c, je)
        self._flags[f.sym] = (tests, writes)
        return self._flags[f.sym]

    def walk(self, f, starts, fences=True, hits=None, strong=False):
        """The states `(node, known flags)` reachable from `starts` (nodes, or `(node, flags)`) before a fence.

        Returns `(parent, ends, calls)` keyed by state; `ends` maps an end state to its label."""
        tests, writes = self.flags(f)
        parent, ends, calls = {}, {}, {}
        todo = []
        for s in starts:
            s = s if isinstance(s, tuple) else (s, ())
            if s[0] is not None and s not in parent:
                parent[s] = None
                todo.append(s)
        k = 0
        while k < len(todo):
            key = todo[k]
            k += 1
            i, st = key
            p = f.prog[i]
            if fences and is_fence(p, strong):
                if hits is not None:
                    hits.append(i)
                continue
            kind, det = self.kinds[f.sym][i]
            if kind == "call":
                tag, name = det
                g = self.fns.get(name) if tag == "sym" else None
                if i in f.pad:
                    j = f.pad[i]
                    if (j, st) not in parent:
                        parent[(j, st)] = key
                        todo.append((j, st))
                if name in NORETURN_EXT:
                    continue
                if g is not None:
                    if g.sym in self.noreturn:
                        continue
                    if fences and g.sym in (self.fenced_strong if strong else self.fenced):
                        if hits is not None:
                            hits.append(i)
                        continue
                calls[key] = name if tag != "ind" else "indirect " + name
            if kind in ("tail", "jmpind"):
                tag, name = det if det else ("ind", None)
                g = self.fns.get(name) if tag == "sym" else None
                if name in NORETURN_EXT or (g is not None and g.sym in self.noreturn) \
                        or (fences and g is not None and g.sym in (self.fenced_strong if strong else self.fenced)):
                    continue
                ends[key] = f"tail {name}"
                continue
            if kind == "ret":
                ends[key] = "ret"
                continue
            if kind == "stop":
                continue
            nxt = f._node_from(i + 1)
            if i in writes:
                st = tuple(x for x in st if x[0] != writes[i])
                out = [(nxt, st)]
            elif kind == "jmpreg":
                if not f.table:
                    ends[key] = "unresolved indirect jmp"
                    continue
                out = [(f._node_from(j), st) for j in f.table]
            elif kind == "jmp":
                t = f.label.get(det)
                if t is None:
                    ends[key] = "unresolved jmp"
                    continue
                out = [(f._node_from(t), st)]
            elif kind == "jcc":
                t = f.label.get(det)
                out = [(f._node_from(t), st)] if t is not None else []
                out.append((nxt, st))
                if i in tests:
                    op, c, je = tests[i]
                    known = dict(st).get(op)
                    taken_val = c if je else 1 - c      # the byte's value when the jump is taken
                    out = []
                    for j, v in ((f._node_from(t), taken_val), (nxt, 1 - taken_val)):
                        if known is None or known == v:
                            out.append((j, tuple(sorted({**dict(st), op: v}.items()))))
            else:
                out = [(nxt, st)]
            for j, s2 in out:
                if j is not None and (j, s2) not in parent:
                    parent[(j, s2)] = key
                    todo.append((j, s2))
        return parent, ends, calls

    def reach_states(self, f):
        """`{node: set of flag states}` reachable from the entry (fences ignored)."""
        parent, _, _ = self.walk(f, [f._node_from(0)], fences=False)
        out = collections.defaultdict(set)
        for i, st in parent:
            out[i].add(st)
        return out

    def solve(self):
        changed = True
        while changed:       # least fixpoint of `noreturn`
            changed = False
            for s, f in self.fns.items():
                if s not in self.noreturn and not self.walk(f, [f._node_from(0)], fences=False)[1]:
                    self.noreturn.add(s)
                    changed = True
        for strong, fenced in ((False, self.fenced), (True, self.fenced_strong)):
            changed = True
            while changed:       # least fixpoint of `fenced`
                changed = False
                for s, f in self.fns.items():
                    if s not in fenced and not self.walk(f, [f._node_from(0)], strong=strong)[1]:
                        fenced.add(s)
                        changed = True
        self.callers = collections.defaultdict(list)       # symbol -> [(caller function, node, is tail jump)]
        self.taken = set()                                  # symbols that data words name (vtables, jobs)
        for s, f in self.fns.items():
            for i in f.nodes:
                kind, det = self.kinds[s][i]
                if kind in ("call", "tail") and det[0] == "sym" and det[1] in self.fns:
                    self.callers[det[1]].append((f, i, kind == "tail"))

    def chase(self, g, strong, seen, via):
        """The roots at which an unfenced return of `g` leaves the pin's code, after following it into every caller.

        `via` collects `(caller, call node, first fences)` of the callers that fence it."""
        if g.sym in seen:
            return set()
        seen.add(g.sym)
        sites = self.callers.get(g.sym, [])
        if not sites:
            return {g.name}
        roots = set()
        for h, i, tail in sites:
            if tail:
                roots |= self.chase(h, strong, seen, via)
                continue
            starts = [h._node_from(i + 1)] + ([h.pad[i]] if i in h.pad else [])
            hits = []
            parent, ends, _ = self.walk(h, starts, strong=strong, hits=hits)
            via.append((h.name, i, sorted(set(hits))))
            for e, why in ends.items():
                if why == "ret" or why.startswith("tail"):
                    roots |= self.chase(h, strong, seen, via) if why == "ret" else {f"{h.name} {why}"}
                else:
                    roots.add(f"{h.name} {why}")
        return roots


def path(parent, i):
    out = []
    while i is not None:
        out.append(i)
        i = parent[i]
    return out[::-1]


def blocks(f, nodes):
    """The directives where a path enters a block (a jump's target) and its two ends."""
    out = [nodes[0]]
    for a, b in zip(nodes, nodes[1:]):
        if b != f._node_from(a + 1) or f.prog[a].split()[0].startswith(("call", "j")):
            out.append(b)
    if out[-1] != nodes[-1]:
        out.append(nodes[-1])
    return out


def analyze(P):
    rows, unfenced = [], []
    count = collections.Counter()
    fcount = collections.defaultdict(lambda: collections.Counter())
    fences = collections.Counter()
    reach = {}
    for s, f in P.fns.items():
        for i in f.nodes:
            p = f.prog[i]
            if is_fence(p):
                fences[p.split()[0] if not p.startswith("lock") else "lock"] += 1
            if not STREAM.match(p.split()[0]):
                continue
            count["streams"] += 1
            if f.sym not in reach:
                reach[f.sym] = P.reach_states(f)
            states = reach[f.sym]
            nxt = f._node_from(i + 1)
            starts = [(nxt, st) for st in sorted(states.get(i, {()}))]
            level = {}
            for strong in (True, False):
                parent, ends, calls = P.walk(f, starts, strong=strong)
                roots, via = set(), []
                if ends:
                    seen = set()
                    for e, why in ends.items():
                        if why == "ret":
                            roots |= P.chase(f, strong, seen, via)
                        else:
                            roots.add(f"{f.name} {why}")
                level[strong] = (parent, ends, calls, roots, via)
            parent, ends, calls, roots, via = level[True]
            in_callers = bool(level[True][1]) and not roots
            if not roots:
                verdict = "all fenced by sfence/mfence" + (" in callers" if in_callers else "")
                detail = "; ".join(f"{c}@{n} first fences {h}" for c, n, h in via if h) if in_callers else ""
                rows.append((f.name, i, p, verdict, "", detail))
                fcount[f.name]["sfence"] += 1
                continue
            parent, ends, calls, roots_w, via_w = level[False]
            if not roots_w:
                end = min(level[True][1], key=lambda e: len(path(level[True][0], e)))
                pk = path(level[True][0], end)
                pth = blocks(f, [k[0] for k in pk])
                rows.append((f.name, i, p, "fenced, but a path only by a lock/xchg", f"{level[True][1][end]} at {end[0]}",
                             " ".join(map(str, pth)) + "; strong roots " + ",".join(sorted(roots))))
                fcount[f.name]["lock only"] += 1
                continue
            end = min(ends, key=lambda e: len(path(parent, e)))
            pk = path(parent, end)
            pth = blocks(f, [k[0] for k in pk])
            vias = [calls[k] for k in pk if k in calls]
            flags = dict(pk[0][1])
            rows.append((f.name, i, p, "SOME PATH UNFENCED", f"{ends[end]} at {end[0]}",
                         " ".join(map(str, pth)) + (f" calls {','.join(vias)}" if vias else "")
                         + (f" flags {flags}" if flags else "") + "; roots " + ",".join(sorted(roots_w))))
            fcount[f.name]["SOME PATH UNFENCED"] += 1
            unfenced.append(rows[-1])
    return rows, unfenced, fcount


def selftest(P):
    """Mutation test: with the `sfence` of a function turned into a `nop`, its stores, or its callees' stores that only it
    fences, must be reported unfenced."""
    base = collections.Counter(r[3] for r in analyze(P)[0])
    for name in ("KeccakGkr.RunClosure1Closure0", "Ntt.RunClosure0", "Ntt.WithMessageClosure1"):
        f = next(f for f in P.fns.values() if f.name == name)
        old = list(f.prog)
        for i, p in enumerate(f.prog):
            if p.startswith("sfence"):
                f.prog[i] = "nop"
        P.kinds[f.sym] = {i: classify(f.prog[i]) for i in f.nodes}
        P.fenced, P.fenced_strong = set(), set()
        P.solve()
        rows, unfenced, _ = analyze(P)
        bad = sorted({r[0] for r in unfenced})
        print(f"without the sfences of {name}: {len(unfenced)} unfenced stores, in {bad}")
        f.prog[:] = old
        P.kinds[f.sym] = {i: classify(f.prog[i]) for i in f.nodes}
    P.fenced, P.fenced_strong = set(), set()
    P.solve()
    print("restored:", dict(collections.Counter(r[3] for r in analyze(P)[0])) == dict(base))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--update", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--glibc", metavar="LIBC", help="analyse the non-temporal stores of this C library instead")
    args = ap.parse_args()
    print(HEADLINE)
    P = Program(glibc(args.glibc) if args.glibc else None)
    if args.glibc:
        rows, unfenced, fcount = analyze(P)
        for r in rows:
            print("\t".join(map(str, r[:5])), r[5][:200], sep="\t")
        print(collections.Counter(r[3] for r in rows))
        return
    if args.selftest:
        return selftest(P)
    rows, unfenced, fcount = analyze(P)
    OUT.write_text("function\tdirective\tinstruction\tverdict\tend\tpath\n"
                   + "".join("\t".join(map(str, r)) + "\n" for r in rows))
    mn = collections.Counter()
    for f in P.fns.values():
        for i in f.nodes:
            m = f.prog[i].split()[0]
            if is_fence(f.prog[i]):
                mn["sfence" if m == "sfence" else "mfence" if m == "mfence" else "lock" if m.startswith("lock")
                   else "xchg mem"] += 1
            if STREAM.match(m):
                mn[m] += 1
    funcs = {r[0] for r in rows}
    bad = {r[0] for r in unfenced}
    verdicts = collections.Counter(r[3] for r in rows)
    lines = [f"functions {len(P.fns)}, noreturn {len(P.noreturn)}, fenced {len(P.fenced)}, "
             f"fenced by sfence/mfence {len(P.fenced_strong)}",
             "instructions: " + ", ".join(f"{k} {v}" for k, v in sorted(mn.items())),
             f"stream stores {len(rows)} in {len(funcs)} functions: " + ", ".join(
                 f"{v} {k}" for k, v in sorted(verdicts.items())) + f"; in {len(bad)} functions some path unfenced"]
    counts = "\n".join(lines) + "\n"
    if args.check:
        if not COUNTS.is_file() or COUNTS.read_text() != counts:
            sys.exit("nt-fence.py: the counts differ from nt-fence.counts:\n" + counts)
        print(counts + "are those of nt-fence.counts")
        return
    if args.update:
        COUNTS.write_text(counts)
    print(counts, end="")
    print("per function:")
    for fn in sorted(funcs):
        c = fcount[fn]
        print(f"  {fn}: {sum(c.values())} stores: " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())))
    print("unfenced paths (function, directive, end, path):")
    for r in unfenced:
        print(f"  {r[0]} {r[1]} {r[4]} :: {r[5]}")


if __name__ == "__main__":
    main()
