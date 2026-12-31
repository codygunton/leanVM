#!/usr/bin/env python3
"""Text heuristic over the Lean sources; not a proof of coverage.

The carry-less multiplies of the pinned prover assembly, each with the Lean theorems on main whose names or ranges
cover it, and the fixed target that owns its function.

Reads `formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s` (checked against `SHA256SUMS`) with the directive
reader of `inventory-gen.py` (its `function`, with the assembler's padding from `clang`), so that a *directive index*
is the index in the ingested `<Dir>.<Name>.code` of `Bridge/ProverX64V3Clmul/Code/`. Every `vpclmulqdq` and
`pclmulqdq` directive is a CLMUL SITE. Writes `ProverAsm/FieldLanes64/CLMUL-SITES.tsv` (git ignores it), one row per
site:

    function      `<Dir>.<Name>`, as `prover-names.txt`
    component     the rows (C1.01.., P.xx) that own the function, from `clmul-owners.tsv`: those whose text in
                  `docs/ai/prover-fv/deployment-contracts.md` names it, else (marked `role:`) the row of its role; `none`
    owner class   `merged` (a row with a `*Target.lean` on main, `MERGED`), `wave1`, `later`, or `none`; `role:` when the
                  rows are by role. The best class of the rows
    directive     the index in `<Dir>.<Name>.code`
    instruction   the directive
    found by name `none`, or up to three entries `kind:theorem@file:line` (strongest kind first), then `+N` for more
    status        `found`; `none` (every Lean walk and partial spec of the function was ranged, and none holds the
                  site); or `unread` (the function has one that the script could not range)

The Lean sources of `ProverAsm/` and `ProverX64V3Clmul/` are read as text, never elaborated: nothing here is a proof,
and the cover is a map to be read with the theorems. A function is the code of a `Placed <Dir>.<Name>.code`, or of the
bare `code` that the file opens (`open ...<Name>`, also on a continued line), that an `abbrev code := ...<Name>.code`
names in a namespace of the file, or that is the one function whose `Bridge/.../Code/` module the file imports. The
kinds of cover, strongest first:

- `contract`: a theorem whose first `Placed` hypothesis is the function's code, whose name has `spec` or `contract`,
  whose statement names no pc, start state or cut (`addrOf (k`, `At2 k`, `st.pc`, `st : MachineState`), and whose doc
  comment's title says `contract` or `meets` and no handler, round, loop, segment, step, return or `from .. to`: the
  function's contract, so every site. `PARTIAL` lists theorems that pass but are a stretch of the function, by hand;
  `MANUAL_CONTRACT` those that are whole functions but do not say so.
- `slice`: a theorem that states or uses `slice <code> i n`, or `.slice' i n` in a file of one function, or one of
  `MANUAL` (the C1.08 field-site slices of `Deployment.C1.c108FieldSites`, checked against their file): the sites in
  directives `i` to `i + n - 1`.
- `site`: a spec of a stretch whose statement names two or more pcs `addrOf (k + n)`: the sites between the least and the
  greatest. With one pc, or none, the stretch has no range here: the function's `unread` column has `site`.
- `prog`: a Kraken program of `FieldLanes64/Seq*.lean` and `Sites/*.lean` that `field-sites.py` finds in the assembly,
  with its `*_spec`: a value spec of that instruction sequence, which is not a theorem about the placed function.
- `walk`: a `sym_walk w := run <code> jt <cuts> <start> S` whose cuts and start the script reads (literals, names of
  `def`s in scope that are numbers or lists of them, `X.i` of a `Cut`/`Cut2` that `where`s `i`, or whose helper's
  `i` is one of its parameters), and the theorem in scope that names `w`: the directives that the walk visits from
  the start to a cut, a `ret` or a `call`, along every branch. A walk with cuts or a start that the script does not read
  (`unread`: `walk`) covers nothing here.

A `Placed` hypothesis that is not the first covers its function through its own theorem, not the caller's.

The counts of functions, sites, found, none and unread, by owner class, and the lists of the sites of merged and wave 1
functions that stay none and of the functions that no target owns, are printed. `scripts/clmul-map.counts` holds the
counts that the repository expects. Nothing else here is committed: the table is a local output.

  clmul-map.py           write the table and print the counts and lists
  clmul-map.py --check   fail unless the counts are those of `clmul-map.counts`
  clmul-map.py --update  write `clmul-map.counts`
"""

import argparse
import collections
import importlib.util
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
PKG = HERE.parent
OUT = PKG / "ProverAsm/FieldLanes64/CLMUL-SITES.tsv"
KINDS = ["contract", "slice", "site", "prog", "walk"]
SHOW = 3
OWNERS = HERE / "clmul-owners.tsv"
COUNTS = HERE / "clmul-map.counts"
HEADLINE = "Text heuristic over the Lean sources; not a proof of coverage."

# Rows by wave (`deployment-contracts.md`): Wave 1 is C1.01-06 and 08, C2.01-06, C3.01, 03, 04, 06-08, C4.01-03 and
# C12 but 15 and 19; Wave 0 is P.xx. The rest are Wave 2 and 3: `later`.
def wave1(row):
    m = re.fullmatch(r"([CP])\.?(\d+)\.(\d+)", row)
    if not m:
        return False
    c, n = m[2], int(m[3])
    return {"1": n in (1, 2, 3, 4, 5, 6, 8), "2": n <= 6, "3": n in (1, 3, 4, 6, 7, 8), "4": n <= 3,
            "12": n not in (15, 19)}.get(c, False) and m[1] == "C"

# Rows with a `*Target.lean` on main (`ProverAsm/`, `ProverX64V3Clmul/`), by the row ids that the target names.
MERGED = {"C1.01", "C1.02", "C1.03", "C1.04", "C1.05", "C1.06", "C1.07", "C1.08", "C2.01", "C2.02", "C2.03", "C2.04",
          "C2.05", "C2.06", "C2.07", "C3.01", "C3.03", "C3.04", "C3.05", "C3.06", "C3.08", "C4.01", "C4.02", "C4.05",
          "C5.02", "C5.03", "C5.05", "C7.08", "C8.03", "C9.05", "C10.07", "C11.10", "C12.01", "C12.02", "C12.03",
          "C12.06", "C12.10", "C12.14", "C12.17", "P.04", "P.06", "P.07", "P.08", "P.09"}
RANK = {"merged": 0, "wave1": 1, "later": 2, "none": 3}


# Functions that no execution reaches, whatever the proofs say: their sites are not `none`.
UNREACHED = {f: "unreached: FnOnce::call_once slot-24 shim, never called (asm 449581; 456795, 456805)"
             for f in ("Execute.HintsGPowShim", "Pool.CallOnceShim2")}


def owner_class(rows):
    if not rows:
        return "none"
    return min(("merged" if r in MERGED else "wave1" if wave1(r) else "later" for r in rows), key=RANK.get)


def owners():
    """`{function: (rows, by role)}` from `clmul-owners.tsv`."""
    out = {}
    for l in OWNERS.read_text().split("\n"):
        if l and not l.startswith("#"):
            f, named, role = l.split("\t")[:3]
            out[f] = ([x for x in (named or role).split(",") if x], not named)
    return out


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# MANUAL: (Dir, Name, first directive, directives, theorem, file, text that the file must contain).
MANUAL = [
    ("Field", "MultilinearEqEval", 20, 49, "Deployment.C1.c108FieldSites", "ProverX64V3Clmul/Mle/C1/Sites.lean",
     "he.1.slice' 20 49"),
    ("Field", "MultilinearMleEval", 199, 25, "Deployment.C1.c108FieldSites", "ProverX64V3Clmul/Mle/C1/Sites.lean",
     "hm.1.slice' 199 25"),
    ("Field", "MultilinearMleEval", 139, 18, "Deployment.C1.c108FieldSites", "ProverX64V3Clmul/Mle/C1/Sites.lean",
     "hm.1.slice' 139 18"),
    ("Field", "MultilinearFillEqDoubling", 64, 96, "Deployment.C1.c108FieldSites",
     "ProverX64V3Clmul/Mle/C1/Sites.lean", "hd.1.slice' 64 96"),
    ("Field", "FieldPowers", 85, 10, "Deployment.C1.c108FieldSites", "ProverX64V3Clmul/Mle/C1/Sites.lean",
     "hp.1.slice' 85 10"),
]


# --- The sites ------------------------------------------------------------------------------------------------------

KEYS = {}      # (dir, name) -> the Rust names in the demangled symbol, lower case
NOKEY = {"closure", "shim", "call_once", "parallel", "drain_into_slots", "for_each", "lean_vm_core", "primitives", "pcs",
         "keccak_gkr", "std", "core", "alloc", "iter", "sync", "once", "vec", "cpu", "from", "function", "ops"}


def sites():
    """`{(dir, name): (program, asm line of each directive or None)}` for the functions with a carry-less multiply."""
    ig = load("inventory_gen", "inventory-gen.py")
    ig.instr = lambda mn, rest: f"{mn} {rest}".strip()   # the text of an instruction, not its Lean term
    config = json.loads(ig.TABLES.read_text())
    labels = list(dict.fromkeys(l for x in config["lists"] for l in x["labels"]))
    labels = list(dict.fromkeys(labels + config["constants"] + config["relro_targets"]))
    lines = ig.assembly()
    asm = ig.Assembled(lines, labels + config["relro_locals"])
    first, more = ig.read_functions(lines, asm.pads)
    fs = load("field_sites", "field-sites.py")
    start = {l[:-1]: i for i, l in enumerate(lines) if l and l[0] != "." and l[0] not in " \t#" and l.endswith(":")}
    out = {}
    for f in first + more:
        clmul = [d for d, s in enumerate(f.program) if re.match(r"v?pclmulqdq\b", s)]
        if not clmul:
            continue
        KEYS[f.dir, f.name] = {x.lower() for x in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", fs.demangle(f.symbol))} - NOKEY
        # the asm line of each instruction directive: the k-th instruction line is the k-th such directive
        instr_lines = []
        for i in range(start[f.symbol] + 1, len(lines)):
            s = lines[i].split("#")[0].strip().replace("\t", " ")
            if s.startswith(".Lfunc_end"):
                break
            if not s or re.match(r"\.(cfi_\w+|loc|file|p2align)\b", s) or s.endswith(":"):
                continue
            instr_lines.append(i + 1)
        is_instr = [not (p.startswith("(.label") or p.startswith("(.align")) for p in f.program]
        if sum(is_instr) != len(instr_lines):
            sys.exit(f"clmul-map.py: {f.dir}.{f.name}: {sum(is_instr)} instructions, {len(instr_lines)} lines")
        it = iter(instr_lines)
        out[f.dir, f.name] = (f.program, [next(it) if k else None for k in is_instr])
    return out


# --- The Lean sources -----------------------------------------------------------------------------------------------

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|nonrec|noncomputable|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)")
IDENT = re.compile(r"[A-Za-z_][\w'.!?]*")
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(\S+)")


class Source:
    def __init__(self, path, text):
        self.path, self.text = path, text
        self.module = path[:-5].replace("/", ".")
        self.lines = text.split("\n")
        self.ns_at = []          # the namespace at each line
        self.opens = []          # (line, tokens, exposed)
        self.decls = []          # (line, kind, name); `sym_walk` commands are decls of kind `walk`
        self.imports = []
        stack = []
        for i, l in enumerate(self.lines):
            m = re.match(r"namespace\s+(\S+)", l)
            if m:
                stack.append(m[1])
            m = re.match(r"end\s+(\S+)", l)
            if m and stack and stack[-1] == m[1]:
                stack.pop()
            self.ns_at.append(".".join(stack))
            m = IMPORT.match(l)
            if m:
                self.imports.append(m[1])
            m = re.match(r"open\s+(.*?)(?:\s+in)?$", l)
            if m:
                m = re.match(r"open\s+(.*?)(?:\s+in)?$", self.command(i))
                exposed = "(code" in m[1] or " code)" in m[1]
                toks = re.findall(r"[A-Za-z_][\w.']*", re.sub(r"\([^)]*\)", "", m[1]))
                self.opens.append((i, toks, exposed))
            m = DECL.match(l)
            if m:
                self.decls.append((i, m[1], m[2]))
            else:
                m = re.match(r"sym_walk\w*\s+(\w+)", l)
                if m:
                    self.decls.append((i, "walk", m[1]))
        self.idents = {}         # declaration index -> identifiers of its body

    def end_of(self, k):
        return self.decls[k + 1][0] if k + 1 < len(self.decls) else len(self.lines)

    def body(self, k):
        return "\n".join(self.lines[self.decls[k][0]:self.end_of(k)])

    def signature(self, k):
        b = self.body(k)
        j = b.find(":=")
        return b if j < 0 else b[:j]

    def decl_at(self, line):
        best = None
        for k, (i, _, _) in enumerate(self.decls):
            if i <= line:
                best = k
            else:
                break
        return best

    def doc(self, line):
        """The doc comment that ends just above `line`, or ''."""
        j = line - 1
        while j >= 0 and self.lines[j].lstrip().startswith("@["):
            j -= 1
        if j < 0 or not self.lines[j].rstrip().endswith("-/"):
            return ""
        i = j
        while i >= 0 and not self.lines[i].lstrip().startswith("/--"):
            i -= 1
        return " ".join(x.strip() for x in self.lines[max(i, 0):j + 1])

    def command(self, line):
        """The text of the command at `line`, with its indented continuation."""
        out = [self.lines[line]]
        for l in self.lines[line + 1:]:
            if not l.strip() or not l[0].isspace():
                break
            out.append(l)
        return " ".join(x.strip() for x in out)


def all_functions():
    """`(dir, name)` of every function of `prover-names.txt`, ingested or not."""
    ig = load("inventory_gen", "inventory-gen.py")
    rows = [l.split() for l in ig.NAMES.read_text().splitlines() if l and not l.startswith("#")]
    return {(r[2], r[1]) for r in rows}


def lean_files():
    out = []
    for top in ("ProverAsm", "ProverX64V3Clmul"):
        for p in sorted((PKG / top).rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            out.append(Source(str(p.relative_to(PKG)), p.read_text()))
    return out


class World:
    """Every Lean source, the function that each file's `code` names, and the scopes of names."""

    def __init__(self, allfns, sources):
        self.fns = allfns
        self.sources = sources
        self.by_path = {s.path: s for s in sources}
        self.by_module = {s.module: s for s in sources}
        self.byname = collections.defaultdict(list)
        for d, n in allfns:
            self.byname[n].append(d)
        self.alias = {}          # `<ns>.code` of an abbrev -> the expression it names
        self.defs = collections.defaultdict(list)       # name -> [(source, decl index)]
        self.thms = collections.defaultdict(list)       # identifier -> [(source, decl index)] of theorems using it
        for s in sources:
            for i, l in enumerate(s.lines):
                m = re.match(r"\s*abbrev\s+code\b[^:]*:[^:]*:=\s*([\w.']+)\.code\b", l)
                if m:
                    self.alias[(s.ns_at[i] + ".code").lstrip(".")] = m[1]
            for k, (i, kind, name) in enumerate(s.decls):
                if kind in ("def", "abbrev"):
                    self.defs[name.split(".")[-1]].append((s, k))
                if kind in ("theorem", "lemma"):
                    ids = {x.split(".")[-1] for x in IDENT.findall(s.body(k))}
                    for x in ids:
                        self.thms[x].append((s, k))
        self._scope, self._bind = {}, {}

    # -- scopes
    def scope(self, s):
        """The sources `s` imports, transitively, and itself."""
        if s.path not in self._scope:
            seen, todo = {s.path}, [s]
            while todo:
                for m in todo.pop().imports:
                    t = self.by_module.get(m)
                    if t and t.path not in seen:
                        seen.add(t.path)
                        todo.append(t)
            self._scope[s.path] = seen
        return self._scope[s.path]

    def visible(self, s, name):
        """The declarations `name` may mean in `s`: its own, else those of its scope."""
        c = self.defs.get(name.split(".")[-1], [])
        own = [(t, k) for t, k in c if t is s]
        if own:
            return own
        sc = self.scope(s)
        return [(t, k) for t, k in c if t.path in sc]

    # -- the function that `code` names
    def qualified(self, expr, near=()):
        """The function `<..>.<Dir>.<Name>` of `expr`; a bare `<Name>` in several dirs is the one in `near`'s dirs."""
        parts = expr.split(".")
        names = self.byname.get(parts[-1])
        if not names:
            return None
        if len(parts) >= 2 and parts[-2] in names:
            return parts[-2], parts[-1]
        if len(names) == 1:
            return names[0], parts[-1]
        hit = [d for d in names if d in near]
        return (hit[0], parts[-1]) if len(hit) == 1 else None

    def near(self, s, line):
        """The components of the namespace and of the namespaces opened at `line` of `s`."""
        out = set(s.ns_at[line].split("."))
        for i, toks, _ in s.opens:
            if i > line:
                break
            for t in toks:
                out |= set(t.split("."))
        return out

    def of_expr(self, s, line, expr):
        """The function of `<expr>.code`, as written at `line` of `s` (`expr` empty: the bare `code`)."""
        if not expr:
            return self.of_code(s, line)
        f = self.qualified(expr, self.near(s, line))
        if f:
            return f
        hit = self.alias.get(expr + ".code") or self.alias.get(s.ns_at[line] + "." + expr + ".code")
        return self.qualified(hit) if hit else None

    def of_code(self, s, line):
        cands, exposed = [], []
        for i, toks, ex in s.opens:
            if i > line:
                break
            for t in toks:
                f = self.qualified(t)
                if f and f[1] == t.split(".")[-1]:
                    (exposed if ex else cands).append(f)
        if exposed:
            return exposed[-1]
        ns = s.ns_at[line].split(".")
        for k in range(len(ns), 0, -1):
            hit = self.alias.get(".".join(ns[:k]) + ".code")
            if hit and self.qualified(hit):
                return self.qualified(hit)
        for i, toks, _ in s.opens:
            if i > line:
                break
            for t in toks:
                hit = self.alias.get(t + ".code")
                if hit and self.qualified(hit):
                    return self.qualified(hit)
        f = self.qualified(".".join(ns))
        if f and f[1] == ns[-1]:
            return f
        uniq = list(dict.fromkeys(cands))
        if len(uniq) == 1:
            return uniq[0]
        imported = list(dict.fromkeys(self.code_imports(s)))
        if len(imported) == 1 and not uniq:
            return imported[0]
        both = [c for c in uniq if c in imported]
        return both[0] if len(both) == 1 else None

    def code_imports(self, s):
        out = []
        for m in s.imports:
            r = re.fullmatch(r"Bridge\.ProverX64V3Clmul\.Code\.(\w+)\.(\w+)", m)
            if r and (r[1], r[2]) in self.fns:
                out.append((r[1], r[2]))
        return out

    def binding(self, s, depth=0):
        """The function that a bare `code` in `s` names, through its imports if `s` does not say."""
        if s.path in self._bind:
            return self._bind[s.path]
        self._bind[s.path] = None
        f = self.of_code(s, len(s.lines) - 1)
        if f is None and depth < 6:
            found = {self.binding(t, depth + 1) for m in s.imports if (t := self.by_module.get(m))}
            found.discard(None)
            f = next(iter(found)) if len(found) == 1 else None
        self._bind[s.path] = f
        return f

    # -- values of names
    def nat(self, s, expr, depth=0):
        """A literal, `X.i` of a cut `X`, or a `def` of one: a number, or None."""
        expr = expr.strip()
        while expr.startswith("(") and expr.endswith(")") and balanced(expr[1:-1]):
            expr = expr[1:-1].strip()
        if re.fullmatch(r"\d+", expr):
            return int(expr)
        if depth > 6:
            return None
        rf = re.fullmatch(r"([\w']+)\.(\w+)", expr)
        if rf:      # a field of a record literal: `def s0 : Site := { i := 3014, iR := 6935, .. }`
            vals = set()
            for t, k in self.visible(s, rf[1]):
                rhs = t.body(k).split(":=", 1)[1].strip() if ":=" in t.body(k) else ""
                if rhs.startswith("{") and not re.match(r"\{\s*[\w']+\s+with\b", rhs):
                    mm = re.search(rf"\b{rf[2]}\s*:=\s*(\d+)", rhs)
                    vals.add(int(mm[1]) if mm else None)
            if len(vals) == 1 and None not in vals:
                return vals.pop()
        ap = re.fullmatch(r"\(([\w']+)((?:\s+[^\s()]+)+)\)\.i", expr)
        if ap:
            vals = {self.cut_i(t, k, depth, split_args(ap[2])) for t, k in self.visible(s, ap[1])}
            return vals.pop() if len(vals) == 1 else None
        m = re.fullmatch(r"([\w']+(?:\.[\w']+)*?)(?:\.i)?", expr)
        if not m:
            return None
        vals = set()
        for t, k in self.visible(s, m[1]):
            b = t.body(k)
            head = b.split(":=")[0].split(" where")[0]
            if re.search(r":\s*Cut2?\s*$", head.strip()):
                vals.add(self.cut_i(t, k, depth))
            elif re.search(r":\s*Nat\s*$", head.strip()) and ":=" in b:
                vals.add(self.nat(t, re.sub(r"--[^\n]*", "", b.split(":=", 1)[1]).split("\n\n")[0], depth + 1))
            else:
                vals.add(None)
        return vals.pop() if len(vals) == 1 else None

    def cut_i(self, t, k, depth, args=()):
        """The directive `i` of the `Cut`/`Cut2` that declaration `k` of `t` defines, applied to `args`."""
        b = re.sub(r"--[^\n]*", "", t.body(k))
        if re.search(r"\bwhere\b", b.split(":=")[0] + b.split("\n")[0]):
            m = re.search(r"^\s+i\s*:=\s*(\S+)\s*$", b, re.M)
            if not m:
                return None
            params = [x for g in re.findall(r"\(([^():]+?)\s*:", b.split(":=")[0].split(" where")[0]) for x in g.split()]
            if m[1] in params:
                j = params.index(m[1])
                return self.nat(t, args[j], depth + 1) if j < len(args) else None
            return self.nat(t, m[1], depth + 1)
        rhs = b.split(":=", 1)[1].strip() if ":=" in b else ""
        if rhs.startswith("{"):
            m = re.search(r"\bi\s*:=\s*(\d+)", rhs)
            if m:
                return int(m[1])
            m = re.match(r"\{\s*([\w']+)\s+with\b", rhs)
            return self.nat(t, m[1], depth + 1) if m and not re.search(r"\bi\s*:=", rhs) else None
        args = split_args(rhs.split("\n\n")[0])
        if not args:
            return None
        if args[0].endswith(".entry"):
            return 0
        for u, kk in self.visible(t, args[0]):
            fb = re.sub(r"--[^\n]*", "", u.body(kk))
            sig = fb.split(":=")[0].split(" where")[0]
            params = [x for g in re.findall(r"\(([^():]+?)\s*:", sig) for x in g.split()]
            m = re.search(r"^\s+i\s*:=\s*(\S+)\s*$", fb, re.M)
            if not m:
                return None
            if re.fullmatch(r"\d+", m[1]):
                return int(m[1])
            if m[1] in params and params.index(m[1]) + 1 < len(args):
                return self.nat(t, args[params.index(m[1]) + 1], depth + 1)
            return None
        return None

    def nats(self, s, expr, depth=0):
        """A list of numbers: `[..]`, names of such lists, `++`; or None if one entry is not read."""
        expr = expr.strip()
        while expr.startswith("(") and expr.endswith(")") and balanced(expr[1:-1]):
            expr = expr[1:-1].strip()
        parts = split_top(expr, "++")
        if len(parts) > 1:
            out = []
            for p in parts:
                r = self.nats(s, p, depth + 1)
                if r is None:
                    return None
                out += r
            return out
        if expr.startswith("[") and expr.endswith("]"):
            inner = expr[1:-1].strip()
            out = []
            for e in split_top(inner, ",") if inner else []:
                v = self.nat(s, e, depth + 1)
                if v is None:
                    return None
                out.append(v)
            return out
        if depth > 6 or not re.fullmatch(r"[\w']+(?:\.[\w']+)*", expr):
            return None
        vals = []
        for t, k in self.visible(s, expr):
            b = t.body(k)
            if ":=" not in b or not re.search(r":\s*List\s+Nat\b", b.split(":=")[0]):
                vals.append(None)
                continue
            rhs = re.sub(r"--[^\n]*", "", b.split(":=", 1)[1]).split("\n\n")[0]
            vals.append(self.nats(t, " ".join(rhs.split()), depth + 1))
        uniq = {tuple(v) if v is not None else None for v in vals}
        return list(uniq.pop()) if len(uniq) == 1 and None not in uniq else None


def balanced(s):
    d = 0
    for c in s:
        d += c in "([⟨{"
        d -= c in ")]⟩}"
        if d < 0:
            return False
    return d == 0


def split_top(s, sep):
    """`s` split at `sep` outside brackets."""
    out, d, cur, i = [], 0, "", 0
    while i < len(s):
        c = s[i]
        if c in "([⟨{":
            d += 1
        elif c in ")]⟩}":
            d -= 1
        if d == 0 and s.startswith(sep, i):
            out.append(cur)
            cur, i = "", i + len(sep)
            continue
        cur += c
        i += 1
    out.append(cur)
    return out


def split_args(s):
    """The whitespace-separated arguments of `s`, brackets kept whole."""
    out, d, cur = [], 0, ""
    for c in s:
        if c in "([⟨{":
            d += 1
        elif c in ")]⟩}":
            d -= 1
        if c.isspace() and d == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += c
    if cur:
        out.append(cur)
    return out


# --- The cover ------------------------------------------------------------------------------------------------------

def reach(program, start, cuts):
    """The directives a walk from `start` visits before it passes a cut, following jumps; calls fall through."""
    labels = {}
    for i, p in enumerate(program):
        m = re.fullmatch(r'\(\.label "(.*)"\)', p)
        if m:
            labels[m[1]] = i
    seen, todo = set(), [start]
    while todo:
        i = todo.pop()
        while 0 <= i < len(program) and i not in seen and (i == start or i not in cuts):
            seen.add(i)
            p = program[i]
            if re.match(r"(retq?|ud2|hlt|callq?)\b", p) or re.match(r"jmpq?\s+\*", p):
                break
            m = re.match(r"j\w+\s+(\.L\S+)$", p)
            if m and m[1] in labels:
                todo.append(labels[m[1]])
                if re.match(r"jmp\b", p):
                    break
            i += 1
    return seen


SPEC = re.compile(r"(?i)spec|contract")
PARTIAL_TITLE = re.compile(r"(?i)\b(handler|rounds?|panic|loops?|steps?|iteration|after|return|from `?\w+`? to)\b")
# Theorems whose title says contract but whose code is a stretch of the function, read by hand.
PARTIAL = {"keep_spec_placed": "commit_keeping, inlined in the middle of CpuProveExecution",
           "get_spec": "the zero test `get(k)` of an arithmetic handler of SegmentsSegment"}
# Whole-function contracts whose title does not say so, read by hand: (dir, name, theorem, file).
MANUAL_CONTRACT = [
    ("Witness", "LayoutLayoutOf", "layoutOf_spec", "ProverAsm/Bus/X64/LayoutOf/Tail/End/Format.lean"),
    ("Execute", "HintsGPowClosure02", "closure_spec", "ProverX64V3Clmul/Hints/Closure.lean"),
    ("Field", "MleEvalParClosure0", "eval_spec", "ProverX64V3Clmul/Pool/MleEvalPar/Eval.lean"),
    ("Ntt", "RunLayersClosure2", "oct_spec", "ProverAsm/Commit/X64/RunLayers/Oct/Spec.lean"),
    ("Ntt", "RunLayersClosure3", "quad_spec", "ProverAsm/Commit/X64/RunLayers/Quad/Spec.lean"),
    ("Ntt", "RunLayersClosure4", "lone_spec", "ProverAsm/Commit/X64/RunLayers/Lone/Spec.lean"),
    ("Whir", "RecursiveProverWithPreparedBasisClosure2Closure1", "recDrainSpec", "ProverAsm/Whir/X64/RecDrain/Spec.lean"),
]


def evidence(fns, w):
    """`{function: [(kind, range, theorem, file, line)]}` with range `None` (the whole function), `(lo, hi)` (directives
    `lo` to `hi - 1`) or `(start, cuts)` of a walk; and `{function: [unread items]}`."""
    ev = collections.defaultdict(list)
    unread = collections.defaultdict(list)
    placed = re.compile(r"Placed\s+\(?\s*([\w.']*?)\.?\bcode\b")
    slice1 = re.compile(r"\bslice\s+([\w.']*?)\.?\bcode\s+(\d+)\s+(\d+)\b")
    slice2 = re.compile(r"\.slice'\s+(\d+)\s+(\d+)\b")
    for s in w.sources:
        file_fns = None
        # a theorem whose first `Placed` names the function's code: a contract of the whole function, or a spec of a
        # stretch of it (its statement names a pc, a start state or a cut: the directives it states, if two)
        if "Placed" in s.text:
            for k, (i, kind, name) in enumerate(s.decls):
                if kind not in ("theorem", "lemma"):
                    continue
                sig = s.signature(k)
                m = placed.search(sig)
                if not m:
                    continue
                f = w.of_expr(s, i, m[1])
                if f not in fns:
                    continue
                if re.search(r"_steps?$|_run$|_walk$", name):
                    continue
                elif not SPEC.search(name.split(".")[-1]):
                    continue
                elif re.search(r"addrOf\s*\(k|\bAt2 k\b|\bst\s*:\s*MachineState|\bst\.pc\b", sig):
                    pcs = sorted({int(x) for x in re.findall(r"addrOf\s*\(k\s*\+\s*(\d+)\)", sig)})
                    if len(pcs) >= 2:
                        ev[f].append(("site", (pcs[0], pcs[-1] + 1), name, s.path, i + 1))
                    else:
                        unread[f].append(("site", s.path))
                else:
                    doc = s.doc(i)
                    title = (re.search(r"\*\*(.*?)\*\*", doc) or re.search(r"/--\s*(.*?)(?:\.|-/)", doc) or [0, ""])[1]
                    named = any(key in title.lower() for key in KEYS.get(f, ()))
                    if (name in PARTIAL or not re.search(r"(?i)contract|meets", title) or PARTIAL_TITLE.search(title)
                            or re.search(r"\d{3,}|→", title) or not named):
                        unread[f].append(("site", s.path))
                    else:
                        ev[f].append(("contract", None, name, s.path, i + 1))
        # slices
        for i, l in enumerate(s.lines):
            k = s.decl_at(i)
            if k is None or s.decls[k][1] not in ("theorem", "lemma"):
                continue
            m = slice1.search(l)
            if m:
                f = w.of_expr(s, i, m[1])
                if f in fns:
                    ev[f].append(("slice", (int(m[2]), int(m[2]) + int(m[3])), s.decls[k][2], s.path, s.decls[k][0] + 1))
                continue
            m = slice2.search(l)
            if m:
                if file_fns is None:
                    file_fns = set()
                    for j, ll in enumerate(s.lines):
                        for pm in placed.finditer(ll):
                            g = w.of_expr(s, j, pm[1])
                            if g in fns:
                                file_fns.add(g)
                    if not file_fns:
                        file_fns = set(w.code_imports(s))
                if len(file_fns) == 1:
                    ev[next(iter(file_fns))].append(("slice", (int(m[1]), int(m[1]) + int(m[2])), s.decls[k][2],
                                                     s.path, s.decls[k][0] + 1))
        # walks: `sym_walk name := run code jt cuts start state`
        for k, (i, kind, name) in enumerate(s.decls):
            if kind != "walk":
                continue
            args = split_args(s.command(i).split(":=", 1)[1]) if ":=" in s.command(i) else []
            if len(args) < 5 or args[0] != "run":
                continue
            cexpr = args[1]
            f = w.of_expr(s, i, cexpr[:-5].rstrip(".") if cexpr.endswith("code") and cexpr != "code" else "") \
                if cexpr.endswith("code") else None
            if f not in fns:
                continue
            cuts, start = w.nats(s, args[3]), w.nat(s, args[4])
            users = [(t, kk) for t, kk in w.thms.get(name, []) if t is s or t.path in w.scope(t) and s.path in w.scope(t)]
            if cuts is None or start is None:
                unread[f].append(("walk", s.path))
                continue
            for t, kk in users:
                ev[f].append(("walk", (start, frozenset(cuts)), t.decls[kk][2], t.path, t.decls[kk][0] + 1))
    for d, n, thm, path in MANUAL_CONTRACT:
        src = w.by_path[path]
        line = next((i for i, l in enumerate(src.lines) if re.match(rf"theorem {re.escape(thm)}\b", l)), None)
        if line is None:
            sys.exit(f"clmul-map.py: MANUAL_CONTRACT: {thm} is not in {path}")
        ev[d, n].append(("contract", None, thm, path, line + 1))
    for d, n, lo, cnt, thm, path, anchor in MANUAL:
        src = w.by_path[path]
        line = next((i for i, l in enumerate(src.lines) if f"theorem {thm.split('.')[-1]}" in l), None)
        if line is None or anchor not in src.text:
            sys.exit(f"clmul-map.py: MANUAL: {thm} or `{anchor}` is not in {path}")
        ev[d, n].append(("slice", (lo, lo + cnt), thm, path, line + 1))
    return ev, unread


def programs(fns, w):
    """The Kraken programs of `FieldLanes64` found in the assembly: `{(function, asm line): [(theorem, file, line)]}`."""
    fs = load("field_sites", "field-sites.py")
    lines = fs.ASM.read_text().split("\n")
    owner = {}
    for f, (_, asm_lines) in fns.items():
        for no in asm_lines:
            if no:
                owner[no] = f
    out = collections.defaultdict(list)
    for prog, file, lo, hi in fs.find_specs(lines):
        short = prog.split(".")[-1]
        cands = [(t, k) for t, k in w.thms.get(short, [])
                 if t.path.startswith("ProverAsm/FieldLanes64/") and SPEC.search(t.decls[k][2])]
        if not cands:
            continue
        t, k = min(cands, key=lambda c: (c[0].path, c[1]))
        for no in range(lo, hi + 1):
            if no in owner:
                out[owner[no], no].append((t.decls[k][2], t.path, t.decls[k][0] + 1))
    return out


def cover(fns, ev, prog):
    """`{(function, directive): [(kind, theorem, file, line)]}`."""
    out = collections.defaultdict(list)
    for f, (program, asm_lines) in fns.items():
        sites = [d for d, p in enumerate(program) if re.match(r"v?pclmulqdq\b", p)]
        for kind, rng, thm, path, line in ev.get(f, []):
            if kind == "walk":
                reached = reach(program, rng[0], rng[1])
                hit = [d for d in sites if d in reached]
            elif rng is None:
                hit = sites
            else:
                hit = [d for d in sites if rng[0] <= d < rng[1]]
            for d in hit:
                out[f, d].append((kind, thm, path, line))
        for d in sites:
            for thm, path, line in prog.get((f, asm_lines[d]), []):
                out[f, d].append(("prog", thm, path, line))
    return out


# --- The table ------------------------------------------------------------------------------------------------------

def table():
    fns = sites()
    w = World(all_functions(), lean_files())
    ev, unread = evidence(set(fns), w)
    cov = cover(fns, ev, programs(fns, w))
    own = owners()
    missing = {f"{d}.{n}" for d, n in fns} ^ set(own)
    if missing:
        sys.exit(f"clmul-map.py: clmul-owners.tsv and the functions differ: {sorted(missing)[:5]}")
    rows = []
    for (d, n), (program, asm_lines) in sorted(fns.items()):
        f = f"{d}.{n}"
        comp, role = own[f]
        cls = owner_class(comp)
        for k, p in enumerate(program):
            if not re.match(r"v?pclmulqdq\b", p):
                continue
            c = list(dict.fromkeys(cov.get(((d, n), k), [])))
            c.sort(key=lambda e: (KINDS.index(e[0]), e[2], e[3], e[1]))
            text = ";".join(f"{kd}:{t}@{pa}:{ln}" for kd, t, pa, ln in c[:SHOW])
            if len(c) > SHOW:
                text += f";+{len(c) - SHOW}"
            status = ("found" if c else "unreached" if f in UNREACHED else "unread" if unread.get((d, n))
                      else "none")
            rows.append(dict(f=f, comp=("role:" if role else "") + (",".join(comp) or "none"), cls=cls, role=role,
                             k=k, p=p, text=text or "none", status=status))
    body = "function\tcomponent\towner class\tdirective\tinstruction\tfound by name\tstatus\n" + "".join(
        "\t".join((r["f"], r["comp"], r["cls"], str(r["k"]), r["p"], r["text"], r["status"])) + "\n" for r in rows)
    return body, rows


def report(rows):
    """The lines of the report: the counts (what `--check` compares), then the lists."""
    funcs = {r["f"] for r in rows}
    count = collections.Counter(r["status"] for r in rows)
    out = [f"functions {len(funcs)}, sites {len(rows)}, found {count['found']}, none {count['none']}, "
           f"unread {count['unread']}, unreached {count['unreached']}"]
    kinds = collections.Counter(r["text"].split(":")[0] for r in rows if r["status"] == "found")
    out.append("found, by strongest kind: " + ", ".join(f"{k} {kinds[k]}" for k in KINDS if kinds[k]))
    for cls in RANK:
        fs = {r["f"] for r in rows if r["cls"] == cls}
        c = collections.Counter(r["status"] for r in rows if r["cls"] == cls)
        out.append(f"owner {cls}: functions {len(fs)}, sites {sum(c.values())}, found {c['found']}, "
                   f"none {c['none']}, unread {c['unread']}, unreached {c['unreached']}")
    out.append("")
    hard = collections.defaultdict(list)
    for r in rows:
        if r["cls"] in ("merged", "wave1") and r["status"] != "found":
            hard[r["f"], r["status"], r["cls"]].append(r["k"])
    out.append("sites of merged and wave 1 functions that are not found (function, status, class, directives):")
    out += [f"  {f} {s} {c} {','.join(map(str, ks))}" for (f, s, c), ks in sorted(hard.items())
            if s != "unreached"] or ["  (none)"]
    out.append("unreached functions (status of their own):")
    out += [f"  {f}: {why}" for f, why in UNREACHED.items()]
    out.append("functions that no target owns (no row names them):")
    out += [f"  {f}" for f in sorted({r["f"] for r in rows if r["role"]})] or ["  (none)"]
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--update", action="store_true")
    args = ap.parse_args()
    print(HEADLINE)
    body, rows = table()
    lines = report(rows)
    counts = "\n".join(lines[:lines.index("")]) + "\n"
    if args.check:
        if not COUNTS.is_file() or COUNTS.read_text() != counts:
            sys.exit("clmul-map.py: the counts differ from clmul-map.counts:\n" + counts)
        print(counts + "are those of clmul-map.counts")
        return
    if args.update:
        COUNTS.write_text(counts)
    if not OUT.is_file() or OUT.read_text() != body:
        OUT.write_text(body)
    print("\n".join(lines))


if __name__ == "__main__":
    main()
