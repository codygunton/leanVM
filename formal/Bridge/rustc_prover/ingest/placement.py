#!/usr/bin/env python3
"""The placement of the prover pin's ingested functions, and what its linked-ELF check reads.

Usage: placement.py [--report FILE] [--state LABELS_FILE] [--check]

Reads `prover-names.txt` (`wrappers.sh`), `rodata-contracts.json`, `callees.txt` and the pinned assembly
(`../build.sh` writes it), and writes, from `formal/`:

- `Bridge/ProverAsm/StatementX64/Functions.lean`: one list per code directory (`busFns`, ...), each function as its
  entry label and its ingested code, their list `proverDirs`, `proverFunctions` their concatenation, and `AllPlaced`,
  every one of them placed in the host's program;
- `Bridge/ProverAsm/StatementX64/Rodata.lean`: `proverRodata`, the read-only tables of the lists
  `rodata-contracts.json` names (their Lean names from `Proofs/lean_prover_asm/cli/DumpTables.lean`), and
  `proverExtern`, the labels the ingested code names outside itself and those tables: the callees of `callees.txt`,
  the functions whose address it takes and does not ingest, the vtables the contracts state (`labels`, relocated data
  that no byte check reads), the config's `unstated` labels, the labels only a panic reads (`rodata-closure.py`'s
  `panic_operand`), and the other labels an ingested function reads (`externUnlisted`: no contract states them yet);
- `Proofs/lean_prover_asm/ProverAsm/Placement.lean`: `ProverAsm.Placement.<Dir>.placed_of_<Short>`, from `AllPlaced`,
  for every function.

A directory's list has at most 90 entries, so that the elaborator reads an entry by index within its default recursion
depth (one list of all 653 functions exceeds it). With `--check`, it fails when a written file is stale, and when a
function the end statements reach reads a label that no table, `constants` entry, `unstated` group or panic covers. It prints the
count of unlisted labels and of those a function the end statements reach reads (`reached`: the closure of the entry
points over calls and taken addresses), and with `--report FILE` writes each with its readers, `*` marking the reached:
those must be stated in `rodata-contracts.json` before the end theorem. `--state LABELS_FILE` adds to its `constants` an
entry for each label of the file (one per line): the label, its bytes from the assembly and the ingested functions that
read it. A `constants` entry is a table of `proverRodata` (`proverConstants`), and the generator fails when its bytes
are not the assembly's, its data is relocated, no ingested function reads it, or a table list also holds it.
"""

import importlib.util
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAL = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
NAMES = os.path.join(HERE, "prover-names.txt")
CONTRACTS = os.path.join(HERE, "rodata-contracts.json")
CALLEES = os.path.join(HERE, "callees.txt")
ASM = os.path.join(HERE, "..", "shim", "asm", "prover-x86v3clmul.s")
# The end statements' entry points.
ENTRIES = ("leanvm_prover_prove", "leanvm_prover_execute")
DUMP_TABLES = os.path.join(FORMAL, "Proofs", "lean_prover_asm", "cli", "DumpTables.lean")
OUT_DIR = os.path.join(FORMAL, "Bridge", "ProverAsm", "StatementX64")
FUNCTIONS = os.path.join(OUT_DIR, "Functions.lean")
RODATA = os.path.join(OUT_DIR, "Rodata.lean")
PLACEMENT = os.path.join(FORMAL, "Proofs", "lean_prover_asm", "ProverAsm", "Placement.lean")
# The elaborator's default `maxRecDepth` reads an index of a list literal up to about 90 entries deep.
MAX_DIR = 90

# The unlisted labels' readers, for the report (`report_unlisted`).
UNLISTED: dict[str, list[str]] = {}

_spec = importlib.util.spec_from_file_location("rodata_closure", os.path.join(HERE, "rodata-closure.py"))
rc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rc)


def read_names():
    """The ingested functions by directory, sorted by directory, in `prover-names.txt`'s order within one:
    [(dir, [(symbol, short), ...])]."""
    dirs = {}
    with open(NAMES) as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            sym, short, d, ingested = line.split()
            if ingested == "1":
                dirs.setdefault(d, []).append((sym, short))
    for d, fns in dirs.items():
        if len(fns) > MAX_DIR:
            sys.exit(f"placement.py: directory {d} has {len(fns)} functions, above {MAX_DIR}: split its list")
    return sorted(dirs.items())


def list_name(d):
    return d[0].lower() + d[1:] + "Fns"


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def functions_lean(dirs):
    total = sum(len(fns) for _, fns in dirs)
    imports = "".join(f"public import Bridge.ProverX64V3Clmul.Code.{d}.{s}\n" for d, fns in dirs for _, s in fns)
    lists = []
    for d, fns in dirs:
        rows = ",\n".join(f"    (ProverX64V3Clmul.{d}.{s}.entryLabel, ProverX64V3Clmul.{d}.{s}.code)" for _, s in fns)
        lists.append(f"/-- The ingested functions of `{d}`. -/\ndef {list_name(d)} : List (String × Program) := [\n"
                     f"{rows} ]\n")
    dir_list = ", ".join(list_name(d) for d, _ in dirs)
    return f"""module

public import Bridge.Elf.X64.Basic
{imports}
/-!
# The functions of the x86-64 prover pin

Written by `rustc_prover/ingest/placement.py`. `proverFunctions`: the {total} ingested functions of the pinned prover
(`rustc_prover/ingest/prover-names.txt`), each as its entry label and its ingested code
(`ProverX64V3Clmul.<Dir>.<Fn>.code`, from the assembly `rustc_prover/build.sh` writes), one list per code directory
(`proverDirs`). `AllPlaced`: each of them is placed somewhere in the host's program (`Placed`: its code at an index,
each of its labels resolving there).
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64

{chr(10).join(lists)}
/-- The ingested functions, by code directory. -/
def proverDirs : List (List (String × Program)) := [{dir_list}]

/-- The ingested functions of the pinned prover. -/
def proverFunctions : List (String × Program) := proverDirs.flatten

/-- Every function of `proverFunctions` is placed in the host's program. -/
def AllPlaced [Host] : Prop :=
  ∀ f ∈ proverFunctions, ∃ k, Placed f.2 k

end ProverAsm.Statement.X64
"""


def dump_names():
    """`DumpTables.lean`'s lists: name -> Lean name, and its imports."""
    with open(DUMP_TABLES) as f:
        text = f.read()
    names = dict(re.findall(r'^\s*dump "(\w+)" ([\w.]+)$', text, re.M))
    imports = re.findall(r"^import (Bridge\.ProverAsm\.Statement\.[\w.]+)$", text, re.M)
    return names, imports


def data_targets(path):
    """Each data label of the assembly with the symbols its words name (`.quad SYM`, `.long SYM-…`): a vtable's
    functions."""
    out, label, in_data = {}, None, False
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            if line.startswith("\t.section"):
                sec = line.split("\t")[2].split(",")[0].strip('"')
                in_data = not sec.startswith(".text")
                label = None
            elif line.startswith("\t.text"):
                in_data, label = False, None
            elif in_data and line[:1] not in ("\t", "#", "\n") and line.rstrip().endswith(":"):
                label = line.rstrip()[:-1]
            elif in_data and label and line.startswith(("\t.quad\t", "\t.long\t")):
                m = re.match(r"[A-Za-z_.$][\w.$]*", line.split("\t")[2])
                if m and not m.group(0).startswith(".L"):
                    out.setdefault(label, []).append(m.group(0))
    return out


def reached(asm, ingested):
    """The ingested functions the end statements reach: the closure of `leanvm_prover_prove` and
    `leanvm_prover_execute` over direct calls, taken addresses and the functions the data they read names (vtables),
    within the ingested code."""
    targets = data_targets(ASM)
    seen = {e for e in ENTRIES if e in ingested}
    todo = list(seen)
    while todo:
        f = todo.pop()
        via_data = [g for lab in asm.reads.get(f, {}) for g in targets.get(lab, [])]
        for g in list(asm.calls.get(f, {})) + list(asm.fnptrs.get(f, {})) + via_data:
            if g in ingested and g not in seen:
                seen.add(g)
                todo.append(g)
    return seen


def extern_labels(dirs, cfg, lean, asm, tables):
    """The labels the ingested code names outside itself and `tables`, by class; the readers of each unlisted label;
    and the errors."""
    ingested = {sym for _, fns in dirs for sym, _ in fns}
    unstated = {lab for g in cfg.get("unstated", []) for lab in g["labels"]}
    vtables = {lean.consts[n] for c in cfg["contracts"] for n in c.get("labels", [])}
    panics = lean.stop_entries()
    with open(CALLEES) as f:
        callees = {line.split()[0] for line in f if line.strip() and not line.startswith("#")}
    out = {"callee": set(), "function": set(), "vtable": set(), "unstated": set(), "panic": set(), "unlisted": set()}
    bad = []
    readers = {}
    for sym in sorted(ingested):
        if sym not in asm.reads:
            bad.append(f"{sym}: not a function of the assembly")
            continue
        for g in asm.calls.get(sym, {}):
            if g not in ingested:
                (out["callee"] if g in callees else out["function"]).add(g)
        for g in asm.fnptrs.get(sym, {}):
            if g not in ingested:
                out["function"].add(g)
        for lab, (kinds, _, _, _) in asm.reads[sym].items():
            if lab in tables:
                continue
            if lab in vtables:
                out["vtable"].add(lab)
            elif lab in unstated:
                out["unstated"].add(lab)
            elif kinds == {"lea"} and asm.panic_operand(lab, [sym], panics):
                out["panic"].add(lab)
            else:
                out["unlisted"].add(lab)
                readers.setdefault(lab, []).append(sym)
    out["function"] -= out["callee"]
    return out, readers, bad


def rodata_lean(cfg, lean, asm, dirs):
    names, imports = dump_names()
    lists = sorted({t for c in cfg["contracts"] for t in c["tables"]} |
                   ({"keccakFTables"} if any(c.get("rcat") for c in cfg["contracts"]) else set()))
    missing = [t for t in lists if t not in names]
    if missing:
        sys.exit(f"placement.py: lists of {CONTRACTS} not in DumpTables.lean: {', '.join(missing)}")
    tables = set()
    for t in lists:
        tables |= lean.labels(t)
    consts = cfg.get("constants", [])
    bad_consts = check_constants(consts, tables, asm, dirs)
    if bad_consts:
        sys.exit("placement.py: `constants` of rodata-contracts.json:\n  " + "\n  ".join(bad_consts))
    tables |= {c["label"] for c in consts}
    ext, readers, bad = extern_labels(dirs, cfg, lean, asm, tables)
    if bad:
        sys.exit("placement.py: " + "\n  ".join(bad))
    UNLISTED.update(readers)
    notes = {"callee": "the callees of `callees.txt`",
             "function": "functions the ingested code calls or takes the address of and does not ingest",
             "vtable": "the vtables the contracts state (`labels`), relocated data",
             "unstated": "`rodata-contracts.json`'s `unstated` labels",
             "panic": "labels only a panic reads (`rodata-closure.py`'s `panic_operand`)",
             "unlisted": "labels the ingested code reads that no contract states yet: not checked against the binary"}
    groups = []
    for k in ("callee", "function", "vtable", "unstated", "panic", "unlisted"):
        rows = ",\n".join(f"    {lean_str(lab)}" for lab in sorted(ext[k]))
        groups.append(f"/-- {notes[k][0].upper() + notes[k][1:]}. -/\ndef extern{k.capitalize()} : List Label := [\n"
                      f"{rows} ]\n")
    imp = "".join(f"public import {m}\n" for m in imports)
    flat = ",\n    ".join([names[t] for t in lists] + ["proverConstants"])
    const_rows = ",\n".join(f"    ({lean_str(c['label'])}, [{', '.join(str(b) for b in bytes.fromhex(c['bytes']))}])"
                            for c in consts)
    total = sum(len(v) for v in ext.values())
    return f"""module

public import Bridge.Elf.X64.Basic
{imp}
/-!
# The read-only data and the external labels of the x86-64 prover pin

Written by `rustc_prover/ingest/placement.py` from `rustc_prover/ingest/rodata-contracts.json`. `proverRodata`: the
tables of the lists the contracts state, each label once. `proverExtern`: the {total} labels the ingested code names
outside itself and `proverRodata`, which the linked-ELF check (`proverX64ElfSpec`'s `allowExt`) does not resolve.
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Statement

/-- The read-only constants `rodata-contracts.json` states by their bytes (`constants`), each read by an ingested
function, its bytes the assembly's. -/
def proverConstants : List (Label × List UInt8) := [
{const_rows} ]

/-- The read-only tables the contracts state, and `proverConstants`. -/
def proverRodata : List (Label × List UInt8) := List.eraseDups (List.flatten [
    {flat} ])

{chr(10).join(groups)}
/-- The labels the ingested code names outside itself and `proverRodata`. -/
def proverExtern : List Label :=
  List.flatten [externCallee, externFunction, externVtable, externUnstated, externPanic, externUnlisted]

end ProverAsm.Statement.X64
"""


def report_unlisted(asm, dirs):
    """Each unlisted label with the functions that read it, `*` before a label one of whose readers the end
    statements reach: those labels must be stated (`rodata-contracts.json`) before the end theorem."""
    reach = reached(asm, {sym for _, fns in dirs for sym, _ in fns})
    lines = []
    for lab in sorted(UNLISTED, key=lambda l: (not any(f in reach for f in UNLISTED[l]), l)):
        fs = sorted(UNLISTED[lab])
        mark = "*" if any(f in reach for f in fs) else " "
        lines.append(f"{mark} {lab}\t" + " ".join(("*" if f in reach else "") + f for f in fs))
    n = sum(1 for l in lines if l[0] == "*")
    print(f"placement.py: {len(UNLISTED)} unlisted labels (externUnlisted), {n} read by a function the end statements "
          f"reach (marked *); {len(reach)} of the ingested functions reached", file=sys.stderr)
    return "\n".join(lines)


def check_constants(consts, tables, asm, dirs):
    """The errors of `rodata-contracts.json`'s `constants`: each label once, in no table list, read by an ingested
    function, its data in the assembly not relocated and equal to its `bytes`."""
    ingested = {sym for _, fns in dirs for sym, _ in fns}
    bad, seen = [], set()
    for c in consts:
        lab = c["label"]
        if lab in seen:
            bad.append(f"{lab}: twice")
        seen.add(lab)
        if lab in tables:
            bad.append(f"{lab}: also in a table list")
        if not any(lab in asm.reads.get(f, {}) for f in ingested):
            bad.append(f"{lab}: no ingested function reads it")
        d = asm.data.get(lab)
        if d is None or d["unknown"]:
            bad.append(f"{lab}: no data, or relocated data, under the label in the assembly")
        elif bytes(d["bytes"]) != bytes.fromhex(c["bytes"]):
            bad.append(f"{lab}: bytes {c['bytes'][:64]}…, the assembly's {bytes(d['bytes']).hex()[:64]}…")
    return bad


def state_constants(labels, cfg, asm, dirs):
    """`rodata-contracts.json`'s `constants` with an entry for each of `labels`: its bytes from the assembly and the
    ingested functions that read it."""
    fns = {sym: short for _, fs in dirs for sym, short in fs}
    have = {c["label"] for c in cfg.get("constants", [])}
    relocated = []
    for lab in labels:
        if lab in have:
            continue
        d = asm.data.get(lab)
        if d is None:
            sys.exit(f"placement.py: {lab}: no data under the label in the assembly")
        if d["unknown"]:
            relocated.append(lab)
            continue
        readers = sorted(fns[f] for f in fns if lab in asm.reads.get(f, {}))
        cfg.setdefault("constants", []).append({"label": lab, "bytes": bytes(d["bytes"]).hex(), "readers": readers})
    cfg["constants"].sort(key=lambda c: c["label"])
    # The file is written by hand, an entry a line: only the `constants` block, last in it, is rewritten.
    block = '  "constants": [\n' + ",\n".join(f"    {json.dumps(c)}" for c in cfg["constants"]) + "\n  ]\n"
    with open(CONTRACTS) as f:
        text = f.read()
    i = text.find('  "constants": [\n')
    if i < 0:
        j = text.rstrip().rfind("}")
        text = text[:j].rstrip() + ",\n" + block + "}\n"
    else:
        text = text[:i] + block + "}\n"
    with open(CONTRACTS, "w") as f:
        f.write(text)
    if json.loads(text) != cfg:
        sys.exit("placement.py: internal: the rewritten rodata-contracts.json differs from its entries")
    if relocated:
        print(f"placement.py: {len(relocated)} labels hold relocated data, not stated as constants (a relocated "
              "table's, the ELF bridge's relro section): " + " ".join(relocated), file=sys.stderr)


def mem_term(j):
    """The proof that the `j`th list of `proverDirs` is in it."""
    t = "List.Mem.head _"
    for _ in range(j):
        t = f"List.Mem.tail _ ({t})"
    return t


def placement_lean(dirs):
    sections = []
    for j, (d, fns) in enumerate(dirs):
        rows = "\n".join(
            f"theorem placed_of_{s} : ∃ k, Placed ProverX64V3Clmul.{d}.{s}.code k :=\n"
            f"  placed_of_mem hP (d := {list_name(d)}) ({mem_term(j)}) (i := {i}) (by decide)"
            for i, (_, s) in enumerate(fns))
        sections.append(f"namespace {d}\n\n{rows}\n\nend {d}\n")
    return f"""module

public import Bridge.ProverAsm.StatementX64.Functions

/-!
# Every function of the prover pin placed

Written by `rustc_prover/ingest/placement.py`. For each ingested function `F` of code directory `Dir`,
`Dir.placed_of_F`: from `AllPlaced`, `ProverX64V3Clmul.Dir.F.code` is `Placed` somewhere in the host's program
(`placed_of_mem`: the `i`th function of a list of `proverDirs`).
-/

namespace ProverAsm.Placement

open NativeRustcX64 ProverAsm.Statement.X64

public section

variable [Host] (hP : AllPlaced)
include hP

/-- The `i`th function of a list of `proverDirs` is placed. -/
theorem placed_of_mem {{d : List (String × Program)}} (hd : d ∈ proverDirs) {{i : Nat}} (hi : i < d.length) :
    ∃ k, Placed d[i].2 k :=
  hP _ (List.mem_flatten.2 ⟨d, hd, List.getElem_mem hi⟩)

{chr(10).join(sections)}
end

end ProverAsm.Placement
"""


def main():
    args = sys.argv[1:]
    report, state = None, None
    if args[:1] == ["--report"] and len(args) >= 2:
        report, args = args[1], args[2:]
    if args[:1] == ["--state"] and len(args) >= 2:
        state, args = args[1], args[2:]
    check = args == ["--check"]
    if args not in ([], ["--check"]):
        sys.exit("usage: placement.py [--report FILE] [--state LABELS_FILE] [--check]")
    if not os.path.exists(ASM):
        sys.exit(f"placement.py: no pinned assembly at {ASM} (run ../build.sh)")
    dirs = read_names()
    with open(CONTRACTS) as f:
        cfg = json.load(f)
    roots = sorted({r for c in cfg["contracts"] for r in c.get("lean", [])})
    lean = rc.Lean(rc.DEFAULT_LEAN, [os.path.join(HERE, r) for r in roots])
    asm = rc.Asm(ASM)
    if state:
        with open(state) as f:
            state_constants([l.split()[0] for l in f if l.strip()], cfg, asm, dirs)
    stale = []
    for path, text in ((FUNCTIONS, functions_lean(dirs)), (RODATA, rodata_lean(cfg, lean, asm, dirs)),
                       (PLACEMENT, placement_lean(dirs))):
        old = open(path).read() if os.path.exists(path) else None
        if old == text:
            continue
        if check:
            stale.append(os.path.relpath(path, FORMAL))
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w") as f:
                f.write(text)
    text = report_unlisted(asm, dirs)
    if report:
        with open(report, "w") as f:
            f.write(text + "\n")
    reached_unlisted = [l for l in text.splitlines() if l.startswith("*")]
    if check and reached_unlisted:
        stale.append(f"{len(reached_unlisted)} labels a reached function reads have no `constants` entry (or relocated "
                     "table) in rodata-contracts.json: " + " ".join(l.split()[1] for l in reached_unlisted[:20])
                     + (" …" if len(reached_unlisted) > 20 else ""))
    if stale:
        sys.exit("placement.py --check: " + "\n  ".join(stale) + "\n(run rustc_prover/ingest/placement.py)")


if __name__ == "__main__":
    main()
