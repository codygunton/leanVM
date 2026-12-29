#!/usr/bin/env python3
"""The placement of the prover pin's ingested functions, and what its linked-ELF check reads.

Usage: placement.py [--report FILE] [--state LABELS_FILE] [--check]

Reads `prover-names.txt` (`wrappers.sh`), `rodata-contracts.json`, `callees.txt` and the pinned assembly
(`../build.sh` writes it), and writes, from `formal/`, the files below. A function whose row has a fifth column (a cut
label: `ingest_x64_prover_cut`) is ingested up to that label: its code is the ingested prefix, and the closures below
(its calls, taken addresses, reads, statics and jump tables) read only the prefix's instructions (`prefix_asm`).

- `Bridge/ProverAsm/StatementX64/Functions.lean`: one list per code directory (`busFns`, ...), each function as its
  entry label and its ingested code, their list `proverDirs`, `proverFunctions` their concatenation, and `AllPlaced`,
  every one of them placed in the host's program;
- `Bridge/ProverAsm/StatementX64/Rodata.lean`: `proverRodata`, the read-only tables of the lists
  `rodata-contracts.json` names (their Lean names from `Proofs/lean_prover_asm/cli/DumpTables.lean`); `proverRelro`,
  the relocated read-only tables (the ELF bridge's `relroSecs`): the vtables the contracts state (`labels`) and the
  config's `relocated` labels, each as its bytes and the 8-byte words the loader fills with a symbol's address, from
  the assembly; and `proverExtern`, the labels the ingested code and those tables name outside the ingested code and
  the tables: the callees of `callees.txt`, the functions whose address it takes and does not ingest, the config's
  `unstated` labels, the labels only a panic reads (`rodata-closure.py`'s `panic_operand`), the symbols a word of
  `proverRelro` names (`externRelro`), and the other labels an ingested function reads (`externUnlisted`: no
  contract states them yet);
- `Proofs/lean_prover_asm/ProverAsm/Placement.lean`: `ProverAsm.Placement.<Dir>.placed_of_<Short>`, from `AllPlaced`,
  for every function.

A directory's list has at most 90 entries, so that the elaborator reads an entry by index within its default recursion
depth (one list of all 653 functions exceeds it). With `--check`, it fails when a written file is stale, and when a
function the end statements reach reads a label that no table, `constants` entry, `unstated` group or panic covers. It prints the
count of unlisted labels and of those a function the end statements reach reads (`reached`: the closure of the entry
points over calls and taken addresses), and with `--report FILE` writes each with its readers, `*` marking the reached:
those must be stated in `rodata-contracts.json` before the end theorem. `--state LABELS_FILE` adds to its `constants` an
entry for each label of the file (one per line): the label, its bytes from the assembly and the ingested functions that
read it, or for a label whose data is relocated, adds it to `relocated`. A `constants` entry is a table of
`proverRodata` (`proverConstants`), and the generator fails when its bytes are not the assembly's, its data is
relocated, no ingested function reads it, or a table list also holds it. It fails when a table of `proverRelro` is not
relocated data of the assembly, holds a directive other than bytes and 8-byte words of a symbol, or no ingested
function reads it (the linked-ELF check finds a table by a RIP-relative reference to it). Every relative jump table
of an ingested function (`.LJTI<n>_<m>`) is a table of `proverRelro`, its words `.rel32` of its blocks' labels as the
ingestion names them; the generator fails when an ingested function reads one it cannot state so.

It also fails when a `.weak` name of the assembly is neither in `proverWeakSyms` (`BinaryX64.lean`) nor in the config's
`weak` with a reason that holds (`check_weak`).
"""

import importlib.util
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAL = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
NAMES = os.path.join(HERE, "prover-names.txt")
CONTRACTS = os.path.join(HERE, "rodata-contracts.json")
CALLEES = os.path.join(HERE, "callees.txt")
ASM = os.path.join(HERE, "..", "shim", "asm", "prover-x86v3clmul.s")
# The end statements' entry points.
ENTRIES = ("leanvm_prover_prove", "leanvm_prover_execute")
DUMP_TABLES = os.path.join(FORMAL, "Proofs", "lean_prover_asm", "cli", "DumpTables.lean")
# The table lists the proofs state outside the statement: `Bridge` cannot import them, so `constants` states their labels.
DUMP_PROOF_TABLES = os.path.join(FORMAL, "Proofs", "lean_prover_asm", "cli", "DumpProofTables.lean")
OUT_DIR = os.path.join(FORMAL, "Bridge", "ProverAsm", "StatementX64")
FUNCTIONS = os.path.join(OUT_DIR, "Functions.lean")
RODATA = os.path.join(OUT_DIR, "Rodata.lean")
BINARY = os.path.join(OUT_DIR, "BinaryX64.lean")
PLACEMENT = os.path.join(FORMAL, "Proofs", "lean_prover_asm", "ProverAsm", "Placement.lean")
# The elaborator's default `maxRecDepth` reads an index of a list literal up to about 90 entries deep.
MAX_DIR = 90

# The unlisted labels' readers, for the report (`report_unlisted`).
UNLISTED: dict[str, list[str]] = {}

# Ingested functions `proverFunctions` does not place: `AllPlaced`, a premise of the end statements, grows with each,
# so an entry leaves this set only with the statement change reviewed. The ingested code calls them as external
# (`externCallee`), and a constant they read is stated all the same. Every run reports them.
UNPLACED: frozenset[str] = frozenset()
# The functions ingested up to a label (`prover-names.txt`'s fifth column): symbol -> the cut label.
CUTS: dict[str, str] = {}

_spec = importlib.util.spec_from_file_location("rodata_closure", os.path.join(HERE, "rodata-closure.py"))
rc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rc)
# `faithful.sh`'s slicer: a function's text and a cut function's ingested prefix (`function_extent`), one notion for
# both checks.
_spec = importlib.util.spec_from_file_location("split", os.path.join(HERE, "split.py"))
split = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(split)


def read_names():
    """The ingested functions by directory, sorted by directory, in `prover-names.txt`'s order within one:
    [(dir, [(symbol, short), ...])]. A row's fifth column, the label a cut function's ingested prefix ends at
    (`ingest_x64_prover_cut`), goes to `CUTS`."""
    dirs = {}
    with open(NAMES) as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            cols = line.split()
            if len(cols) not in (4, 5):
                sys.exit(f"placement.py: prover-names.txt: `{line.strip()[:80]}` has {len(cols)} columns, not 4 or 5")
            sym, short, d, ingested = cols[:4]
            if ingested == "1":
                dirs.setdefault(d, []).append((sym, short))
                if len(cols) == 5:
                    CUTS[sym] = cols[4]
    for d, fns in dirs.items():
        if len(fns) > MAX_DIR:
            sys.exit(f"placement.py: directory {d} has {len(fns)} functions, above {MAX_DIR}: split its list")
    return sorted(dirs.items())


def placed(dirs):
    """The functions of `dirs` that `proverFunctions` places: all but `UNPLACED`, each of which must be ingested."""
    ingested = {sym for _, fns in dirs for sym, _ in fns}
    if UNPLACED - ingested:
        sys.exit("placement.py: `UNPLACED` names functions `prover-names.txt` does not ingest: "
                 + " ".join(sorted(UNPLACED - ingested)))
    out = [(d, [(sym, short) for sym, short in fns if sym not in UNPLACED]) for d, fns in dirs]
    return [(d, fns) for d, fns in out if fns]


def prefix_lines(lines, cuts):
    """`lines` (the assembly's) with each function of `cuts` ending at its cut label: the lines after the label up to
    the function's `.Lfunc_end<n>:` dropped (`split.function_extent`, `faithful.sh`'s slicer), so that its
    instructions, labels and reads are those of the ingested prefix. Fails closed on a malformed function
    (`split.ExtentError`)."""
    starts = split.function_starts(lines)
    drops = []
    for sym, lab in cuts.items():
        _, full = split.function_extent(lines, starts, sym)
        _, cut_end = split.function_extent(lines, starts, sym, lab)
        drops.append((cut_end, full))
    out, k = [], 0
    for a, b in sorted(drops):
        out.extend(lines[k:a])
        k = b
    out.extend(lines[k:])
    return out


def prefix_asm(path, cuts):
    """The assembly at `path` cut by `prefix_lines`, written to a temporary file whose path is returned."""
    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
    try:
        out = prefix_lines(lines, cuts)
    except split.ExtentError as e:
        sys.exit(f"placement.py: {e}")
    fd, tmp = tempfile.mkstemp(prefix="placement-prefix-", suffix=".s")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write("\n".join(out))
    return tmp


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
    """`DumpTables.lean`'s lists: name -> Lean name, and its imports; and the names of `DumpProofTables.lean`'s."""
    def read(path):
        with open(path) as f:
            text = f.read()
        return text, dict(re.findall(r'^\s*dump "(\w+)" ([\w.]+)$', text, re.M))
    text, names = read(DUMP_TABLES)
    imports = re.findall(r"^import (Bridge\.ProverAsm\.Statement\.[\w.]+)$", text, re.M)
    return names, imports, set(read(DUMP_PROOF_TABLES)[1])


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


def relro_items(path, labels):
    """Each label of `labels` with its data in the assembly as `RelroItem`s: ("bytes", bytes) for a run of `.ascii`,
    `.asciz`, `.zero`, `.byte` and numeric words, ("sym", symbol) for a `.quad SYMBOL`, ("rel32", symbol) for a
    `.long SYMBOL-LABEL`; with its `.size` and its section."""
    out, label, section = {}, None, ""
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            if line[0] != "\t":
                if line.endswith(":") and not line.startswith("#"):
                    label = line[:-1] if line[:-1] in labels else None
                    if label is not None:
                        out[label] = ([], None, section)
                continue
            op, _, arg = line[1:].partition("\t")
            if op == ".section":
                section = arg.split(",")[0].strip('"')
            elif op in (".text", ".data", ".bss"):
                section = op
            if label is None:
                continue
            items, size, _ = out[label]
            if op in (".section", ".text", ".data", ".bss"):
                label = None
            elif op in (".type", ".p2align", ".balign", ".align"):
                continue
            elif op in (".file", ".loc", ".cfi_endproc", ".Lfunc_end"):
                label = None
            elif op == ".size":
                sym, _, sz = arg.partition(",")
                if sym.strip() == label:
                    out[label] = (items, int(sz), out[label][2])
                label = None
            else:
                bs = None
                if op in (".ascii", ".asciz", ".string"):
                    s = bytes(arg.strip()[1:-1], "utf-8").decode("unicode_escape").encode("latin-1")
                    bs = s + (b"\0" if op != ".ascii" else b"")
                elif op == ".zero":
                    cnt, _, val = arg.partition(",")
                    bs = bytes([int(val, 0) & 0xFF if val else 0] * int(cnt))
                elif op == ".byte":
                    bs = bytes(int(v, 0) & 0xFF for v in arg.split(","))
                elif op == ".quad" and re.fullmatch(r"[A-Za-z_.$][\w.$]*", arg.strip()):
                    items.append(("sym", arg.strip()))
                elif op == ".long" and re.fullmatch(r"[A-Za-z_.$][\w.$]*-" + re.escape(label), arg.strip()):
                    items.append(("rel32", arg.strip().rsplit("-", 1)[0]))
                elif op in (".long", ".quad") and re.fullmatch(r"-?(0x[0-9a-fA-F]+|\d+)", arg.strip()):
                    w = 4 if op == ".long" else 8
                    bs = (int(arg.strip(), 0) & ((1 << 8 * w) - 1)).to_bytes(w, "little")
                else:
                    sys.exit(f"placement.py: {label}: `{op} {arg[:60]}` is neither bytes, an 8-byte word of a symbol nor a 4-byte "
                             "word of a symbol minus the table")
                if bs is not None:
                    if items and items[-1][0] == "bytes":
                        items[-1] = ("bytes", items[-1][1] + bs)
                    else:
                        items.append(("bytes", bs))
    return out


def jump_tables(dirs, asm):
    """Each relative jump table (`.LJTI<n>_<m>`) of an ingested function, with its words' targets under the names the
    ingestion gives them (`.LBB<n>_<b>` to `.L<prefix>_<b>`, the wrapper's fourth string); of a cut function, only
    the tables its ingested prefix reads."""
    prefix = {}
    code = os.path.join(FORMAL, "Bridge", "ProverX64V3Clmul", "Code")
    for root, _, files in os.walk(code):
        for name in files:
            with open(os.path.join(root, name)) as f:
                for m in re.finditer(r'^ingest_x64_prover "[^"]*" "([^"]+)" "[^"]+" "([^"]+)"', f.read(), re.M):
                    prefix[m.group(1)] = m.group(2)
    ingested = {sym for _, fns in dirs for sym, _ in fns}
    index, fn, tables = {}, None, {}
    with open(ASM, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.rstrip("\n")
            if line and line[0] not in "\t.#" and line.endswith(":"):
                fn = line[:-1]
            m = re.match(r"\.Lfunc_begin(\d+):$", line)
            if m and fn:
                index[m.group(1)] = fn
            if re.match(r"\.LJTI\d+_\d+:$", line):
                tables[line[:-1]] = []
    items = relro_items(ASM, set(tables))
    out = []
    for lab in sorted(tables):
        n = lab[len(".LJTI"):].split("_")[0]
        sym = index.get(n)
        if sym not in ingested or (sym in CUTS and not any(lab in arg for _, arg in asm.code.get(sym, []))):
            continue
        its, size, _ = items[lab]
        if size is not None or any(k != "rel32" or not v.startswith(f".LBB{n}_") for k, v in its) or not its:
            sys.exit(f"placement.py: {lab}: not a relative jump table of {sym}'s blocks")
        out.append((lab, [("rel32", f".L{prefix[sym]}_{v[len(f'.LBB{n}_'):]}") for _, v in its]))
    return out


def statics(cfg, asm, dirs):
    """`proverData`: each writable static (`.data`, `.bss`; not thread-local) an ingested function names by a
    RIP-relative operand, and each of the config's `statics` (a contract names it, its reader is not ingested), sorted,
    with its items from the assembly (`.bss` zeros as bytes)."""
    ingested = {sym for _, fns in dirs for sym, _ in fns}
    writable, section = set(), ""
    with open(ASM, encoding="utf-8", errors="replace") as f:
        for line in f:
            if line.startswith("\t.section\t"):
                section = line.split("\t")[2].split(",")[0].strip('"')
            elif line.startswith(("\t.text", "\t.data", "\t.bss")):
                section = line.strip()
            elif line[:1] not in ("\t", "#", "\n", ".") and line.rstrip().endswith(":"):
                if re.match(r"\.(data|bss)\.", section) and not section.startswith(".data.rel.ro"):
                    writable.add(line.rstrip()[:-1])
    named = set()
    for fn in ingested:
        for _, arg in asm.code.get(fn, []):
            for m in re.finditer(r"([A-Za-z_.$][\w.$]*)(?:[+-]\d+)?\(%rip\)", arg):
                if m.group(1) in writable:
                    named.add(m.group(1))
    for c in cfg.get("statics", []):
        if c["label"] not in writable:
            sys.exit(f"placement.py: {c['label']} (`statics`): no writable static of the assembly")
        if c["label"] in named:
            sys.exit(f"placement.py: {c['label']} (`statics`): an ingested function names it; remove the entry")
    named |= {c["label"] for c in cfg.get("statics", [])}
    items = relro_items(ASM, named)
    out = []
    for lab in sorted(named):
        its, size, _ = items[lab]
        if size != sum({"sym": 8, "rel32": 4}.get(k) or len(v) for k, v in its):
            sys.exit(f"placement.py: static {lab}: its items do not add up to its `.size` {size}")
        out.append((lab, its))
    return out


def relro_tables(cfg, lean, asm, dirs):
    """`proverRelro`: the vtables the contracts state (`labels`, those in `.data.rel.ro`) and the config's `relocated`
    labels, sorted, each with its items from the assembly. The contracts' other labels are writable data, which the
    linked-ELF check leaves external (`proverExtern`)."""
    ingested = {sym for _, fns in dirs for sym, _ in fns}
    stated = {lean.consts[n] for c in cfg["contracts"] for n in c.get("labels", [])}
    labels = stated | set(cfg.get("relocated", []))
    items = relro_items(ASM, labels)
    writable = {lab for lab in stated if lab in items and not items[lab][2].startswith((".data.rel.ro", ".rodata"))}
    labels -= writable
    bad = []
    for lab in sorted(labels):
        d = asm.data.get(lab)
        if lab not in items or d is None:
            bad.append(f"{lab}: no data under the label in the assembly")
            continue
        if not d["unknown"]:
            bad.append(f"{lab}: not relocated data (state it in `constants`)")
        its, size, _ = items[lab]
        if size != sum({"sym": 8, "rel32": 4}.get(k) or len(v) for k, v in its):
            bad.append(f"{lab}: its items do not add up to its `.size` {size}")
        if not any(lab in asm.reads.get(f, {}) for f in ingested):
            bad.append(f"{lab}: no ingested function reads it")
    if bad:
        sys.exit("placement.py: relocated tables:\n  " + "\n  ".join(bad))
    jts = jump_tables(dirs, asm)
    have = {lab for lab, _ in jts}
    read = {m for f in ingested for _, arg in asm.code.get(f, []) for m in re.findall(r"\.LJTI\d+_\d+", arg)}
    if read - have:
        sys.exit("placement.py: jump tables an ingested function reads and no relocated table states: "
                 + " ".join(sorted(read - have)))
    return sorted([(lab, items[lab][0]) for lab in labels] + jts)


def static_targets(asm, tables, relro, data, bound):
    """`proverStaticTargets`: the relocated tables that a word of `proverData`, of `proverRelro` or of another of them
    names, by an assembler local, and those of `bound` (`bound_locals`), but none in `tables`, sorted, each with its items
    from the assembly."""
    def named(rows):
        return {v for _, its in rows for k, v in its if k == "sym" and v.startswith(".L")
                and v in asm.data and asm.data[v]["unknown"]}
    out, todo = {}, (named(relro + data) | {lab for lab in bound if asm.data[lab]["unknown"]}) - tables
    while todo:
        items = relro_items(ASM, todo)
        for lab in todo:
            if lab not in items or not items[lab][2].startswith(".data.rel.ro"):
                sys.exit(f"placement.py: {lab}: a checked table names it, and it is not a relocated read-only table")
            its, size, _ = items[lab]
            if size != sum({"sym": 8, "rel32": 4}.get(k) or len(v) for k, v in its):
                sys.exit(f"placement.py: {lab}: its items do not add up to its `.size` {size}")
            out[lab] = its
        todo = named([(lab, out[lab]) for lab in todo]) - tables - out.keys()
    return sorted(out.items())


def bound_locals(dirs, cfg, lean, asm, tables, relro, data):
    """The assembler locals that the ingested code names and no contract states: `rodata-contracts.json`'s `unstated` and
    those only a panic reads. `.symtab` has none of them, so the check of the linked file must place them itself, or it
    compares no `lea` of one with anything. A label of no known class stays out: it is unlisted."""
    ext, _, bad = extern_labels(dirs, cfg, lean, asm, tables, relro, data)
    if bad:
        sys.exit("placement.py: " + "\n  ".join(bad))
    bound = {lab for lab in ext["unstated"] | ext["panic"] if lab.startswith(".L")}
    for lab in sorted(bound):
        if lab not in asm.data:
            sys.exit(f"placement.py: {lab}: the ingested code names it, and the assembly has no data under it")
    return bound


# The entries of one definition of a generated table: the elaborator's default `maxRecDepth` reads a longer list
# literal of nested literals too deep.
CHUNK = 32


def chunked(name, typ, doc, rows):
    """The definition `name`, `List.flatten` of the definitions `name<k>`, each a list literal of at most `CHUNK` of
    `rows`."""
    chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)] or [[]]
    parts = "".join(f"/-- Entries {k * CHUNK} to {k * CHUNK + len(c) - 1} of `{name}`. -/\ndef {name}{k} : {typ} := [\n"
                    + ",\n".join(c) + " ]\n\n" for k, c in enumerate(chunks))
    return (parts + f"/-- {doc} -/\ndef {name} : {typ} :=\n  List.flatten ["
            + ", ".join(f"{name}{k}" for k in range(len(chunks))) + "]")


def bytes_row(lab, bs):
    return f"    ({lean_str(lab)}, [{', '.join(str(b) for b in bs)}])"


def relro_rows(relro):
    def item(k, v):
        return f".{k} {lean_str(v)}" if k != "bytes" else f".bytes [{', '.join(str(b) for b in v)}]"
    return [f"    ({lean_str(lab)}, [{', '.join(item(k, v) for k, v in its)}])" for lab, its in relro]


def extern_labels(dirs, cfg, lean, asm, tables, relro, data):
    """The labels the ingested code and `relro` name outside the ingested code and `tables`, by class; the readers of
    each unlisted label; and the errors."""
    ingested = {sym for _, fns in dirs for sym, _ in fns}
    unstated = {lab for g in cfg.get("unstated", []) for lab in g["labels"]}
    panics = lean.stop_entries()
    with open(CALLEES) as f:
        callees = {line.split()[0] for line in f if line.strip() and not line.startswith("#")}
    out = {"callee": set(), "function": set(), "unstated": set(), "panic": set(), "relro": set(), "unlisted": set()}
    bad = []
    readers = {}
    for sym in sorted(ingested):
        if sym not in asm.reads:
            bad.append(f"{sym}: not a function of the assembly")
            continue
        for g in asm.calls.get(sym, {}):
            if g not in ingested:
                (out["callee"] if g in callees or g in UNPLACED else out["function"]).add(g)
        for g in asm.fnptrs.get(sym, {}):
            if g not in ingested and g not in tables:
                out["function"].add(g)
        for lab, (kinds, _, _, _) in asm.reads[sym].items():
            if lab in tables:
                continue
            if lab in unstated:
                out["unstated"].add(lab)
            elif kinds == {"lea"} and asm.panic_operand(lab, [sym], panics):
                out["panic"].add(lab)
            else:
                out["unlisted"].add(lab)
                readers.setdefault(lab, []).append(sym)
    out["function"] -= out["callee"]
    named = set().union(*out.values())
    for _, its in relro + data:
        for k, v in its:
            if k == "sym" and v not in ingested and v not in tables and v not in named:
                out["relro"].add(v)
    return out, readers, bad


def rodata_lean(cfg, lean, asm, dirs, all_dirs):
    names, imports, proof_names = dump_names()
    lists = sorted({t for c in cfg["contracts"] for t in c["tables"]} |
                   ({"keccakFTables"} if any(c.get("rcat") for c in cfg["contracts"]) else set()))
    missing = [t for t in lists if t not in names and t not in proof_names]
    if missing:
        sys.exit(f"placement.py: lists of {CONTRACTS} not in DumpTables.lean or DumpProofTables.lean: "
                 + ", ".join(missing))
    proof_lists = [t for t in lists if t not in names]
    lists = [t for t in lists if t in names]
    tables = set()
    for t in lists:
        tables |= lean.labels(t)
    consts = cfg.get("constants", [])
    bad_consts = check_constants(consts, tables, asm, all_dirs)
    stated = tables | {c["label"] for c in consts}
    bad_consts += [f"{lab}: in the proofs' list {t}, and neither a table of the statement's lists nor a constant"
                   for t in proof_lists for lab in sorted(lean.labels(t) - stated)]
    if bad_consts:
        sys.exit("placement.py: `constants` of rodata-contracts.json:\n  " + "\n  ".join(bad_consts))
    tables |= {c["label"] for c in consts}
    relro = relro_tables(cfg, lean, asm, dirs)
    tables |= {lab for lab, _ in relro}
    data = statics(cfg, asm, dirs)
    tables |= {lab for lab, _ in data}
    # The data a relative word of `proverRelro` names, which the check places at the table's address plus the word; a
    # jump table's words name blocks of its function's code.
    targets = []
    for lab in sorted({v for t, its in relro if not t.startswith(".LJTI") for k, v in its if k == "rel32"} - tables):
        d = asm.data.get(lab)
        if d is None or d["unknown"]:
            sys.exit(f"placement.py: {lab}: a relative word names it, and it holds no data, or relocated data")
        targets.append((lab, bytes(d["bytes"])))
    tables |= {lab for lab, _ in targets}
    bound = bound_locals(dirs, cfg, lean, asm, tables, relro, data)
    held = static_targets(asm, tables, relro, data, bound)
    tables |= {lab for lab, _ in held}
    # The plain data that an 8-byte word of a relocated table, or the code (`bound`), names by an assembler local.
    local = []
    for lab in sorted((bound | {v for _, its in relro + held for k, v in its if k == "sym" and v.startswith(".L")}) - tables):
        d = asm.data.get(lab)
        if d is None or d["unknown"]:
            sys.exit(f"placement.py: {lab}: a relocated table names it, and it holds no data, or relocated data")
        local.append((lab, bytes(d["bytes"])))
    tables |= {lab for lab, _ in local}
    ext, readers, bad = extern_labels(dirs, cfg, lean, asm, tables, relro + held, data)
    if bad:
        sys.exit("placement.py: " + "\n  ".join(bad))
    UNLISTED.update(readers)
    notes = {"callee": "the callees of `callees.txt`",
             "function": "functions the ingested code calls or takes the address of and does not ingest",
             "unstated": "`rodata-contracts.json`'s `unstated` labels, but the locals, which the check places (`bound_locals`)",
             "panic": "labels only a panic reads (`rodata-closure.py`'s `panic_operand`), but the locals",
             "relro": "the other symbols a word of `proverRelro`, `proverData` or `proverStaticTargets` names: functions not "
                      "ingested, and data",
             "unlisted": "labels the ingested code reads that no contract states yet: not checked against the binary"}
    groups = []
    for k in ("callee", "function", "unstated", "panic", "relro", "unlisted"):
        rows = ",\n".join(f"    {lean_str(lab)}" for lab in sorted(ext[k]))
        groups.append(f"/-- {notes[k][0].upper() + notes[k][1:]}. -/\ndef extern{k.capitalize()} : List Label := [\n"
                      f"{rows} ]\n")
    imp = "".join(f"public import {m}\n" for m in imports)
    flat = ",\n    ".join([names[t] for t in lists] + ["proverConstants", "proverRelroTargets"])
    target_def = chunked("proverRelroTargets", "List (Label × List UInt8)",
                         "The read-only data only a relative word of `proverRelro` names (`.rel32`), its bytes the "
                         "assembly's.", [bytes_row(lab, bs) for lab, bs in targets])
    const_def = chunked("proverConstants", "List (Label × List UInt8)",
                        "The read-only constants `rodata-contracts.json` states by their bytes (`constants`), each read "
                        "by an ingested function, its bytes the assembly's.",
                        [bytes_row(c["label"], bytes.fromhex(c["bytes"])) for c in consts])
    relro_def = chunked("proverRelro", "List (Label × List RelroItem)",
                        "The relocated read-only tables: the vtables the contracts state (`labels`), "
                        "`rodata-contracts.json`'s `relocated` labels and the ingested functions' jump tables, each its "
                        "bytes, the 8-byte words the loader fills with a symbol's address and the 4-byte words the linker "
                        "fills with a symbol's address minus the table's, the assembly's.", relro_rows(relro))
    data_def = chunked("proverData", "List (Label × List RelroItem)",
                       "The writable statics (`.data`, `.bss`) that the ingested code names, and `rodata-contracts.json`'s "
                       "`statics`, which a contract names and code that is not ingested reads, each the bytes it holds when "
                       "the program starts (a `.bss` static's zeros) and the words the loader fills with a symbol's "
                       "address, the assembly's.", relro_rows(data))
    local_def = chunked("proverRelroLocals", "List (Label × List UInt8)",
                        "The read-only data that a word of a relocated table or an address in the ingested code names, by "
                        "an assembler local, which `.symtab` does not have, its bytes the assembly's: placed by the check "
                        "of the linked file (`proverX64ElfSpec`) and stated by no contract.", [bytes_row(lab, bs) for lab, bs in local])
    held_def = chunked("proverStaticTargets", "List (Label × List RelroItem)",
                       "The relocated read-only tables that a word of `proverData`, of `proverRelro` or of another of them "
                       "or an address in the ingested code names, by an assembler local, which `.symtab` does not have: "
                       "placed by the check of the linked file (`proverX64ElfSpec`) and stated by no contract, the "
                       "assembly's.", relro_rows(held))
    total = sum(len(v) for v in ext.values())
    return f"""module

public import Bridge.Elf.X64.BinaryBridge
{imp}
/-!
# The read-only data and the external labels of the x86-64 prover pin

Written by `rustc_prover/ingest/placement.py` from `rustc_prover/ingest/rodata-contracts.json` and the pinned
assembly. `proverRodata`: the tables of the lists the contracts state, each label once. `proverRelro`: the {len(relro)}
relocated tables, the vtables the contracts state and the `relocated` labels. `proverExtern`: the {total} labels the
ingested code and `proverRelro` name outside the ingested code, `proverRodata` and `proverRelro`, which the linked-ELF
check (`proverX64ElfSpec`'s `allowExt`) does not resolve.
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement

{const_def}

{target_def}

/-- The read-only tables the contracts state, `proverConstants` and `proverRelroTargets`. -/
def proverRodata : List (Label × List UInt8) := List.eraseDups (List.flatten [
    {flat} ])

{relro_def}

{data_def}

{held_def}

{local_def}

{chr(10).join(groups)}
/-- The labels the ingested code and `proverRelro` name outside the ingested code, `proverRodata` and
`proverRelro`. -/
def proverExtern : List Label :=
  List.flatten [externCallee, externFunction, externUnstated, externPanic, externRelro, externUnlisted]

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


def lean_labels(path, name):
    """The string literals of `def <name> : List Label := [...]` in the Lean file `path`."""
    with open(path) as f:
        m = re.search(rf"^def {name} : List Label :=\s*\[([^\]]*)\]", f.read(), re.M)
    if not m:
        sys.exit(f"placement.py: no `def {name} : List Label := [...]` in {path}")
    return re.findall(r'"([^"]*)"', m[1])


def check_weak(lines, missing, other, code):
    """The errors of the pin's weak names. Every `.weak` name of the assembly `lines` is in `missing` (`proverWeakSyms`,
    those the C library may lack) or in `other` (`rodata-contracts.json`'s `weak`) with a reason, never in both, and
    neither list names another. The reasons are checked: `defined`, the assembly defines the label, and it defines no
    other; `linker`, no instruction names it; `not ingested`, no ingested function (`code`: symbol -> instructions)
    names it."""
    weak, defined, used, starts = set(), set(), set(), re.compile(r"^([^\s#:]+):")
    word = re.compile(r"[A-Za-z_.$][\w.$]*")
    for line in lines:
        if line.startswith("\t.weak\t"):
            weak.add(line.split("\t")[2].strip())
        elif m := starts.match(line):
            defined.add(m[1])
    for line in lines:
        if line.startswith("\t") and not line.startswith("\t."):
            used |= weak.intersection(word.findall(line))
    ingested = {n for insns in code.values() for _, arg in insns for n in weak.intersection(word.findall(arg))}
    listed = set(missing) | set(other)
    bad = [f"{n}: a `.weak` name in neither `proverWeakSyms` nor `weak`" for n in sorted(weak - listed)]
    bad += [f"{n}: in `proverWeakSyms` and in `weak`" for n in sorted(set(missing) & set(other))]
    bad += [f"{n}: listed, but no `.weak` name of the assembly" for n in sorted(listed - weak)]
    bad += [f"{n}: in `proverWeakSyms`, but the assembly defines it" for n in sorted(set(missing) & defined)]
    for n, e in sorted(other.items()):
        ok = {"defined": n in defined, "linker": n not in defined and n not in used,
              "not ingested": n not in defined and n in used and n not in ingested}
        if e["reason"] not in ok:
            bad.append(f"{n}: unknown reason `{e['reason']}`")
        elif n in weak and not ok[e["reason"]]:
            bad.append(f"{n}: the reason `{e['reason']}` is not so")
    return bad


def state_constants(labels, cfg, asm, dirs):
    """`rodata-contracts.json`'s `constants` with an entry for each of `labels`: its bytes from the assembly and the
    ingested functions that read it."""
    fns = {sym: short for _, fs in dirs for sym, short in fs}
    have = {c["label"] for c in cfg.get("constants", [])} | set(cfg.get("relocated", []))
    for lab in labels:
        if lab in have:
            continue
        d = asm.data.get(lab)
        if d is None:
            sys.exit(f"placement.py: {lab}: no data under the label in the assembly")
        if d["unknown"]:
            cfg.setdefault("relocated", []).append(lab)
            continue
        readers = sorted(fns[f] for f in fns if lab in asm.reads.get(f, {}))
        cfg.setdefault("constants", []).append({"label": lab, "bytes": bytes(d["bytes"]).hex(), "readers": readers})
    cfg.setdefault("relocated", []).sort()
    cfg.setdefault("constants", []).sort(key=lambda c: c["label"])
    # The file is written by hand, an entry a line: only the `relocated` and `constants` blocks, one after the other, are
    # rewritten.
    block = ('  "relocated": [\n' + ",\n".join(f"    {json.dumps(l)}" for l in cfg["relocated"]) + "\n  ],\n" +
             '  "constants": [\n' + ",\n".join(f"    {json.dumps(c)}" for c in cfg["constants"]) + "\n  ]\n")
    with open(CONTRACTS) as f:
        text = f.read()
    i = min((k for k in (text.find('  "relocated": [\n'), text.find('  "constants": [\n')) if k >= 0), default=-1)
    if i < 0:
        j = text.rstrip().rfind("}")
        text = text[:j].rstrip() + ",\n" + block + "}\n"
    else:
        end = text.index("\n  ]", text.index('  "constants": [\n')) + len("\n  ]") if '  "constants": [\n' in text else -1
        rest = text[end:] if end >= 0 else "\n}\n"
        text = text[:i] + block.rstrip("\n") + rest
    with open(CONTRACTS, "w") as f:
        f.write(text)
    if json.loads(text) != cfg:
        sys.exit("placement.py: internal: the rewritten rodata-contracts.json differs from its entries")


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
    all_dirs = read_names()
    dirs = placed(all_dirs)
    if UNPLACED:
        print(f"placement.py: {len(UNPLACED)} ingested functions are not placed (UNPLACED): "
              + " ".join(short for _, fns in all_dirs for sym, short in fns if sym in UNPLACED), file=sys.stderr)
    with open(CONTRACTS) as f:
        cfg = json.load(f)
    roots = sorted({r for c in cfg["contracts"] for r in c.get("lean", [])})
    lean = rc.Lean(rc.DEFAULT_LEAN, [os.path.join(HERE, r) for r in roots])
    if CUTS:
        tmp = prefix_asm(ASM, CUTS)
        try:
            asm = rc.Asm(tmp)
        finally:
            os.remove(tmp)
    else:
        asm = rc.Asm(ASM)
    if state:
        with open(state) as f:
            state_constants([l.split()[0] for l in f if l.strip()], cfg, asm, all_dirs)
    ingested = {sym for _, fns in all_dirs for sym, _ in fns}
    with open(ASM) as f:
        bad = check_weak(f.read().split("\n"), lean_labels(BINARY, "proverWeakSyms"), cfg["weak"],
                         {s: asm.code[s] for s in ingested if s in asm.code})
    if bad:
        sys.exit("placement.py: the pin's weak names:\n  " + "\n  ".join(bad))
    stale = []
    for path, text in ((FUNCTIONS, functions_lean(dirs)), (RODATA, rodata_lean(cfg, lean, asm, dirs, all_dirs)),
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
