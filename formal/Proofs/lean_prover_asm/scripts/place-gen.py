#!/usr/bin/env python3
"""Writes the host of all functions of the pinned prover assembly, on which the premises of Prove's entry hold together.

The kernel reads each pinned function once and gives it an address on one host, with the data of Prove's image, the GOT
slots, the thread-locals' offsets and the C library of `Runtime/LibcWitness`. The script finds the numbers (the moduli
that keep the labels apart, the tables of rests) and writes the lists. It proves nothing: with a wrong number or a
missing label a check of the written modules fails.

It writes `ProverAsm/Witness/Place/`, which git ignores: run it before building `ProverAsmWitnessPlace`.

- `<Dir><k>.lean`: the functions of `prover-names.txt`, each with its own check, at most `LIMIT` directives in a module.
- `Cells.lean`: the labels of the thread-locals' offsets and of the GOT slots.
- `Rests.lean`, `Owners<k>.lean`, `Chunks<k>.lean`: the labels are different, on small numbers. `Owners<k>.lean` also
  has the check that no function has `cld` or `std`.
- `All.lean`: the host, its addresses and the contracts of the C library.
- `Lists.lean`: each function of the two lists of the statement is in the program.
- `Entry.lean`: the top module. All clauses at Prove's entry, and between two calls with two threads, hold there, and
  so do the premises of the commitment and of `transform`, whose functions are all placed.
- `Stand.lean`: the second top module. The same host with stand-ins at the labels of the pool's `drain` and of the two
  setups. The premises of the commitment and all of the runtime's contracts hold there together.

Its inputs are files of the repository, and the pinned assembly that `Bridge/rustc_prover/build.sh` writes, at the hash
of `SHA256SUMS`. The same inputs give the same bytes.

  place-gen.py           write the modules
  place-gen.py --check   write them to an empty directory, and fail unless `ProverAsm/Witness/Place/` is the same
"""

import argparse
import json
import importlib.util
import pathlib
import re
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("field_sites", HERE / "field-sites.py")
fs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fs)

FORMAL = fs.REPO / "formal"
CODE = FORMAL / "Bridge/ProverX64V3Clmul/Code"
NAMES = fs.PIN / "ingest/prover-names.txt"
LIBC = fs.PKG / "ProverAsm/Runtime/LibcWitness/Code.lean"
SIGNATURES = FORMAL / "Bridge/rustc/asm/signatures-x86_64.s"
GEN = fs.PKG / "ProverAsm/Witness/Place"
# The modules of the image's lists: those of Prove, and that of the executor's own objects (`execOnly`).
IMAGE = ["ProverAsm.Contract.Prove.ImageListsAll", "ProverX64V3Clmul.Execute.ExecOnce.ImageFrom"]
FILES = FORMAL / "Bridge/ProverAsm/StatementX64"

LIMIT = 11000          # directives in one module of functions; a longer function has a module of its own
OWNER_FILES = 6        # the modules `Owners<k>`
CHUNK_FILES = 4        # the modules `Chunks<k>`
CHUNK, CHUNKS = 64, 64  # the data labels: `CHUNKS` chunks of `CHUNK`
PAGE = 4096            # no process has data in the lowest page, so the GOT slots are above it
CODE_END = 0x1000000   # the functions and the cells end below the data (`PlaceHost.dataAt`)

# `CURRENT`, last among the thread-locals: so its offset is the one that the C library's runtime has.
CURRENT = "_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT"
CURRENT_AT = 0x98

# The library's stand-ins for four pinned functions, at labels of their own.
STAND_INS = {"topology": "libcw_topology", "drain": "libcw_drain", "once": "libcw_once", "pool": "libcw_pool"}

# The definitions that hold the targets of the jump tables of Prove's image. `targets_all` checks that none is missing.
JUMPS = [
    (fs.PKG / "ProverAsm/Contract/Prove/ImageObjectsAll.lean", r"^def (run|prove)AllJumps0 .*?^\s*$", 2),
    (fs.PKG / "ProverAsm/Contract/Prove/ImageLists.lean", r"^  jumps := .*?^  got", 1),
    (fs.PKG / "ProverX64V3Clmul/Shim/Start/Statics.lean",
     r"^def (hintsJtTargets|decodeHintJt|decodeHintErrJt|rhintDropJt) .*?^\s*$", 4),
    (FORMAL / "Bridge/ProverAsm/Statement/Runtime/Setup.lean", r"^def hrkJump(Sys)? .*?^\s*$", 2),
    (fs.PKG / "ProverAsm/Runtime/FinishSite.lean", r"^def fixupsArm .*?^\s*$", 1),
    (fs.PKG / "ProverX64V3Clmul/Shim/ProgramNew/Contract.lean", r"^def jumpTables .*?^\s*$", 1),
]


# The lists of the functions that the commitment's proof runs through, in the order of `commitCode`.
COMMIT = [(fs.PKG / "ProverAsm/Commit/X64/Absorb/CodePlaced.lean", "absorbCode"),
          (fs.PKG / "ProverAsm/Commit/X64/Keep/CommitCode.lean", "commitOnlyCode")]


def need(ok, text):
    if not ok:
        raise SystemExit(f"place-gen.py: {text}")


def read(path):
    need(path.is_file(), f"{path}: missing")
    return path.read_text()


# --- The inputs --------------------------------------------------------------------------------------------

def label_key(s):
    """`labelKey` of `SeqHost.lean`: the number of a label."""
    n = 0
    for b in reversed(s.encode()):
        n = b + 1 + 257 * n
    return n


def owner(label):
    """`ownOf` of `PlaceOwners.lean`: the number of the function that a local label belongs to, or the label's own."""
    if label.startswith(".L") and label[2:5] not in ("CPI", "JTI", "swi"):
        return label_key(label.split("_")[0])
    return label_key(label)


class Assembly:
    """What the script reads from the pinned assembly."""

    def __init__(self):
        need(fs.ASM.exists(), f"{fs.ASM}: missing; run formal/Bridge/rustc_prover/build.sh")
        need(fs.sha256(fs.ASM) == fs.pinned_hash(), f"{fs.ASM}: SHA-256 is not the pinned one")
        text = fs.ASM.read_text()
        self.count = {}    # the instructions and labels of each function
        self.local = {}    # the numbers `k` of its labels `.LBB<n>_<k>`
        self.data = set()  # the labels outside the code sections
        inside = last = None
        code = True
        for line in text.split("\n"):
            if m := re.match(r"\t\.type\t([^,]+),@function", line):
                inside = last = m[1]
            elif line.startswith("\t.size"):
                inside = None
            elif line.startswith(("\t.section\t", "\t.text")):
                code = line.startswith("\t.text") or line.split("\t")[2].startswith(".text")
            elif line.startswith("\t") and not line.startswith("\t.") and inside:
                self.count[inside] = self.count.get(inside, 0) + 1
            elif line.endswith(":") and not line.startswith("\t"):
                if inside and not line.startswith((".Lfunc", ".Ltmp")):
                    self.count[inside] = self.count.get(inside, 0) + 1
                if not code:
                    self.data.add(line[:-1])
                if last and (m := re.match(r"\.LBB\d+_(\d+):", line)):
                    self.local.setdefault(last, set()).add(m[1])
        self.data |= set(re.findall(r"([\w.$]+@TLSLD)", text))
        offsets = set(re.findall(r"([A-Za-z_][\w.$]*)@DTPOFF", text))
        need(CURRENT in offsets, "the assembly has no thread-local `CURRENT`")
        self.tls = [(s, -(-int(re.search(r"\t\.size\t" + re.escape(s) + r", (\d+)\n", text)[1]) // 8) * 8)
                    for s in sorted(offsets - {CURRENT}) + [CURRENT]]
        self.got = sorted(set(re.findall(r"([A-Za-z_][\w.$]*)@GOTPCREL", text)) | {"__tls_get_addr"})


def ingested():
    """The prefix `P` of the local labels `.L<P>_<k>` that the ingestion gives each function."""
    prefix = {}
    for path in sorted(CODE.rglob("*.lean")):
        for m in re.finditer(r'^ingest_x64_prover(_cut)?((?:\s+"[^"]*")+)', path.read_text(), re.M):
            a = re.findall(r'"([^"]*)"', m[2])
            p = a[2] if m[1] else a[3]
            need(prefix.setdefault(a[1], p) == p, f"{path}: two prefixes for {a[1]}")
    return prefix


# The ingested functions that the hosts are not built from (`aside` of `ingest/inventory.json`): `<Dir>.<Fn>`.
ASIDE = set(json.loads(NAMES.with_name("inventory.json").read_text())["aside"])


def functions(asm, prefix):
    """The pinned functions: (symbol, Lean name, directory)."""
    rows = []
    for line in read(NAMES).splitlines():
        if line.strip() and line[0] != "#":
            s, n, d, k = line.split()[:4]
            need(k == "1", f"{NAMES}: {n} is not ingested")
            if f"{d}.{n}" in ASIDE:
                continue
            need((CODE / d / f"{n}.lean").is_file(), f"{CODE / d / n}.lean: missing")
            need(s in prefix and s in asm.count, f"{n}: no ingestion or no code")
            need(len(prefix[s]) >= 3 and "_" not in prefix[s], f"{n}: the prefix {prefix[s]}")
            rows.append((s, n, d))
    need(len({prefix[s] for s, _, _ in rows}) == len(rows) == len({(d, n) for _, n, d in rows}),
         f"{NAMES}: two functions with one name or one prefix")
    return rows


def image_labels(asm):
    """The data labels of the assembly that the modules of the image's lists name: all of the image's are among them."""
    seen, todo, names = set(), list(IMAGE), set()
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        rel = module.replace(".", "/") + ".lean"
        path = next((p for p in (fs.PKG / rel, FORMAL / rel) if p.is_file()), None)
        need(path or module not in IMAGE, f"{rel}: missing")
        if path:
            text = path.read_text()
            todo += re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", text, re.M)
            names |= set(re.findall(r'"([^"\s\\]+)"', re.sub(r"\\\n\s*", "", text)))
    return asm.data & names


def library_labels():
    """The labels of the C library, of `memcpy` and of `memset`, as `All.lean` puts them on the host."""
    text = read(LIBC)
    defs = {m[1]: re.findall(r'^([\w@.$]+):$|\.label "([^"]+)"', m[2], re.M) for m in re.finditer(
        r"^def (\w+) : List Directive :=(.*?)(?=^def |^/--|^/-!|^end)", text, re.M | re.S)}
    labels = []
    for block in re.search(r"def blocksOf.*?\[(.*?)\]", text, re.S)[1].split(","):
        block = block.split()
        own = [a or b for a, b in defs[block[-1]]]
        if block[0] == "named":
            own[0] = STAND_INS[block[1][2:]]
        labels += own
    labels += ["getenv", "getrandom", "read", "__errno_location", "open64", ".Lcw_open_stop",
               "sched_getaffinity"]
    text = read(SIGNATURES)
    for f, name in (("memcpy", "Memcpy"), ("memset", "Memset")):
        body = re.search(rf"^{f}:\n(.*?)^\.Lfunc_end", text, re.M | re.S)[1]
        labels += [f] + [f".L{name}_{k}" for k in re.findall(r"^\.LBB\d+_(\d+):", body, re.M)]
    return labels


def jump_targets(asm, prefix, rows):
    """The targets of the jump tables in the ingested functions, and those with no ingested code."""
    found = []
    for path, pattern, count in JUMPS:
        parts = [m[0] for m in re.finditer(pattern, read(path), re.M | re.S)]
        need(len(parts) >= count, f"{path}: the jump tables are not where the script looks for them")
        for part in parts:
            found += re.findall(r'"(\.L[A-Z]\w*_\d+)"', part)
    by_prefix = {prefix[s]: (s, n, d) for s, n, d in rows}
    inside, outside = {}, []
    for label in dict.fromkeys(found):
        if label[2:5] in ("JTI", "CPI"):
            continue
        p, k = label[2:].rsplit("_", 1)
        s, n, d = by_prefix.get(p, (None, None, None))
        if s and k in asm.local.get(s, ()):
            inside.setdefault((d, n), []).append((label, k))
        else:
            outside.append(label)
    return inside, outside


def commit_functions(rows):
    """The functions of `commitCode`: for each of its lists the pairs (directory, Lean name)."""
    pinned, lists = {(d, n) for _, n, d in rows}, []
    for path, name in COMMIT:
        m = re.search(rf"^def {name} : List \(List Directive\) :=\s*\[(.*?)\]", read(path), re.M | re.S)
        need(m, f"{path}: `{name}` is not a list of codes")
        fns = [re.fullmatch(r"ProverX64V3Clmul\.(\w+)\.(\w+)\.code", x.strip()) for x in m[1].split(",")]
        need(all(fns), f"{path}: `{name}` has an entry that is no pinned code")
        lists.append([(f[1], f[2]) for f in fns])
        need(set(lists[-1]) <= pinned, f"{path}: `{name}` has a function that `{NAMES.name}` does not have")
    return lists


# --- The numbers ------------------------------------------------------------------------------------------

def apart(keys, m):
    """Whether the keys have different rests. It stops at the first two equal ones, for most `m` early."""
    seen = set()
    for k in keys:
        r = k % m
        if r in seen:
            return False
        seen.add(r)
    return True


def modulus(keys, factor):
    """The least number from the square of the count over `factor` on that gives the `keys` different rests."""
    m = max(len(keys), len(keys) ** 2 // factor)
    while not apart(keys, m):
        m += 1
    return m


def owners_modulus(own, data, library):
    """The least number that keeps the owners `own` apart, those of the data labels off them, and the library's labels
    apart."""
    m = len(own) ** 2 // 16
    while True:
        if apart(own, m) and apart(library, m):
            rests = {k % m for k in own}
            if not any(k % m in rests for k in data):
                return m
        m += 1


# --- The text ---------------------------------------------------------------------------------------------

def lit(s):
    """A string literal, over more lines if it is long."""
    return '"' + "\\\n      ".join(s[i:i + 96] for i in range(0, len(s), 96)) + '"'


def fill(items, first, rest, end):
    """The items with commas between them, on lines of at most 118 characters."""
    lines, line = [], first
    for i, x in enumerate(items):
        x = str(x) + ("," if i < len(items) - 1 else end)
        if len(line) + len(x) + 1 > 118:
            lines.append(line.rstrip())
            line = rest
        line += x + " "
    return "\n".join(lines + [line.rstrip()])


def beside(a, b):
    return a + (" " if len(a) + len(b) < 120 else "\n    ") + b


def module(name, imports, doc, opens, body, guards):
    """The text of the module `ProverAsm.Witness.Place.<name>`."""
    return ("module\n\n" + "".join(f"public import {i}\n" for i in imports) +
            f"import ProverAsm.Heavy\n\n/-!\n{doc}\n-/\n\nnamespace ProverAsm.Witness.Place.{name}\n\n{opens}\n\n"
            f"@[expose] public section\n\n{body}end\n\n" + "".join(f"#guard_axioms {g}\n" for g in guards) +
            f"\nend ProverAsm.Witness.Place.{name}\n")


def function_text(asm, prefix, s, n, d):
    """One function with its check, and the bytes it takes on the host."""
    keys = [label_key(s)] + [label_key(f".L{prefix[s]}_{k}") for k in asm.local.get(s, ())]
    m, size = modulus(keys, 24), 4 * asm.count[s] + 64
    return size, f"""def s{n} : Label :=
  {lit(s)}

def p{n} : Label :=
  ".L{prefix[s]}"

theorem ok{n} :
    fnOk s{n}
      p{n} {m} {size}
      ProverX64V3Clmul.{d}.{n}.code = true := by
  decide +kernel

def f{n} : Fn :=
  ⟨s{n},
    p{n}, {m}, {size}, _,
    ok{n}⟩

"""


def split(asm, rows):
    """The modules of functions: (name, functions)."""
    out = []
    for d in sorted({d for _, _, d in rows}):
        parts, total = [[]], 0
        for r in rows:
            if r[2] == d:
                n = asm.count[r[0]]
                if parts[-1] and total + n > LIMIT:
                    parts.append([])
                    total = 0
                parts[-1].append(r)
                total += n
        out += [(f"{d}{k}", part) for k, part in enumerate(parts, 1)]
    return out


def generate():
    """The modules: name to text."""
    asm, prefix = Assembly(), ingested()
    rows = functions(asm, prefix)
    mods = split(asm, rows)
    out, total = {}, 0
    for name, rs in mods:
        texts = [function_text(asm, prefix, *r) for r in rs]
        total += sum(size for size, _ in texts)
        body = "".join(t for _, t in texts)
        body += "/-- The functions of this module. -/\ndef fns : List Fn := [\n" + \
            fill([f"f{n}" for _, n, _ in rs], "  ", "  ", "]") + "\n\n"
        out[name] = module(
            name, [*sorted(f"Bridge.ProverX64V3Clmul.Code.{d}.{n}" for _, n, d in rs), "ProverAsm.Witness.SeqHost"],
            f"# Pinned functions for the placement host: `{name}`\n\nEach function has its own check. "
            "Written by a script from `prover-names.txt`.",
            "open NativeRustcX64 ProverAsm.Witness.SeqHost", body, ["fns"])
    need(total <= CODE_END, "the functions do not fit below the data")

    # The cells: a label and the bytes of its address range.
    cells = [(f"{s}@DTPOFF", lit(f"{s}@DTPOFF"), size) for s, size in asm.tls]
    cells += [(f"{s}@GOTPCREL", f'gotLabel "{s}"', 8) for s in asm.got]
    tls = sum(size for _, size in asm.tls)
    low = tls + PAGE + 8 * len(asm.got)
    need(asm.tls[-1][1] == 8 and tls - 8 == CURRENT_AT, "`CURRENT` is not at the offset that the C library has")
    # `CURRENT`'s range has one page more: the GOT slots come after it.
    cells[len(asm.tls) - 1] = (*cells[len(asm.tls) - 1][:2], asm.tls[-1][1] + PAGE)
    body = "".join(f"def s{i} : Label :=\n  {e}\n\ntheorem ok{i} : fnOk s{i} \".LCell{i}\" 1 {size} "
                   f"[.label s{i}, .nops {size}] = true := by decide +kernel\n\n"
                   f"def f{i} : Fn := ⟨s{i}, \".LCell{i}\", 1, {size}, _, ok{i}⟩\n\n"
                   for i, (_, e, size) in enumerate(cells))
    body += "/-- The cells. -/\ndef fns : List Fn := [\n" + \
        fill([f"f{i}" for i in range(len(cells))], "  ", "  ", "]") + "\n\n"
    out["Cells"] = module(
        "Cells", ["ProverAsm.Witness.SeqHost"],
        "# The labels of the thread-locals' offsets and of the GOT slots\n\n"
        f"One cell for each of the {len(asm.tls)} `@DTPOFF` and {len(asm.got) - 1} `@GOTPCREL` labels of the pinned "
        "assembly: the label and its bytes. One more\nGOT slot is `__tls_get_addr`'s, which the linker's `@PLT` stub "
        f"reads. The thread-locals take the addresses below `{tls}`,\nthe GOT slots, above the lowest page, those from `{tls + PAGE}` to `{low}`. "
        "Written by a script from the assembly.",
        "open NativeRustcX64 ProverAsm.Witness.SeqHost", body, ["fns"])

    # The owners of all labels, and the labels of the library.
    data = image_labels(asm)
    inside, outside = jump_targets(asm, prefix, rows)
    library = library_labels()
    have = set(library) | {s for s, _, _ in rows} | data
    stubs = outside + [s for s in asm.got if s not in have]
    library += stubs
    own = {"Cells": [k for i, c in enumerate(cells) for k in (label_key(c[0]), label_key(f".LCell{i}"))]}
    for name, rs in mods:
        own[name] = [k for s, _, _ in rs for k in (label_key(s), label_key(f".L{prefix[s]}"))]
    library_own = sorted({owner(x) for x in library})
    all_own = [k for ks in own.values() for k in ks] + library_own
    need(len(set(all_own)) == len(all_own) and len(set(library)) == len(library), "a label is there twice")
    data_own = {owner(x) for x in data}
    need(not data_own & set(all_own), "a function owns a data label")
    m = owners_modulus(all_own, data_own, [label_key(x) for x in library])

    names = [name for name, _ in mods]
    body = f"/-- The modulus. -/\nabbrev M : Nat := {m}\n\n"
    body += "/-- The rests of the owners of the labels of the witness's library, `memcpy` and `memset`. -/\n"
    body += f"def restLib : List Nat :=\n{fill([k % m for k in library_own], '  [', '    ', ']')}\n\n"
    for name, ks in own.items():
        body += f"def rest{name} : List Nat :=\n{fill([k % m for k in ks], '  [', '    ', ']')}\n\n"
    body += f"/-- The rests of all {len(all_own) - len(library_own)} owners' numbers. -/\n"
    body += "def allRests : List Nat :=\n  restCells ++ (\n" + " ++\n".join(
        "    " + " ++ ".join(f"rest{x}" for x in names[i:i + 4]) for i in range(0, len(names), 4)) + ")\n\n"
    body += f"""/-- The rests of the owners of the data labels, the chunk `i` of `{CHUNK}`. -/
def chunk (i : Nat) : List Nat := ((callLabels.drop ({CHUNK} * i)).take {CHUNK}).map fun l ↦ Nat.mod (ownOf l) M

/-- The owners are different, those of the library too, and none owns a data label of the chunk `i`: one pass over small
numbers. -/
noncomputable def chunkCheck (i : Nat) : Bool := Bits.scanOwn M (chunk i) (restLib ++ allRests) 0

"""
    out["Rests"] = module(
        "Rests", ["ProverAsm.Witness.PlaceOwners", "ProverAsm.Witness.CallLabels"],
        f"# The rests of the owners' numbers modulo `{m}`\n\nThe rests as literals, for each module, and the check "
        "that uses them. Written by a script. With a wrong number a check\nfails.",
        "open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceOwners ProverAsm.Witness.CallLabels", body,
        ["allRests"])
    files = [[0, []] for _ in range(OWNER_FILES)]
    for n, name in sorted(((len(ks), name) for name, ks in own.items()), reverse=True):
        least = min(files, key=lambda x: x[0])
        least[0] += n
        least[1].append(name)
    for k, (_, part) in enumerate(files):
        part.sort()
        body = "".join(f"theorem ok{x} : rests M {x}.fns = rest{x} := by "
                       f"{'decide +kernel' if x == 'Cells' else 'owner_rests'}\n\n"
                       f"theorem df{x} : ({x}.fns.all fun f ↦ f.code.all noDf) = true := by decide +kernel\n\n" for x in part)
        out[f"Owners{k}"] = module(
            f"Owners{k}", ["Elf.X64.Frame", "ProverAsm.Witness.OwnerRests", "ProverAsm.Witness.Place.Rests",
                           *(f"ProverAsm.Witness.Place.{x}" for x in part)],
            f"# The rests of the owners' numbers are right, part {k}\n\nAlso: no function has `cld` or `std` (`df<..>`). Written by a script.",
            "open NativeRustcX64 (noDf)\nopen ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceOwners ProverAsm.Witness.OwnerRests\n"
            "open ProverAsm.Witness.Place.Rests", body, [f"{y}{x}" for x in part for y in ("ok", "df")])
    for k in range(CHUNK_FILES):
        part = range(k * CHUNKS // CHUNK_FILES, (k + 1) * CHUNKS // CHUNK_FILES)
        body = "".join(f"theorem chunk{i} : chunkCheck {i} = true := by decide +kernel\n\n" for i in part)
        out[f"Chunks{k}"] = module(
            f"Chunks{k}", ["ProverAsm.Witness.Place.Rests"],
            f"# No function owns a data label, part {k}\n\nWritten by a script.",
            "open ProverAsm.Witness.Place.Rests", body, [f"chunk{i}" for i in part])
    out["All"] = all_text(names, ["Cells", *names], len(rows), stubs, tls, low)
    out["Lists"] = lists_text(rows, mods)
    out["Entry"] = entry_text(mods, inside, tls, commit_functions(rows))
    out["Stand"] = stand_text(mods, commit_functions(rows))
    for name, text in out.items():
        for n, line in enumerate(text.split("\n"), 1):
            need(len(line) <= 120 and line == line.rstrip(), f"{name}.lean:{n}: a line is too long or ends in a space")
    return out


def all_text(names, groups, count, stubs, tls, low):
    """`All.lean`: the host, its addresses and the contracts of the C library."""
    functions = " ++\n".join("  " + " ++ ".join(f"Place.{x}.fns" for x in names[i:i + 4])
                             for i in range(0, len(names), 4))
    oks = ",\n".join("    " + ", ".join(f"ok{x}" for x in groups[i:i + 5]) for i in range(0, len(groups), 5))
    own = STAND_INS
    chunks = "\n".join(f"  | {i}, _ => chunk{i}" for i in range(CHUNKS))
    labels = fill([lit(x) for x in stubs], "  ", "  ", "]")
    imports = [f"ProverAsm.Witness.Place.{x}" for x in (
        *sorted(names), "Cells", *(f"Owners{k}" for k in range(OWNER_FILES)),
        *(f"Chunks{k}" for k in range(CHUNK_FILES)))]
    imports += ["ProverAsm.Witness.CallPlace", "ProverAsm.Runtime.LibcWitness.Room",
                "ProverAsm.Runtime.LibcWitness.Pinned.Getenv", "ProverAsm.Runtime.LibcWitness.Pinned.EntropyCode",
                "ProverAsm.Runtime.LibcWitness.Pinned.Host"]
    doc = f"""# All pinned functions and all labels of the image on one host

The host has the {count} functions of `prover-names.txt`, each label of `callLabels` at `idxAddr`, and the labels of
the thread-locals' offsets and of the GOT slots below `{low}`.

- `host_dfKept`: each step keeps the direction flag. `host_getenv`: its `getenv` returns null.
- `all_placed`: each pinned function is placed. `all_data`: the data labels. `all_cells`: the small addresses.
- `host_linkOk`: the linked-address condition `LinkOk proveImageAll` holds on this host, with no premise.
- `host_contracts`: the host also has the witness's C library, rustc's `memcpy` and rustc's `memset`, and the 14
  contracts of `Contracts` that speak of the C library hold.

Not shown on this host: the contracts of four pinned functions (the pool's `drain`, `Once::call` and the two
initializers). The library's stand-ins for them have labels of their own, and no pinned function calls those.

Written by a script."""
    opens = f"""open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.PlaceCells ProverAsm.Witness.PlaceOwners
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.Place.Rests ProverAsm.Witness.LibHost
open ProverAsm.Witness.CallLabels ProverAsm.Witness.CallHost
open ProverAsm.Runtime.LibcWitness
open {" ".join(f"Place.Owners{k}" for k in range(OWNER_FILES))}
open {" ".join(f"Place.Chunks{k}" for k in range(CHUNK_FILES))}"""
    body = f"""/-- The functions of the {len(names)} modules. -/
def functions : List Fn :=
{functions}

/-- The cells, then the functions. -/
def codes : List Fn := Place.Cells.fns ++ functions

theorem count_ok : functions.length = {count} := by decide +kernel

theorem size_ok : (codes.map (·.size)).sum ≤ PlaceHost.dataAt := by decide +kernel

theorem few_ok : callLabels.length ≤ 2 ^ 20 := by decide +kernel

/-! ## The owners of all functions, on small numbers -/

theorem rests_ok : rests M codes = allRests := by
  unfold codes functions allRests
  simp only [rests_append,
{oks}]

theorem chunks : ∀ i, i < {CHUNKS} → chunkCheck i = true
{chunks}
  | i + {CHUNKS}, h => absurd h (by omega)

theorem labels_len : callLabels.length ≤ {CHUNK} * {CHUNKS} := by decide +kernel

/-! ## The C library of the witness -/

/-- The library's stand-ins for four pinned functions, at labels of their own. -/
def libNames : Names :=
  {{ topology := some "{own["topology"]}", drain := some "{own["drain"]}", once := some "{own["once"]}",
    pool := some "{own["pool"]}" }}

/-- Labels with no code on this host: the targets of the jump tables of functions that are not ingested, and the C
functions with a GOT slot that have no code here. -/
def stubLabels : List Label := [
{labels}

/-- The labels with no code, each with 16 bytes. No contract speaks of a call to one of them. -/
def stubs : Program := stubLabels.flatMap fun l ↦ [.label l, .nops 16]

/-- `getenv`, the functions for the random keys, and a `sched_getaffinity` that stops. -/
def more : Program := getenvCode ++ (entropyCode ++ stopAt "sched_getaffinity")

/-- The library, rustc's `memcpy`, rustc's `memset`, `more` and the labels with no code. -/
def lib : Program := (libcOf libNames ++ Common.Memcpy.code) ++ (Common.Memset.code ++ (more ++ stubs))

theorem lib_size : bytes lib ≤ 2 ^ 20 := by decide +kernel

theorem lib_flags : (libcOf libNames).all noZmmsDf = true := by decide +kernel

theorem lib_keys : Bits.scanOwn M [] ((progLabels lib).map fun l ↦ Nat.mod (labelKey l) M) 0 = true := by
  decide +kernel

theorem lib_rests : ∀ l ∈ progLabels lib, Nat.mod (ownOf l) M ∈ restLib := by decide +kernel

/-- No data label has the rest of an owner of the library. -/
theorem data_rests : ∀ l ∈ callLabels, Nat.mod (ownOf l) M ∉ restLib :=
  all_of_chunks (by decide) labels_len fun i hi l hl =>
    (owners_lib (ks := chunk i) rests_ok (chunks i hi)).2.2.2 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- **The labels of the host are different**, and the data labels and those of the library are no function's. -/
theorem labels_ok : LibOk codes callLabels lib where
  own := (owners_lib (ks := chunk 0) rests_ok chunk0).1
  data := all_of_chunks (by decide) labels_len fun i hi l hl =>
    (owners_lib (ks := chunk i) rests_ok (chunks i hi)).2.1 l (List.mem_map.mpr ⟨l, hl, rfl⟩)
  nodup := labels_nodup lib_keys
  code := fun l hl => (owners_lib (ks := chunk 0) rests_ok chunk0).2.2.1 l (lib_rests l hl)
  off := fun l hl hm => data_rests l hm (lib_rests l hl)

/-- The host. -/
@[instance_reducible]
def host : Host := libHost codes callLabels lib (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib_size

/-- **Each pinned function is placed.** -/
theorem all_placed {{f : Fn}} (hf : f ∈ functions) : ∃ k, @NativeRustcX64.Placed host f.code k :=
  lib_fn _ _ _ labels_ok (List.mem_append_right _ hf)

/-- **Each data label of the image is at its window.** -/
theorem all_data {{l : Label}} (hl : l ∈ callLabels) :
    @addrOf (@instLabelsOfHost host) l = BitVec.ofNat 64 (idxAddr callLabels l) :=
  lib_data _ _ _ labels_ok hl

/-- **Each label of `callLabels` has its window.** -/
theorem host_windows : @CallWindows (@instLabelsOfHost host) := fun _ hl => all_data hl

/-- A label of Prove's image has the window that `proveLabels` gives. -/
theorem prove_data {{l : Label}} (hl : l ∈ proveLabels) :
    @addrOf (@instLabelsOfHost host) l = BitVec.ofNat 64 (idxAddr proveLabels l) :=
  (all_data (prove_mem hl)).trans (congrArg _ (idx_prove hl))

/-! ## The small addresses -/

/-- The cells' labels with their addresses. -/
def cellsAt : List (Label × Nat) := starts 0 Place.Cells.fns

/-- **Each cell's label is at its address.** -/
theorem all_cells {{l : Label}} {{k : Nat}} (h : (l, k) ∈ cellsAt) :
    @addrOf (@instLabelsOfHost host) l = BitVec.ofNat 64 k :=
  lib_cell (cells := Place.Cells.fns) (rest := functions) _ _ _ labels_ok (by decide +kernel) h

/-- The address of the GOT slot of `l`. -/
def slotOf (l : Label) : Nat := startOf cellsAt (gotLabel l)

theorem slots_in : ∀ l ∈ (proveImageAll.got ++ proveImageAll.weak) ++ runtimeSyms,
    (gotLabel l, slotOf l) ∈ cellsAt ∧ {tls} ≤ slotOf l ∧ slotOf l + 8 ≤ {low} := by decide +kernel

theorem slots_apart : ∀ a ∈ proveImageAll.got ++ proveImageAll.weak, ∀ b ∈ runtimeSyms,
    slotOf a + 8 ≤ slotOf b ∨ slotOf b + 8 ≤ slotOf a := by decide +kernel

/-- **The linked addresses of Prove's whole image** hold on this host. -/
theorem host_linkOk : @LinkOk (@instLabelsOfHost host) proveImageAll :=
  @prove_linkOk (@instLabelsOfHost host) slotOf {tls} {low} (by decide) (fun _ hl => prove_data hl)
    (fun l hl => ⟨all_cells (slots_in l hl).1, (slots_in l hl).2⟩) slots_apart

/-- The dispatcher's thread-locals have their offsets among the cells, and two of them are apart. -/
theorem locals_in : (∀ c ∈ proveImageAll.locals, (c.1, startOf cellsAt c.1) ∈ cellsAt) ∧
    ∀ a ∈ proveImageAll.locals, ∀ b ∈ proveImageAll.locals, a ≠ b →
      startOf cellsAt a.1 + a.2 ≤ startOf cellsAt b.1 ∨ startOf cellsAt b.1 + b.2 ≤ startOf cellsAt a.1 := by
  constructor <;> decide +kernel

/-- `SCRATCH`'s offset on this host. -/
theorem host_scratch : @ScratchDtpoff (@instLabelsOfHost host) (startOf cellsAt scratchDtpoffLabel) :=
  (all_cells (by decide +kernel)).symm

/-- `CURRENT`'s offset on this host is the one the library's runtime has. -/
theorem host_current : @addrOf (@instLabelsOfHost host) currentDtpoffLabel = {tls - 8:#x}#64 :=
  all_cells (by decide +kernel)

/-- The windows of the data end below the library's bump word. -/
theorem windows_end : PlaceHost.dataAt + 0x4000 * callLabels.length ≤ bumpAddr := by
  have h := labels_len
  have h1 : PlaceHost.dataAt = 0x1000000 := rfl
  have h2 : bumpAddr = 0x10000000 := rfl
  omega

/-- A label of the program has an address below `2 ^ 31`. -/
theorem host_near {{l : Label}} (h : l ∈ progLabels (joined functions) ∨ l ∈ progLabels lib) :
    (@addrOf (@instLabelsOfHost host) l).toNat < 2 ^ 31 := by
  refine lib_near _ _ _ labels_ok labels_len ?_
  rw [progLabels_append]
  refine h.elim (fun h => List.mem_append_left _ (labels_code ?_)) fun h => List.mem_append_right _ h
  unfold codes
  rw [joined_append, progLabels_append]
  exact List.mem_append_right _ h

/-- A label of the library has an address after the windows. -/
theorem host_after {{l : Label}} (h : l ∈ progLabels lib) :
    PlaceHost.dataAt ≤ (@addrOf (@instLabelsOfHost host) l).toNat := lib_after _ _ _ labels_ok h

/-! ## The contracts of the C library -/

theorem lib_placed : ∃ k, @NativeRustcX64.Placed host (libcOf libNames) k :=
  ⟨_, lib_part _ _ _ labels_ok (infix_left (infix_left (self_infix _)))⟩

theorem memcpy_placed : ∃ k, @NativeRustcX64.Placed host Common.Memcpy.code k :=
  ⟨_, lib_part _ _ _ labels_ok (infix_left (infix_right (self_infix _)))⟩

theorem memset_placed : ∃ k, @NativeRustcX64.Placed host Common.Memset.code k :=
  ⟨_, lib_part _ _ _ labels_ok (infix_right (infix_left (self_infix _)))⟩

/-- **The 14 contracts of the C library hold on this host**, for the bump allocator's runtime and any stack budget. -/
theorem host_contracts (B S : Nat) : @CContracts host (wrt B) S (BitVec.ofNat 64 tlsBase) := by
  obtain ⟨_, h1⟩ := lib_placed
  obtain ⟨_, h2⟩ := memcpy_placed
  obtain ⟨_, h3⟩ := memset_placed
  exact cContracts (h := host) h1 lib_flags h2 h3

/-- **`getenv` returns null**, for each runtime and each stack. -/
theorem host_getenv (rt : Runtime) (S : Nat) : @GetenvDbgProfSpec host rt S :=
  getenv_anyHost (h := host)
    (lib_part _ _ _ labels_ok (infix_right (infix_right (infix_left (infix_left (self_infix _)))))) rt S

/-- The functions for the random keys are placed. -/
theorem entropy_placed : ∃ k, @NativeRustcX64.Placed host entropyCode k :=
  ⟨_, lib_part _ _ _ labels_ok (infix_right (infix_right (infix_left (infix_right (infix_left (self_infix _))))))⟩

/-- `sched_getaffinity` stops. -/
theorem affinity_placed : ∃ k, @NativeRustcX64.Placed host (stopAt "sched_getaffinity") k :=
  ⟨_, lib_part _ _ _ labels_ok (infix_right (infix_right (infix_left (infix_right (infix_right (self_infix _))))))⟩

theorem lib_noDf : lib.all noDf = true := by decide +kernel

theorem codes_noDf : (codes.all fun f ↦ f.code.all noDf) = true := by
  unfold codes functions
  simp only [List.all_append, Bool.and_true,
{oks.replace("ok", "df")}]

/-- **Each step of the host keeps the direction flag**: no directive of its program is `cld` or `std`. -/
theorem host_dfKept : @DfKept host :=
  dfKept_of_noDf host (show (placeProg codes callLabels ++ lib).all noDf = true from place_noDf codes_noDf lib_noDf)

/-- **With room in the heap, this host's `malloc` and `calloc` do not fail**, and its `free` keeps the room. This is a
fact of the bump allocator here. No theorem on the prover's code takes it. -/
theorem host_rooms (B S : Nat) : @ProverAsm.Contract.Commit.Room.Rooms host (wrtR B) False S ∧
    ∀ r, @FreeSpec host (wrtR B r) S := by
  obtain ⟨_, h1⟩ := lib_placed
  obtain ⟨_, h2⟩ := memset_placed
  exact rooms_host (h := host) B S h1 lib_flags h2

/-- The library's runtime fits this host. -/
theorem host_fits {{B S : Nat}} (h : B ≤ S) : @RuntimeFits (@instLabelsOfHost host) (wrt B) S :=
  ⟨h, host_current.symm, fun _ => trivial⟩

"""
    return module("All", imports, doc, opens, body, [
        "all_placed", "all_data", "host_linkOk", "locals_in", "host_scratch", "host_contracts", "host_getenv", "host_dfKept", "host_rooms",
        "host_fits"])


ENTRY = """/-- Each target of a jump table of Prove's image is one of these, or a label with no code. -/
theorem targets_all : ∀ j ∈ proveImageAll.jumps, ∀ l ∈ j.2, labelKey l ∈ (targets ++ stubLabels).map labelKey := by
  decide +kernel

theorem stubs_in : ∀ l ∈ stubLabels, l ∈ progLabels lib := fun l hl => by
  have h : l ∈ progLabels stubs :=
    List.mem_filterMap.mpr ⟨Kraken.Directive.label l, List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩, rfl⟩
  unfold lib
  simp only [progLabels_append, List.mem_append]
  exact .inr (.inr (.inr h))

/-- **The targets of the jump tables are near.** -/
theorem jumps_near : ∀ j ∈ proveImageAll.jumps, ∀ l ∈ j.2, (@addrOf (@instLabelsOfHost host) l).toNat < 2 ^ 31 := by
  intro j hj l hl
  obtain ⟨l', hl', e⟩ := List.mem_map.mp (targets_all j hj l hl)
  obtain rfl := labelKey_inj e
  exact host_near ((List.mem_append.mp hl').imp (targets_in l') (stubs_in l'))

theorem cells_order : cellsAt.Pairwise fun a b ↦ a.2 + 8 ≤ b.2 := by decide +kernel

theorem slots_total : ∀ a ∈ EntryProve.slotLabels, ∀ b ∈ EntryProve.slotLabels,
    a = b ∨ slotOf a + 8 ≤ slotOf b ∨ slotOf b + 8 ≤ slotOf a := fun a ha b hb =>
  (pairwise_total cells_order (slots_in a ha).1 (slots_in b hb).1).imp_left fun e =>
    (String.append_left_inj "@GOTPCREL").mp (congrArg Prod.fst e)

theorem locals_low : ∀ c ∈ proveImageAll.locals, startOf cellsAt c.1 + c.2 ≤ TLS_END := by decide +kernel

theorem cxa_in : "__cxa_thread_atexit_impl" ∈ progLabels lib := by decide +kernel

/-- **The host has all addresses that the entry needs.** -/
theorem host_facts : @EntryProve.HostFacts (@instLabelsOfHost host) slotOf (startOf cellsAt) :=
  @EntryProve.HostFacts.mk (@instLabelsOfHost host) slotOf (startOf cellsAt) (fun _ hl => prove_data hl) prove_few
    (fun l hl => ⟨all_cells (slots_in l hl).1, (slots_in l hl).2⟩) slots_total
    (fun c hc => ⟨all_cells (locals_in.1 c hc), locals_low c hc⟩) locals_in.2 jumps_near fun h => by
      have h1 := host_after cxa_in
      have h2 : @addrOf (@instLabelsOfHost host) "__cxa_thread_atexit_impl" = 0 := h
      rw [h2] at h1
      exact absurd h1 (by decide)

/-- **The premises on the linked file hold together on the host**: the objects that the build reads
are apart, and `CLAIM_ONCE_VTABLE` does not wrap around. -/
theorem host_links : @BuildLink (@instLabelsOfHost host) ∧
    NoWrap (@addrOf (@instLabelsOfHost host) claimOnceVtableLabel) (vtableCallMut + 8) :=
  ⟨@EntryProve.build_link (@instLabelsOfHost host) slotOf (startOf cellsAt) host_facts,
    @EntryProve.claim_wrap (@instLabelsOfHost host) slotOf (startOf cellsAt) host_facts⟩

/-- **All clauses at Prove's entry hold together on the host of all pinned functions**, with the 14 contracts of the C
library and with no premise. -/
theorem prove_entry : @EntryProve.EntryClauses host proveImageAll (wrt 64) σ0 EntryProve.tbP
    (EntryProve.tbP + @addrOf (@instLabelsOfHost host) workerIdDtpoffLabel) (startOf cellsAt scratchDtpoffLabel) 64
    EntryLoaded.stackE 1 EntryLoaded.wInput EntryLoaded.argR σ0.own 0#64 0
    (@EntryProve.mP (@instLabelsOfHost host) slotOf (startOf cellsAt)) EntryLoaded.retE :=
  @EntryProve.entry_clauses host slotOf (startOf cellsAt) host_facts (host_fits (Nat.le_refl 64)) (host_contracts 64 64)

/-! ## Between two calls -/

theorem warm_in : (∀ l ∈ WarmProve.warmLocals, (l.1, startOf cellsAt l.1) ∈ cellsAt ∧
      startOf cellsAt l.1 + l.2 ≤ CURRENT_AT) ∧
    ∀ a ∈ WarmProve.warmLocals, ∀ b ∈ WarmProve.warmLocals, a ≠ b →
      startOf cellsAt a.1 + a.2 ≤ startOf cellsAt b.1 ∨ startOf cellsAt b.1 + b.2 ≤ startOf cellsAt a.1 := by
  constructor <;> decide +kernel

/-- **The host has all offsets that a worker's thread-locals need.** -/
theorem thread_facts : @WarmProve.ThreadFacts (@instLabelsOfHost host) (startOf cellsAt) :=
  @WarmProve.ThreadFacts.mk (@instLabelsOfHost host) (startOf cellsAt)
    (fun l hl => ⟨all_cells (warm_in.1 l hl).1, (warm_in.1 l hl).2⟩) warm_in.2

section
attribute [local instance] host
attribute [local instance high] instLabelsOfHost

/-- **What a first call from `prove_entry`'s state can leave, with a pool of two threads**, is a state from which a
second call is legal. With no premise:

- `LeftCore` and the frame of a return, from the first entry's memory: what `next_warm` asks of a return;
- `LeftReady`, and no object of the second call is held: what `next_call` asks beside `RuntimeContracts`;
- all clauses at the second call's entry (`WarmClauses`).

It does not say that a run of the entry goes from the first state to the second. -/
theorem prove_warm : ∃ _ : LibcWitness.Two.End,
    LeftCore proveImageAll (wrt 64) σ0 LibcWitness.Two.σ2 EntryProve.tbP WarmProve.cellW
      (startOf cellsAt scratchDtpoffLabel)
      (OwnThread EntryProve.tbP WarmProve.cellW (startOf cellsAt scratchDtpoffLabel))
      (WarmProve.memW slotOf (startOf cellsAt)) (EntryProve.mP slotOf (startOf cellsAt))
      (WarmProve.mW slotOf (startOf cellsAt)) ∧
    SameOutside (EntryProve.mP slotOf (startOf cellsAt)).dmem (WarmProve.mW slotOf (startOf cellsAt)).dmem
      (RetFrame EntryLoaded.stackE 1 σ0.own
        (ReturnW σ0 EntryProve.tbP (.cold scratchEmpty) (EntryProve.mP slotOf (startOf cellsAt)).dmem)
        0#64 0 (EntryProve.mP slotOf (startOf cellsAt))) ∧
    LeftReady proveImageAll (wrt 64) LibcWitness.Two.σ2 EntryProve.tbP WarmProve.cellW
      (startOf cellsAt scratchDtpoffLabel)
      (WarmProve.memW slotOf (startOf cellsAt)) (WarmProve.mW slotOf (startOf cellsAt)) ∧
    (∀ p, CallByte EntryLoaded.stackE 1 EntryLoaded.argR 0#64 0 (WarmProve.mW slotOf (startOf cellsAt)) p →
      ¬ Held proveImageAll LibcWitness.Two.σ2 EntryProve.tbP (WarmProve.memW slotOf (startOf cellsAt)) p) ∧
    WarmProve.WarmClauses proveImageAll (wrt 64) LibcWitness.Two.σ2 EntryProve.tbP WarmProve.cellW
      (startOf cellsAt scratchDtpoffLabel) 64 EntryLoaded.stackE 1 EntryLoaded.wInput EntryLoaded.argR
      (WarmProve.memW slotOf (startOf cellsAt))
      (.warm 2 LibcWitness.Two.pE LibcWitness.Two.wE (WarmProve.scW (startOf cellsAt))) 0#64 0
      (WarmProve.mW slotOf (startOf cellsAt)) EntryLoaded.retE := by
  obtain ⟨E⟩ := WarmProve.end_exists
  exact ⟨E, WarmProve.left_core host_facts thread_facts, WarmProve.frame_ok host_facts,
    WarmProve.left_ready host_facts thread_facts, WarmProve.call_off host_facts thread_facts,
    WarmProve.warm_clauses host_facts thread_facts (host_fits (Nat.le_refl 64)) (host_contracts 64 64)⟩

end

/-- **The premises of a dispatch with no pool hold together**: the process, the addresses and the stack of a setup's
call, for each size of at most `0x4000` bytes. -/
theorem prove_cold {S : Nat} (hS : S ≤ 0x4000) :
    @ColdAt (@instLabelsOfHost host) proveImageAll (wrt 64) σ0 EntryProve.tbP (startOf cellsAt scratchDtpoffLabel)
        scratchEmpty (@EntryProve.mP (@instLabelsOfHost host) slotOf (startOf cellsAt)) ∧
      @ImageLink (@instLabelsOfHost host) proveImageAll EntryProve.tbP ∧
      @SetupStack (@instLabelsOfHost host) proveImageAll S σ0 EntryProve.tbP scratchEmpty
        (@EntryProve.mP (@instLabelsOfHost host) slotOf (startOf cellsAt)) :=
  @EntryProve.cold_premises host _ _ host_facts S hS

"""


COMMITMENT = """/-- `bcmp` of the library keeps the direction flag clear. -/
theorem host_bcmp (S : Nat) : @BcmpSpecDf host S := by
  obtain ⟨_, h⟩ := lib_placed
  exact bcmpDf_anyHost (h := host) h lib_flags

section
attribute [local instance] host
attribute [local instance high] instLabelsOfHost

/-- **The state premises, the placed code and the C library's contracts hold together** on the host of all pinned
functions, with two threads: each function of the commitment is placed; the C library has its contracts; one state has
the commitment's precondition, its image and its stack; and for each stack of the sink one state has all premises of
`transform`'s contract, with a `ret` as the sink's code (`prove_commit_call` has the real sink). The contracts of
`drain` and of the two setups are not shown on this host. -/
theorem prove_commit : ∃ _ : LibcWitness.Two.End,
    CodePlaced commitCode ∧ CContracts (wrt 64) 64 EntryProve.tbP ∧ BcmpSpecDf 64 ∧
      TwoState.CommitPremises (startOf cellsAt) (TwoState.mC slotOf (startOf cellsAt)) ∧
      ∀ Ss, TwoState.TransformPremises (startOf cellsAt) Ss := by
  obtain ⟨E⟩ := WarmProve.end_exists
  obtain ⟨_, hp⟩ := (CommitCode.of_placed commit_placed).transform
  exact ⟨E, commit_placed, host_contracts 64 64, host_bcmp 64, TwoState.commit_premises_two host_facts thread_facts,
    TwoState.transform_premises_two host_facts thread_facts hp⟩

/-- **The commitment calls `transform` on this host with all its premises**: the run goes from the state of
`prove_commit` at 3267 to the entry of `transform`, called at 3567, and does not stop on the way. The state has
`log_n = 16`. One state at the entry has all premises of `transform`'s contract, with two threads and the placed code of
the Merkle sink (`TransformCall`), and `0x1000000` bytes of room in its heap (`wrtR`). The allocations on the way have
room in this host's heap (`host_rooms`). The theorem has no premise. No call of `drain` is on the way. -/
theorem prove_commit_call : ∃ (_ : LibcWitness.Two.End) (k : Nat),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! transformLabel ∧
      retOf st.data = Host.addrOf (k + 3568) ∧
        TransformCall (wrt 64) (transformStack 64) (sinkStack 64) 4 TwoState.sT 2 LibcWitness.Two.pE LibcWitness.Two.wE
          WarmProve.cellW (WarmProve.scW (startOf cellsAt)) (Commit.zs 1024) (TwoState.mC slotOf (startOf cellsAt))
          st.data ∧ ∃ σ, (wrtR 64 0x1000000).Inv σ st.data.dmem)
        ⟨TwoState.mC slotOf (startOf cellsAt), Host.addrOf (k + 3267)⟩ := by
  obtain ⟨E⟩ := WarmProve.end_exists
  obtain ⟨k, h⟩ := TwoState.commit_call_two host_facts thread_facts commit_placed (host_fits (Nat.le_refl 64))
    (host_contracts 64 64) (host_rooms 64 64)
  exact ⟨E, k, h⟩

end

"""


def lists_text(rows, mods):
    """`Lists.lean`: each function of the two lists of the statement is in the program."""
    more = [(d, n) for d, n in re.findall(r"ProverX64V3Clmul\.(\w+)\.(\w+)\.code", read(FILES / "FunctionsMore.lean"))
            if f"{d}.{n}" not in ASIDE]
    place = {(d, n): (name, k) for name, rs in mods for k, (_, n, d) in enumerate(rs)}
    names = [name for name, _ in mods]
    body = """/-- The functions of a list are placed, if their code is that of functions of the host. -/
theorem placed_of {A : List (String × Program)} {B : List Fn} (h : A.map (·.2) = B.map (·.code))
    (hB : ∀ f ∈ B, f ∈ functions) : ∀ f ∈ A, ∃ k, @NativeRustcX64.Placed host f.2 k := fun f hf => by
  have h1 : f.2 ∈ B.map (·.code) := h ▸ List.mem_map.2 ⟨f, hf, rfl⟩
  obtain ⟨g, hg, e⟩ := List.mem_map.1 h1
  rw [← e]
  exact all_placed (hB g hg)

"""
    for i, name in enumerate(names):
        body += f"theorem in_{name} {{f : Fn}} (h : f ∈ Place.{name}.fns) : f ∈ functions := by\n  unfold functions\n"
        after = len(names) - 1 - i
        body += f"  iterate {after} refine List.mem_append_left _ ?_\n" if after else ""
        body += f"  exact {'List.mem_append_right _ h' if i else 'h'}\n\n"
    lists = re.findall(r"^def (\w+Fns) ", read(FILES / "Functions.lean"), re.M)
    for x in lists:
        d = x[0].upper() + x[1:-3]
        parts = [name for name in names if re.fullmatch(rf"{d}\d+", name)]
        need(parts, f"{x}: no module has its functions")
        drop = [i for i, (_, n, _) in enumerate(r for r in rows if r[2] == d) if (d, n) in more]
        body += f"/-- The functions of the modules `{d}<k>` that `{x}` has. -/\ndef of{d} : List Fn :=\n  "
        body += "\n  ".join("List.eraseIdx (" * len(drop[i:i + 6]) for i in range(0, len(drop), 6))
        body += ("\n    " if drop else "") + " ++\n    ".join(
            " ++ ".join(f"Place.{p}.fns" for p in parts[i:i + 4]) for i in range(0, len(parts), 4))
        body += "".join(f") {i}" for i in reversed(drop)) + "\n\n"
        body += f"theorem {x}_placed : ∀ f ∈ {x}, ∃ k, @NativeRustcX64.Placed host f.2 k :=\n"
        body += f"  placed_of (B := of{d}) rfl fun f h => by\n    unfold of{d} at h\n"
        body += "".join("    replace h := List.mem_of_mem_eraseIdx h\n" for _ in drop)
        for p in reversed(parts[1:]):
            body += f"    rcases List.mem_append.1 h with h | h\n    on_goal 2 => exact in_{p} h\n"
        body += f"    exact in_{parts[0]} h\n\n"
    body += "/-- **Each function of the first list is in the program.** -/\ntheorem list_placed : @ListPlaced host := fun f h => by\n"
    body += "  obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h\n"
    body += "  simp only [proverDirs, List.mem_cons, List.not_mem_nil, or_false] at hl\n  rcases hl with "
    body += " | ".join(["rfl"] * len(lists)) + "\n" + "".join(f"  · exact {x}_placed f h\n" for x in lists)
    body += "\n/-- **Each function of the second list is in the program.** -/\ntheorem more_placed : @MorePlaced host := by\n"
    body += "  unfold MorePlaced proverFunctionsMain\n"
    for d, n in more:
        name, k = place[d, n]
        body += f"  refine List.forall_mem_cons.2 ⟨all_placed (f := Place.{name}.f{n})\n    (in_{name} (List.mem_of_getElem?\n"
        body += f"    (show Place.{name}.fns[{k}]? = some Place.{name}.f{n} from rfl))), ?_⟩\n"
    body += "  exact fun _ h => absurd h List.not_mem_nil\n\n"
    return module(
        "Lists", ["ProverAsm.Witness.Place.All", "ProverAsm.Contract.Prove.LayoutPlaced"],
        "# The two lists of the statement on the host of all pinned functions\n\n`list_placed`, `more_placed`: each "
        "function of `proverFunctions` and of `proverFunctionsMore` is in the\nprogram. The lists and the modules of the host "
        "have the order of `prover-names.txt`. Written by a script.",
        "open NativeRustcX64 ProverAsm.Statement.X64 ProverAsm.Witness.SeqHost ProverAsm.Witness.Place.All\n"
        "open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)", body, ["list_placed", "more_placed"])


def entry_text(mods, inside, tls, commit):
    """`Entry.lean`: the targets of the jump tables, the clauses at Prove's entry and between two calls, the premises of
    the commitment."""
    names = [name for name, _ in mods]
    place = {(d, n): (name, k) for name, rs in mods for k, (_, n, d) in enumerate(rs)}
    body = "theorem forall_nil {p : Label → Prop} : ∀ l ∈ ([] : List Label), p l := " \
        "fun _ h => absurd h List.not_mem_nil\n\n"
    for name in sorted({place[f][0] for f in [*inside, *(f for fns in commit for f in fns)]}):
        i = names.index(name)
        after = len(names) - 1 - i
        body += f"theorem in_{name} {{f : Fn}} (h : f ∈ Place.{name}.fns) : f ∈ functions := by\n  unfold functions\n"
        body += f"  iterate {after} refine List.mem_append_left _ ?_\n" if after else ""
        body += f"  exact {'List.mem_append_right _ h' if i else 'h'}\n\n"
    for (d, n), labels in inside.items():
        name, k = place[d, n]
        body += f"/-- The targets in `{n}`. -/\ndef tg{n} : List Label := [\n"
        body += fill([lit(x) for x, _ in labels], "  ", "  ", "]") + "\n\n"
        body += beside(f"theorem at{n} :", f"∀ l ∈ tg{n}, l ∈ progLabels (joined functions) :=") + f"""
  have h : ∀ {{l : Label}}, l ∈ progLabels Place.{name}.f{n}.code →
      l ∈ progLabels (joined functions) := fun hl =>
    joined_label hl (in_{name} (List.mem_of_getElem?
      (show Place.{name}.fns[{k}]? =
        some Place.{name}.f{n} from rfl)))
"""
        body += "".join(beside("  List.forall_mem_cons.mpr ⟨h (mem_label",
                               f"ProverX64V3Clmul.{d}.{n}.label_{j}_at),") + "\n" for _, j in labels)
        body += "    forall_nil" + "⟩" * len(labels) + "\n\n"
    fns = [n for _, n in inside]
    body += "/-- The targets in the ingested functions. -/\ndef targets : List Label :=\n  " + " ++\n  ".join(
        " ++ ".join(f"tg{n}" for n in fns[i:i + 4]) for i in range(0, len(fns), 4)) + "\n\n"
    body += "theorem targets_in : ∀ l ∈ targets, l ∈ progLabels (joined functions) := by\n  unfold targets\n"
    body += f"  iterate {len(fns) - 1} refine List.forall_mem_append.mpr ⟨?_, ?_⟩\n  all_goals first\n"
    body += "".join(f"    | exact at{n}\n" for n in fns) + "\n"
    body += ENTRY.replace("TLS_END", str(tls)).replace("CURRENT_AT", str(CURRENT_AT))
    body += "/-! ## The commitment -/\n\n"
    for d, n in dict.fromkeys(f for fns in commit for f in fns):
        name, k = place[d, n]
        body += f"""theorem placed_{d}_{n} :
    ∃ k, @NativeRustcX64.Placed host ProverX64V3Clmul.{d}.{n}.code k :=
  all_placed (f := Place.{name}.f{n}) (in_{name} (List.mem_of_getElem?
    (show Place.{name}.fns[{k}]? =
      some Place.{name}.f{n} from rfl)))

"""
    body += "/-- **Each function of the commitment is placed.** -/\n"
    body += "theorem commit_placed : @CodePlaced host commitCode :=\n"
    body += "  List.forall_mem_append.mpr ⟨\n" + ",\n".join(
        "".join(f"    List.forall_mem_cons.mpr ⟨placed_{d}_{n},\n" for d, n in fns) +
        "    fun _ h => absurd h List.not_mem_nil" + "⟩" * len(fns) for fns in commit) + "⟩\n\n"
    body += COMMITMENT
    return module(
        "Entry", ["ProverAsm.Witness.Place.All", "ProverAsm.Witness.LinkPlaced", "ProverAsm.Witness.WarmProve",
                  "ProverAsm.Witness.CommitHost", "ProverAsm.Witness.BcmpDf", "ProverAsm.Witness.ColdHost"],
        """# Prove's entry on the host of all pinned functions

- `host_facts`: the host has the addresses that `EntryProve` needs. The kernel finds each target of a jump table in the
  code of its function, by the index that the ingestion gives.
- `host_links`: the premises on the linked file (`BuildLink`, the end of `CLAIM_ONCE_VTABLE`) hold there.
- `prove_entry`: all clauses at the entry hold together there.
- `prove_warm`: so do those between two calls, with a pool of two threads.
- `prove_cold`: so do the premises of a dispatch with no pool.
- `prove_commit`: so do the state premises of the commitment, its placed code (`commit_placed`) and the C library's
  contracts. `prove_commit_call`: the run from there to the call of `transform`, and all its premises there.

The targets of some jump tables have no ingested code. They are labels with no code (`stubLabels`), as are the C
functions that this host does not have. Written by a script.""",
        "open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage\n"
        "open ProverAsm.Runtime.LibcWitness (wrt wrtR σ0 CContracts bcmpDf_anyHost)\n"
        "open ProverAsm.Commit.X64.Absorb (CodePlaced)\n"
        "open ProverAsm.Commit.X64.Keep (commitCode CommitCode TransformCall transformStack sinkStack)\n"
        "open ProverAsm.Statement.Commit.X64 (transformLabel claimOnceVtableLabel vtableCallMut)\n"
        "open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells ProverAsm.Witness.LibHost "
        "ProverAsm.Witness.Place.All\n"
        "open ProverAsm.Witness.CallLabels",
        body, ["host_facts", "host_links", "prove_entry", "prove_warm", "commit_placed", "prove_commit", "prove_commit_call",
               "prove_cold"])


# The pool's functions that `Stand.lean` leaves out, in the order of `standLabels` (`LibcWitness/Pinned/Host.lean`).
GONE = [("Pool", "TopologyTopologyClosure0"), ("Pool", "ParallelPoolClosure0"), ("Pool", "ParallelDrain")]


STAND = """theorem gone_syms : gone.map (·.sym) = standLabels := rfl

/-- What the host has after the library: rustc's `memcpy` and `memset`, and the labels with no code. -/
def rest : Program := Common.Memcpy.code ++ (Common.Memset.code ++ (more ++ stubs))

theorem lib_split : lib = libcOf libNames ++ rest := List.append_assoc _ _ _

/-- The cells and the functions, without those of `gone`. -/
def codesS : List Fn := Place.Cells.fns ++ dropFns gone functions

/-- The library with its `drain` at the label of the pinned one, and the two setups that stop. -/
def libS : Program := standLib (some "OWN_TOPOLOGY") (some "OWN_ONCE") (some "OWN_POOL") rest

/-- **The labels of the host are different**, as they are on the host with the pinned functions. -/
theorem labelsS : LibHost.LibOk codesS callLabels libS := by
  have h := labels_ok
  rw [lib_split] at h
  exact stand_ok (s := "OWN_DRAIN") h gone_in fun _ hl => gone_syms ▸ hl

theorem libS_size : bytes libS ≤ 2 ^ 20 := by decide +kernel

theorem codesS_size : bytes (joined codesS) ≤ PlaceHost.dataAt := drop_bytes (Nat.le_trans (joined_bytes codes) size_ok)

/-- The host with the stand-ins. -/
@[instance_reducible]
def hostS : Host := libHost codesS callLabels libS codesS_size few_ok libS_size

/-- **Each pinned function but the three is placed.** -/
theorem placedS {f : Fn} (hf : f ∈ functions) (hn : f.sym ∉ standLabels) :
    ∃ k, @NativeRustcX64.Placed hostS f.code k :=
  lib_fn _ _ _ labelsS (List.mem_append_right _ (mem_drop.mpr ⟨hf, gone_syms ▸ hn⟩))

theorem cellsS {l : Label} {k : Nat} (h : (l, k) ∈ cellsAt) :
    @addrOf (@instLabelsOfHost hostS) l = BitVec.ofNat 64 k :=
  lib_cell (cells := Place.Cells.fns) (rest := dropFns gone functions) _ _ _ labelsS (by decide +kernel) h

/-! ## The addresses that the states need -/

/-- No function of `gone` owns a target of a jump table. -/
theorem targets_off : ∀ l ∈ targets, ownOf l ∉ gone.flatMap (·.own) := by decide +kernel

theorem nearS {l : Label} (h : l ∈ progLabels (joined (dropFns gone functions)) ∨ l ∈ progLabels libS) :
    (@addrOf (@instLabelsOfHost hostS) l).toNat < 2 ^ 31 := by
  refine lib_near _ _ _ labelsS labels_len ?_
  rw [progLabels_append]
  refine h.elim (fun h => List.mem_append_left _ (labels_code ?_)) fun h => List.mem_append_right _ h
  unfold codesS
  rw [joined_append, progLabels_append]
  exact List.mem_append_right _ h

theorem stubsS : ∀ l ∈ stubLabels, l ∈ progLabels libS := fun l hl => by
  have h : l ∈ progLabels stubs :=
    List.mem_filterMap.mpr ⟨Kraken.Directive.label l, List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩, rfl⟩
  unfold libS standLib rest
  simp only [progLabels_append, List.mem_append]
  exact .inr (.inr (.inr (.inr h)))

theorem jumpsS : ∀ j ∈ proveImageAll.jumps, ∀ l ∈ j.2, (@addrOf (@instLabelsOfHost hostS) l).toNat < 2 ^ 31 := by
  intro j hj l hl
  obtain ⟨l', hl', e⟩ := List.mem_map.mp (targets_all j hj l hl)
  obtain rfl := labelKey_inj e
  exact nearS ((List.mem_append.mp hl').imp
    (fun h => drop_label labels_ok.own gone_in (targets_in l' h) (targets_off l' h)) (stubsS l'))

theorem cxaS : "__cxa_thread_atexit_impl" ∈ progLabels libS := by decide +kernel

/-- **The host has all addresses that the states need.** -/
theorem factsS : @EntryProve.HostFacts (@instLabelsOfHost hostS) slotOf (startOf cellsAt) :=
  @EntryProve.HostFacts.mk (@instLabelsOfHost hostS) slotOf (startOf cellsAt)
    (fun _ hl => (lib_data _ _ _ labelsS (prove_mem hl)).trans (congrArg _ (idx_prove hl))) prove_few
    (fun l hl => ⟨cellsS (slots_in l hl).1, (slots_in l hl).2⟩) slots_total
    (fun c hc => ⟨cellsS (locals_in.1 c hc), locals_low c hc⟩) locals_in.2 jumpsS fun h => by
      have h1 := lib_after codesS_size few_ok libS_size labelsS cxaS
      have h2 : @addrOf (@instLabelsOfHost hostS) "__cxa_thread_atexit_impl" = 0 := h
      have h3 : PlaceHost.dataAt ≤ (@addrOf (@instLabelsOfHost hostS) "__cxa_thread_atexit_impl").toNat := h1
      rw [h2] at h3
      exact absurd h3 (by decide)

/-- **The premises on the linked file hold together on the host**: the objects that the build reads
are apart, and `CLAIM_ONCE_VTABLE` does not wrap around. -/
theorem linksS : @BuildLink (@instLabelsOfHost hostS) ∧
    NoWrap (@addrOf (@instLabelsOfHost hostS) claimOnceVtableLabel) (vtableCallMut + 8) :=
  ⟨@EntryProve.build_link (@instLabelsOfHost hostS) slotOf (startOf cellsAt) factsS,
    @EntryProve.claim_wrap (@instLabelsOfHost hostS) slotOf (startOf cellsAt) factsS⟩

theorem threadsS : @WarmProve.ThreadFacts (@instLabelsOfHost hostS) (startOf cellsAt) :=
  @WarmProve.ThreadFacts.mk (@instLabelsOfHost hostS) (startOf cellsAt)
    (fun l hl => ⟨cellsS (warm_in.1 l hl).1, (warm_in.1 l hl).2⟩) warm_in.2

/-! ## The commitment -/

"""


STAND_JOINT = """section
attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The library, `memcpy`, `memset` and the stand-ins for the two setups are placed. -/
theorem stand_placed :
    (∃ k, NativeRustcX64.Placed (libcOf
      { topology := some "OWN_TOPOLOGY", once := some "OWN_ONCE", pool := some "OWN_POOL" }) k) ∧
    (∃ k, NativeRustcX64.Placed Common.Memcpy.code k) ∧
    (∃ k, NativeRustcX64.Placed Common.Memset.code k) ∧ (∃ k, NativeRustcX64.Placed (stopAt topologyInitLabel) k) ∧
      ∃ k, NativeRustcX64.Placed (jumpTo poolInitLabel handleAllocErrorLabel) k :=
  ⟨⟨_, lib_part _ _ _ labelsS (infix_left (infix_right (self_infix _)))⟩,
    ⟨_, lib_part _ _ _ labelsS (infix_right (infix_left (self_infix _)))⟩,
    ⟨_, lib_part _ _ _ labelsS (infix_right (infix_right (infix_left (self_infix _))))⟩,
    ⟨_, lib_part _ _ _ labelsS (infix_left (infix_left (infix_left (self_infix _))))⟩,
    ⟨_, lib_part _ _ _ labelsS (infix_left (infix_left (infix_right (self_infix _))))⟩⟩

theorem flagsS : (libcOf
    { topology := some "OWN_TOPOLOGY", once := some "OWN_ONCE", pool := some "OWN_POOL" }).all noZmmsDf =
      true := by decide +kernel

/-- **The runtime's contracts hold on this host**, `drain`'s and `Once::call`'s among them, at every stack `Sw` of the
workers. -/
theorem stand_contracts {B S : Nat} (h : B ≤ S) (Sw : Nat) : RuntimeContracts (wrt B) S Sw EntryProve.tbP
    WarmProve.cellW (startOf cellsAt scratchDtpoffLabel) := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩⟩ := stand_placed
  obtain ⟨_, h6⟩ := placedS_Isa_OnceCall
  exact runtime_pinned h1 flagsS h2 h3 h6 h4 h5 ⟨h, Eq.symm (cellsS (by decide +kernel)), fun _ => trivial⟩ Sw _

theorem stand_bcmp (S : Nat) : BcmpSpecDf S := by
  obtain ⟨⟨_, h⟩, -⟩ := stand_placed
  exact bcmpDf_anyHost h flagsS

/-- **All premises of the commitment that speak of the host or of its start hold together**, with no premise: each
function of the commitment is placed, the pinned `Once::call` among them; all of the runtime's contracts hold, with
`drain`'s for each number of threads, at each stack from the runtime's 64 bytes to a claim's; `bcmp` keeps the direction
flag clear; and one state with a pool of two threads has the commitment's precondition, its image and its stack.

The `drain` here is a stand-in. It makes one claim of all tasks on the caller's thread, and the pinned `drain` needs
real threads. The two setups are stand-ins that stop; a run with a ready pool calls none of them. -/
theorem prove_stand : ∃ _ : LibcWitness.Two.End,
    CodePlaced commitCode ∧ CContracts (wrt 64) 64 EntryProve.tbP ∧ BcmpSpecDf 64 ∧
      RuntimeContracts (wrt 64) 64 (jobStack 64) EntryProve.tbP WarmProve.cellW
        (startOf cellsAt scratchDtpoffLabel) ∧
      (∀ S, DrainSpec (wrt 64) S WarmProve.cellW (startOf cellsAt scratchDtpoffLabel)) ∧
      TwoState.CommitPremises (startOf cellsAt) (TwoState.mC slotOf (startOf cellsAt)) := by
  obtain ⟨E⟩ := WarmProve.end_exists
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  obtain ⟨_, h4⟩ := placedS_Isa_OnceCall
  exact ⟨E, commit_placedS, cContracts h1 flagsS h2 h3, stand_bcmp 64, stand_contracts (Nat.le_refl 64) _,
    fun _ => drain_pinned h1 flagsS h2 h3 h4, TwoState.commit_premises_two factsS threadsS⟩

/-- **The commitment reaches its call of `transform` on this host too** (`prove_commit_call`). All of the runtime's
contracts hold here (`stand_contracts`). The run goes from the state of `prove_stand` at 3267 to the entry of
`transform`, with no stop on the way and `0x1000000` bytes of room in the heap there. It ends before the first call of
`drain`. -/
theorem prove_stand_call : ∃ (_ : LibcWitness.Two.End) (k : Nat),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! transformLabel ∧
      retOf st.data = Host.addrOf (k + 3568) ∧
        TransformCall (wrt 64) (transformStack 64) (sinkStack 64) 4 TwoState.sT 2 LibcWitness.Two.pE LibcWitness.Two.wE
          WarmProve.cellW (WarmProve.scW (startOf cellsAt)) (Commit.zs 1024) (TwoState.mC slotOf (startOf cellsAt))
          st.data ∧ ∃ σ, (wrtR 64 0x1000000).Inv σ st.data.dmem)
        ⟨TwoState.mC slotOf (startOf cellsAt), Host.addrOf (k + 3267)⟩ := by
  obtain ⟨E⟩ := WarmProve.end_exists
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -⟩ := stand_placed
  obtain ⟨k, h⟩ := TwoState.commit_call_two factsS threadsS commit_placedS (stand_contracts (Nat.le_refl 64) 64).1.1
    (cContracts h1 flagsS h2 h3) (rooms_host 64 64 h1 flagsS h3)
  exact ⟨E, k, h⟩

/-- **The commitment through its first call of `transform`, with a pool of two threads**: from the state of
`prove_stand` at 3267 to the entry of `transform` with no stop, and from there to the return of `transform` at 3568, or
to a stop inside `transform`. The theorem has no premise.

**The schedule.** The `drain` here is the stand-in. It runs one claim `[0, n)` of all tasks on worker 0, the caller's
thread. The second worker takes no claim.

A stop inside `transform` is not excluded: the contract of `drain` lets an allocation in a claim fail. -/
theorem prove_stand_transform : ∃ (_ : LibcWitness.Two.End) (k : Nat),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Kraken.label! transformLabel ∧
      TransformCall (wrt 64) (transformStack 64) (sinkStack 64) 4 TwoState.sT 2 LibcWitness.Two.pE LibcWitness.Two.wE
        WarmProve.cellW (WarmProve.scW (startOf cellsAt)) (Commit.zs 1024) (TwoState.mC slotOf (startOf cellsAt))
        s.data ∧
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3568) ∧
        TransformReturn (wrt 64) (transformStack 64) 4 TwoState.sT 2 LibcWitness.Two.pE LibcWitness.Two.wE
          WarmProve.cellW (WarmProve.scW (startOf cellsAt)) (Commit.zs 1024) (TwoState.mC slotOf (startOf cellsAt))
          s.data st.data) ∨ AtStop st) s)
        ⟨TwoState.mC slotOf (startOf cellsAt), Host.addrOf (k + 3267)⟩ := by
  obtain ⟨E⟩ := WarmProve.end_exists
  obtain ⟨⟨_, h1⟩, -, ⟨_, h3⟩, -⟩ := stand_placed
  obtain ⟨k, h⟩ := TwoState.commit_transform_two factsS threadsS commit_placedS
    (stand_contracts (Nat.le_refl 64) _) (stand_bcmp 64) (rooms_host 64 64 h1 flagsS h3)
  exact ⟨E, k, h⟩

end

"""


def stand_text(mods, commit):
    """`Stand.lean`: the host with stand-ins for the pool's three functions, and the premises of the commitment there."""
    place = {(d, n): (name, k) for name, rs in mods for k, (_, n, d) in enumerate(rs)}
    fns = list(dict.fromkeys(f for part in commit for f in part))
    need(set(GONE) <= set(place) and not set(GONE) & set(fns), "`Stand.lean` leaves out a function of the commitment")
    need({place[f][0] for f in GONE} <= {place[f][0] for f in fns}, "`Entry.lean` has no lemma for the pool's module")

    def member(d, n):
        name, k = place[d, n]
        return f"""in_{name} (List.mem_of_getElem?
    (show Place.{name}.fns[{k}]? =
      some Place.{name}.f{n} from rfl))"""

    body = "/-- The pinned functions that this host leaves out: the two setups and `drain`. -/\ndef gone : List Fn :=\n  ["
    body += ",\n    ".join(f"Place.{place[f][0]}.f{f[1]}" for f in GONE) + "]\n\n"
    body += "theorem gone_in : ∀ f ∈ gone, f ∈ functions :=\n"
    body += "".join(f"  List.forall_mem_cons.mpr ⟨{member(*f)},\n" for f in GONE)
    body += "  fun _ h => absurd h List.not_mem_nil" + "⟩" * len(GONE) + "\n\n"
    body += STAND
    for d, n in fns:
        body += f"""theorem placedS_{d}_{n} :
    ∃ k, @NativeRustcX64.Placed hostS ProverX64V3Clmul.{d}.{n}.code k :=
  placedS (f := Place.{place[d, n][0]}.f{n}) ({member(d, n)}) (by decide +kernel)

"""
    body += "/-- **Each function of the commitment is placed.** -/\n"
    body += "theorem commit_placedS : @CodePlaced hostS commitCode :=\n"
    body += "  List.forall_mem_append.mpr ⟨\n" + ",\n".join(
        "".join(f"    List.forall_mem_cons.mpr ⟨placedS_{d}_{n},\n" for d, n in part) +
        "    fun _ h => absurd h List.not_mem_nil" + "⟩" * len(part) for part in commit) + "⟩\n\n"
    body += STAND_JOINT
    for key, label in STAND_INS.items():
        body = body.replace(f"OWN_{key.upper()}", label)
    return module(
        "Stand", ["ProverAsm.Witness.Place.Entry", "ProverAsm.Runtime.LibcWitness.Pinned.Host"],
        """# The host with stand-ins for the pool's `drain` and the two setups

The host of `All.lean` without three pinned functions: the pool's `drain`, and the setups of `TOPOLOGY` and `POOL`. At
their labels are the library's `drain`, and for each setup a jump to `abort` (`LibcWitness/Pinned/Host.lean`). All other
pinned functions are placed, `Once::call` among them.

`prove_stand`: the placed code of the commitment, all of the runtime's contracts and a start of the commitment with two
threads hold there together, with no premise. `prove_stand_call`: the run from that start to the call of `transform`.

**The three stand-ins are not the pinned functions.** The pinned `drain` shares the tasks with real threads; this one
runs them all on the caller's thread. So this shows that the premises do not contradict each other. It proves nothing of
the pinned `drain`. Written by a script.""",
        "open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage\n"
        "open ProverAsm.Runtime.LibcWitness ProverAsm.Witness\n"
        "open ProverAsm.Commit.X64.Absorb (CodePlaced)\n"
        "open ProverAsm.Commit.X64.Keep (commitCode jobStack TransformCall TransformReturn transformStack "
        "sinkStack)\n"
        "open ProverAsm.Statement.Commit.X64 (transformLabel claimOnceVtableLabel vtableCallMut)\n"
        "open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.PlaceCells "
        "ProverAsm.Witness.LibHost\n"
        "open ProverAsm.Witness.ImageWindows ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Entry\n"
        "open ProverAsm.Witness.CallLabels",
        body, ["labelsS", "factsS", "linksS", "commit_placedS", "stand_contracts", "prove_stand", "prove_stand_call",
               "prove_stand_transform"])


# --- The files --------------------------------------------------------------------------------------------

def write(directory, modules):
    """Writes the modules, and removes the `.lean` files that are none of them."""
    directory.mkdir(parents=True, exist_ok=True)
    for old in directory.glob("*.lean"):
        if old.stem not in modules:
            old.unlink()
    for name, text in modules.items():
        path = directory / f"{name}.lean"
        if not path.is_file() or path.read_text() != text:
            path.write_text(text)


def differences(new, old):
    """What is wrong in the directory `old`, if it should be `new`."""
    a, b = ({p.name: p.read_bytes() for p in d.glob("*.lean")} for d in (new, old))
    return [f"{x}: missing" for x in sorted(a.keys() - b.keys())] + \
        [f"{x}: not one of the script's modules" for x in sorted(b.keys() - a.keys())] + \
        [f"{x}: stale" for x in sorted(a.keys() & b.keys()) if a[x] != b[x]]


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true", help="fail unless the written modules are what the script writes")
    args = ap.parse_args()
    modules = generate()
    if args.check:
        with tempfile.TemporaryDirectory() as d:
            write(pathlib.Path(d), modules)
            bad = differences(pathlib.Path(d), GEN)
        for line in bad:
            print(f"{GEN.relative_to(fs.REPO)}/{line} (run place-gen.py)", file=sys.stderr)
        return 1 if bad else 0
    write(GEN, modules)
    print(f"{len(modules)} modules in {GEN.relative_to(fs.REPO)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
