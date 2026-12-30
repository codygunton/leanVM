#!/usr/bin/env python3
"""Writes `ProverAsm/Witness/PlaceCall/`: a host of all pinned functions for a whole call.

It uses `place-gen.py` of the package at `argv[1]` (a tree with the pinned assembly and `ImageObjectsAll.lean`) and
writes to `argv[2]`. The modules of functions, `Place/<Dir><k>.lean` and `Place/Cells.lean`, are those of `place-gen.py`.
The host differs from `Place/All.lean` in two points: a window for each label of `callLabels`, and `getenv` and
`open64` in the library. It proves nothing: with a wrong number a check of the written modules fails.
"""

import collections
import importlib.util
import pathlib
import re
import sys

PKG, OUT = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
_spec = importlib.util.spec_from_file_location("place_gen", PKG / "scripts/place-gen.py")
pg = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(pg)

base_labels, base_library = pg.image_labels, pg.library_labels
EXEC = PKG / "ProverX64V3Clmul/Execute/ExecOnce/ImageFrom.lean"
NEW = {"Rests", "All", *(f"Owners{k}" for k in range(pg.OWNER_FILES)), *(f"Chunks{k}" for k in range(pg.CHUNK_FILES))}


def image_labels(asm):
    """The labels of the image, and those that the modules above `execOnly` name."""
    first, pg.IMAGE = base_labels(asm), "ProverX64V3Clmul.Execute.ExecOnce.ImageFrom"
    return first | base_labels(asm)


pg.image_labels = image_labels
pg.library_labels = lambda: base_library() + ["getenv", "open64"]
kept = {}
module = pg.module


def keep(name, imports, doc, opens, body, guards):
    """The module's text in the new namespace, if it is one that differs."""
    kept[name] = module(name, imports, doc, opens, body, guards)
    return kept[name]


pg.module = keep
pg.generate()


def once(text, a, b):
    pg.need(text.count(a) == 1, f"{a!r}: {text.count(a)} places")
    return text.replace(a, b)


def renamed(text):
    for n in NEW:
        text = re.sub(rf"\b((?:ProverAsm\.Witness\.)?Place)\.{n}\b", rf"\1Call.{n}", text)
    return text


out = {}
for n in NEW - {"All"}:
    out[n] = renamed(kept[n])
    if n.startswith("Owners"):
        out[n] = once(out[n], "\nopen ProverAsm.Witness.PlaceCall.Rests", "\nopen ProverAsm.Witness.Place ProverAsm.Witness.PlaceCall.Rests")
out["Rests"] = once(out["Rests"], "((proveLabels.drop", "((callLabels.drop")
out["Rests"] = once(out["Rests"], "public import ProverAsm.Witness.ImageProveFits", "public import ProverAsm.Witness.CallLabels")
out["Rests"] = once(out["Rests"], "open ProverAsm.Witness.SeqHost ", "open ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost ")

t = renamed(kept["All"])
t = re.sub(r"/-!.*?-/", """/-!
# All pinned functions and all labels of a whole call on one host

The host of `Place/All.lean`, with a window for each label of `callLabels`, and with `getenv` (it returns null) and
`open64` (it stops) in the library. Written by a script.
-/""", t, count=1, flags=re.S)
t = t.replace("proveLabels", "callLabels")
t = once(t, "public import ProverAsm.Witness.ImageProveFits", "public import ProverAsm.Witness.CallHost\n"
         "public import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode\npublic import ProverAsm.Runtime.LibcWitness.Pinned.Host")
t = once(t, "open ProverAsm.Runtime.LibcWitness\n", "open ProverAsm.Runtime.LibcWitness ProverAsm.Witness.CallLabels\n")
t = once(t, "/-- The library, rustc's", """/-- `getenv` returns null, `open64` stops. -/
def more : Program := getenvCode ++ stopAt "open64"

/-- The library, rustc's""")
t = once(t, "(Common.Memset.code ++ stubs)", "(Common.Memset.code ++ (more ++ stubs))")
t = once(t, "@prove_linkOk (@instLabelsOfHost host) slotOf", "@prove_linkOk (@instLabelsOfHost host) slotOf")
t = once(t, "(fun _ hl => all_data hl)", "(fun _ hl => prove_data hl)")
t = once(t, "/-! ## The small addresses -/", """/-- A label of Prove's image has the window that `proveLabels` gives. -/
theorem prove_data {l : Label} (hl : l ∈ proveLabels) :
    @addrOf (@instLabelsOfHost host) l = BitVec.ofNat 64 (idxAddr proveLabels l) :=
  (all_data (prove_mem hl)).trans (congrArg _ (idx_prove hl))

/-! ## The small addresses -/""")
t = once(t, "/-- **With room in the heap", """/-- `getenv` is placed. -/
theorem getenv_placed : ∃ k, @NativeRustcX64.Placed host getenvCode k :=
  ⟨_, lib_part _ _ _ labels_ok (infix_right (infix_right (infix_left (infix_left (self_infix _)))))⟩

/-- **With room in the heap""")

# The facts of `HostFacts` and `ThreadFacts`: the text of `Entry.lean` up to them.
e = kept["Entry"]
head = e[e.index("theorem forall_nil"):e.index("/-- **The premises on the linked file hold together")]
warm = e[e.index("theorem warm_in"):e.index("section\nattribute [local instance] host", e.index("theorem warm_in"))]
warm = warm[:warm.rindex("end WarmProve")] if "end WarmProve" in warm else warm
names = [n for n in re.findall(r"^public import ProverAsm\.Witness\.Place\.(\w+)", kept["All"], re.M)
         if n not in NEW and n != "Cells"]
place_in = "".join(
    f"theorem in_{x} {{f : Fn}} (h : f ∈ Place.{x}.fns) : f ∈ functions := by\n  unfold functions\n" +
    (f"  iterate {len(names) - 1 - i} refine List.mem_append_left _ ?_\n" if i < len(names) - 1 else "") +
    f"  exact {'List.mem_append_right _ h' if i else 'h'}\n\n" for i, x in enumerate(order))  if (order := re.findall(
        r"Place\.(\w+)\.fns", kept["All"][kept["All"].index("def functions"):kept["All"].index("/-- The cells, then")])) else ""
k = t.index("end\n\n#guard_axioms")
out["All"] = t[:k] + "/-! ## The functions, by module -/\n\n" + place_in + t[k:]
head = re.sub(r"theorem in_\w+ \{f : Fn\}.*?\n\n", "", head, flags=re.S)
head = once(head, "(fun _ hl => all_data hl) labels_len", "(fun _ hl => prove_data hl) prove_len")
head = once(head, "exact .inr (.inr h)", "exact .inr (.inr (.inr h))")
head = once(head, "theorem cxa_in", "theorem prove_len : proveLabels.length ≤ 4096 := by decide +kernel\n\ntheorem cxa_in")
opens = ("open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage\n"
         "open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.PlaceCells ProverAsm.Witness.LibHost\n"
         "open ProverAsm.Witness.ImageWindows ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCall.All\n"
         "open ProverAsm.Runtime.LibcWitness (runtimeSyms)")
opens = opens.replace("\nopen ProverAsm.Runtime.LibcWitness (runtimeSyms)", "")
out["Facts"] = renamed(module("Facts", ["ProverAsm.Witness.PlaceCall.All", "ProverAsm.Witness.WarmProve"],
    "# The addresses of the host of a whole call\n\n`host_facts`, `thread_facts`: the host has the addresses that the "
    "states of the witnesses need. Written by a script.", opens, head + warm, ["host_facts", "thread_facts"])
    ).replace("namespace ProverAsm.Witness.Place.Facts", "namespace ProverAsm.Witness.PlaceCall.Facts").replace(
    "end ProverAsm.Witness.Place.Facts", "end ProverAsm.Witness.PlaceCall.Facts")

# No `cld` and no `std`, for each module of functions.
groups = [order[i::pg.OWNER_FILES] for i in range(pg.OWNER_FILES)]
for k, g in enumerate(groups):
    out[f"Df{k}"] = module(f"Df{k}", ["Elf.X64.Frame", "ProverAsm.Witness.SeqHost", *(f"ProverAsm.Witness.Place.{x}" for x in sorted(g))],
        f"# No function has `cld` or `std`, part {k}\n\nWritten by a script.", "open NativeRustcX64 ProverAsm.Witness.SeqHost",
        "".join(f"theorem df{x} : (Place.{x}.fns.all fun f ↦ f.code.all noDf) = true := by decide +kernel\n\n" for x in g),
        [f"df{x}" for x in g]).replace(f"Witness.Place.Df{k}", f"Witness.PlaceCall.Df{k}")

# The two lists of the statement.
lists = (pg.FORMAL / "Bridge/ProverAsm/StatementX64/Functions.lean").read_text()
more = re.findall(r"ProverX64V3Clmul\.(\w+)\.(\w+)\.code", (pg.FORMAL / "Bridge/ProverAsm/StatementX64/FunctionsMore.lean").read_text())
rows = [x.split()[:4] for x in pg.NAMES.read_text().splitlines() if x.strip() and x[0] != "#"]
by = collections.defaultdict(list)
for _, n, d, _ in rows:
    by[d].append(n)
dirs = re.findall(r"^def (\w+Fns) ", lists, re.M)
body = ""
for f in dirs:
    d = f[0].upper() + f[1:-3]
    mods = [x for x in order if re.fullmatch(rf"{d}\d+", x)]
    pg.need(mods, f"{f}: no module")
    full = " ++ ".join(f"Place.{x}.fns" for x in mods)
    drop = [i for i, n in enumerate(by[d]) if (d, n) in more]
    e = f"({full})"
    for i in reversed(drop):
        e = f"(List.eraseIdx {e} {i})"
    sub = "h"
    for _ in drop:
        sub = f"(List.mem_of_mem_eraseIdx {sub})"
    m = "by\n    have h' := " + sub + ("\n    rcases List.mem_append.1 h' with h' | h'" if len(mods) == 2 else "")
    if len(mods) > 2:
        pat = "h'"
        for _ in mods[1:]:
            pat = f"({pat}) | h'" if pat != "h'" else "h' | h'"
        m = "by\n    have h' := " + sub + f"\n    simp only [List.mem_append] at h'\n    rcases h' with {pat}"
    body += f"theorem {f}_map : {f}.map (·.2) = ({e}).map (·.code) := rfl\n\n"
    body += f"theorem {f}_placed : ∀ f ∈ {f}, ∃ k, @NativeRustcX64.Placed host f.2 k :=\n  placed_of {f}_map fun f h => {m}\n"
    body += "".join(f"    · exact in_{x} h'\n" for x in mods) + "\n"
where = []
for d, n in more:
    i = by[d].index(n)
    for x in [x for x in order if re.fullmatch(rf"{d}\d+", x)]:
        size = len(re.findall(r"^def f\w+ : Fn", kept[x], re.M))
        if i < size:
            where.append((d, n, x, i))
            break
        i -= size
body += "/-- **Each function of the first list is in the program.** -/\ntheorem list_placed : @ListPlaced host := fun f h => by\n"
body += "  obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h\n  simp only [proverDirs, List.mem_cons, List.not_mem_nil, or_false] at hl\n"
body += "  rcases hl with " + " | ".join(["rfl"] * len(dirs)) + "\n" + "".join(f"  · exact {f}_placed f h\n" for f in dirs) + "\n"
body += "/-- **Each function of the second list is in the program.** -/\ntheorem more_placed : @MorePlaced host := by\n"
body += "  unfold MorePlaced proverFunctionsMore\n  refine " + "List.forall_mem_cons.2 ⟨?_, " * len(more) + "fun _ h => absurd h List.not_mem_nil" + "⟩" * len(more) + "\n"
body += "".join(f"  · exact all_placed (f := Place.{x}.f{n}) (in_{x} (List.mem_of_getElem?\n      (show Place.{x}.fns[{i}]? = some Place.{x}.f{n} from rfl)))\n"
                for d, n, x, i in where) + "\n"
opens = ("open NativeRustcX64 ProverAsm.Statement.X64 ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCall.All\n"
         "open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)")
pre = """/-- The functions of a list are placed, if their code is that of functions of the host. -/
theorem placed_of {A : List (String × Program)} {B : List Fn} (h : A.map (·.2) = B.map (·.code))
    (hB : ∀ f ∈ B, f ∈ functions) : ∀ f ∈ A, ∃ k, @NativeRustcX64.Placed host f.2 k := fun f hf => by
  have h1 : f.2 ∈ B.map (·.code) := h ▸ List.mem_map.2 ⟨f, hf, rfl⟩
  obtain ⟨g, hg, e⟩ := List.mem_map.1 h1
  rw [← e]
  exact all_placed (hB g hg)

"""
out["Lists"] = module("Lists", ["ProverAsm.Witness.PlaceCall.All", "ProverAsm.Contract.Prove.LayoutPlaced"],
    "# The two lists of the statement on the host of a whole call\n\n`list_placed`, `more_placed`: each function of "
    "`proverFunctions` and of `proverFunctionsMore` is in the\nprogram. Both lists and the modules of the host have the order of "
    "`prover-names.txt`. Written by a script.", opens, pre + body, ["list_placed", "more_placed"]).replace(
    "Witness.Place.Lists", "Witness.PlaceCall.Lists")

for d, names in (("PlaceCall", out), ("Place", {n: kept[n] for n in [*order, "Cells"]})):
    (OUT / d).mkdir(parents=True, exist_ok=True)
    for n, text in names.items():
        (OUT / d / f"{n}.lean").write_text(text)
print(len(out), "new modules,", len(order) + 1, "of place-gen.py;", len(pg.image_labels(pg.Assembly())), "labels")
