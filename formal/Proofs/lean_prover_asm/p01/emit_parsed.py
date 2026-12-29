#!/usr/bin/env python3
"""The output of `parse_asm.py` as Lean modules, and the kernel checks against the ingested code.

Usage: emit_parsed.py PARSED OUT TREE [ONLY]

PARSED: the directory `parse_asm.py` wrote. OUT: the package directory (`.../lean_prover_asm`). TREE: the full commit
hash of the tree whose ingested code is compared. ONLY: a file of `<Dir>.<Fn>` lines, the functions to compare (for a
tree that does not ingest them all).

`ProverAsm/Runtime/X64/Parsed/M<k>.lean` import only Kraken's syntax: they do not depend on the ingestion.
`ProverAsm/Runtime/X64/ParsedEq/M<k>.lean` import both sides and check `parsed = code` in the kernel, one theorem per
function. `ProverAsm/Runtime/X64/Parsed.lean` is the list in the spec's order.
"""
import json
import os
import re
import sys
import textwrap

CHUNK, MODULE = 100, 1500  # directives per literal list, per module


def ident(d, f):
    return f"{d}_{f}"


def wrap(t):
    """The term on lines of at most 120 characters, where its strings allow it (they hold no space)."""
    return "\n    ".join(textwrap.wrap(t, 115, break_long_words=False, break_on_hyphens=False))


def main():
    src, out, tree = sys.argv[1:4]
    assert re.fullmatch(r"[0-9a-f]{40}", tree)
    only = set(open(sys.argv[4]).read().split()) if len(sys.argv) > 4 else None
    index = json.load(open(os.path.join(src, "index.json")))
    base = os.path.join(out, "ProverAsm", "Runtime", "X64")
    for x in ("Parsed", "ParsedEq"):
        os.makedirs(os.path.join(base, x), exist_ok=True)
    head = (f"Written by `emit_parsed.py` from the pinned assembly (sha256 643eaaae3eec). Compared tree:\n`{tree}`."
            + (" PORT PREPARATION, not accepted coverage of `e584b425c5`." if only is not None else ""))
    mods, cur, size = [], [], 0
    for x in index:  # a list literal of CHUNK directives is a piece; a module holds whole pieces
        n = (x["directives"] + CHUNK - 1) // CHUNK
        for p in range(n):
            if size >= MODULE:
                mods.append(cur)
                cur, size = [], 0
            cur.append((x, p, n))
            size += CHUNK if p + 1 < n else x["directives"] - CHUNK * (n - 1)
    mods.append(cur)
    where = {}
    for k, pieces in enumerate(mods):
        body = []
        for x, p, n in pieces:
            prog = json.load(open(os.path.join(src, x["dir"], x["fn"] + ".json")))
            i = ident(x["dir"], x["fn"])
            where.setdefault(i, []).append(k)
            rows = ",\n  ".join(wrap(t) for t, _ in prog[p * CHUNK:(p + 1) * CHUNK])
            body.append(f"def {i}_{p} : List Directive := [\n  {rows}]\n")
        open(os.path.join(base, "Parsed", f"M{k}.lean"), "w").write(
            "module\n\npublic import Kraken.X64.Syntax\n\n/-!\n# Directives read from the pinned assembly\n\n"
            f"{head}\n-/\n\n@[expose] public section\n\nnamespace Wave0.P01.Parsed\n\n" + "\n".join(body)
            + "\nend Wave0.P01.Parsed\n")
    defs, rows = [], {}  # rows: by code directory, as the spec's list is
    for x in index:
        i = ident(x["dir"], x["fn"])
        n = (x["directives"] + CHUNK - 1) // CHUNK
        defs.append(f"def {i} : Program := " + wrap("List.flatten [" + ", ".join(f"{i}_{p}" for p in range(n)) + "]") + "\n")
        if x["dir"] not in rows:
            rows[x["dir"]] = []
        rows[x["dir"]].append((f'("{x["sym"]}", {i})', f"{i}_eq"))
    open(os.path.join(base, "Parsed.lean"), "w").write(
        "module\n\n" + "".join(f"public import ProverAsm.Runtime.X64.Parsed.M{k}\n" for k in range(len(mods)))
        + f"\n/-!\n# The functions read from the pinned assembly, in the spec's order\n\n{head}\n-/\n\n"
        "@[expose] public section\n\nnamespace Wave0.P01.Parsed\n\n" + "\n".join(defs) + "\n"
        + "\n".join(f"def parsed_{d} : List (Label × Program) := [\n  " + ",\n  ".join(t for t, _ in r) + "]\n"
                    for d, r in rows.items())
        + "\n/-- `P01`'s `parsed`. -/\ndef parsed : List (Label × Program) := List.flatten [\n    "
        + wrap(", ".join(f"parsed_{d}" for d in rows)) + "]\n\nend Wave0.P01.Parsed\n")
    group, n, k = [], 0, 0

    def flush():
        nonlocal group, n, k
        if not group:
            return
        open(os.path.join(base, "ParsedEq", f"M{k}.lean"), "w").write(
            "module\n\npublic import ProverAsm.Runtime.X64.Parsed\n"
            + "".join(f"public import Bridge.ProverX64V3Clmul.Code.{x['dir']}.{x['fn']}\n" for x in group)
            + f"\n/-!\n# The ingested code is what the assembly says\n\n{head}\n-/\n\npublic section\n\n"
            "namespace Wave0.P01.Parsed\n\n"
            + "\n".join(f"theorem {ident(x['dir'], x['fn'])}_eq : (ProverX64V3Clmul.{x['dir']}.{x['fn']}.entryLabel, "
                        f"ProverX64V3Clmul.{x['dir']}.{x['fn']}.code) =\n    (\"{x['sym']}\", "
                        f"{ident(x['dir'], x['fn'])}) := by decide +kernel\n" for x in group)
            + "\nend Wave0.P01.Parsed\n")
        group, n, k = [], 0, k + 1

    compared = [x for x in index if only is None or f"{x['dir']}.{x['fn']}" in only]
    for x in compared:
        if n and n + x["directives"] > 2 * MODULE:
            flush()
        group.append(x)
        n += x["directives"]
    flush()
    if only is None:  # the spec's whole list
        def chain(es):
            return "(congr (congrArg List.cons " + ")\n    (congr (congrArg List.cons ".join(es) + ") rfl" + ")" * len(es)

        def low(d):
            return d[0].lower() + d[1:] + "Fns"
        open(os.path.join(base, "ParsedEq", "All.lean"), "w").write(
            "module\n\npublic import Bridge.ProverAsm.StatementX64.Functions\n"
            + "".join(f"public import ProverAsm.Runtime.X64.ParsedEq.M{j}\n" for j in range(k))
            + f"\n/-!\n# The spec's functions are what the assembly says\n\n{head}\n-/\n\npublic section\n\n"
            "namespace Wave0.P01.Parsed\n\nopen ProverAsm.Statement.X64\n\n"
            + "\n".join(f"theorem {low(d)}_eq : {low(d)} = parsed_{d} :=\n    {chain([e for _, e in r])}\n"
                        for d, r in rows.items())
            + "\n/-- **`P01`'s second conjunct**: the pinned spec's functions are those read from the assembly. -/\n"
            "theorem parsed_eq : proverFunctions = parsed :=\n  congrArg List.flatten\n    "
            + chain([f"{low(d)}_eq" for d in rows]) + "\n\nend Wave0.P01.Parsed\n")
    print(f"{len(mods)} modules of directives, {k} of checks, {len(compared)} of {len(index)} functions compared; "
          f"largest function {max(x['directives'] for x in index)} directives")


if __name__ == "__main__":
    main()
