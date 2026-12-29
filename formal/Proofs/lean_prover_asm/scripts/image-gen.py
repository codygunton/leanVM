#!/usr/bin/env python3
"""Writes the objects of the pinned assembly that the entries read, as Lean data.

Usage: image-gen.py [--check | --report FILE]

It writes `ProverAsm/Contract/Prove/ImageObjectsAll.lean` from the pinned assembly (`Bridge/rustc_prover/build.sh`
writes it), `prover-names.txt`, the ingested code's label prefixes and the statement's `stopEntries`. It reads no proof. So
the file is a function of the pinned code. With `--check` it writes nothing and fails when the file is stale.

Git ignores the file, and committed modules import it: run this script, after `Bridge/rustc_prover/pin.sh`, before a
build of the package's default targets.

**What is reached.** The symbols that the code and the data name, closed from each entry point and cut at the
statement's stop entries. It is an upper bound. The objects of `leanvm_prover_execute` go to `runAllObjects`, the
others of `leanvm_prover_prove` to `proveAllObjects`.

**What is written**, for each reached object, also when another list of the image names it:

- each read-only object with bytes only, whole: the constants `.LCPI<n>_<k>`, tables and text. With it, the alignment
  that the instructions need when it is above 1 (`aligns`);
- the jump tables `.LJTI<n>_<m>` of the ingested functions, with their targets under the ingestion's names
  (`.LBB<n>_<k>` is `.L<P>_<k>`, `P` the prefix in the function's ingestion);
- the words of read-only objects that hold a function's address and that an ingested function names (vtables), and the
  objects of `LISTED` whole: the words that hold an address (`slots`) and the bytes beside them (`parts`).

**What is not written**: `FROBENIUS`, an object that only panics name (`used`), an array of addresses of data, a word
of a vtable that is not a function's address (its size and its alignment), an object with addresses or a jump table that
only functions with no ingestion name, and a table of distances between data (`.Lswitch.table.<..>.rel`). `--report`
lists these too. The functions `AWAITED` count as ingested, under the prefixes given there.

The script fails when a constant is less aligned than its readers need, when a constant `.LCPI` is relocated, or when a
jump table holds another word than a block of its function.
"""

import argparse
import collections
import glob
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
FORMAL = os.path.normpath(os.path.join(PKG, "..", ".."))
CODE = os.path.join(FORMAL, "Bridge", "ProverX64V3Clmul", "Code")
INGEST = os.path.join(FORMAL, "Bridge", "rustc_prover", "ingest")
ASM = os.path.join(INGEST, "..", "shim", "asm", "prover-x86v3clmul.s")
OUT = os.path.join(PKG, "ProverAsm", "Contract", "Prove", "ImageObjectsAll.lean")
NAMES = os.path.join(INGEST, "prover-names.txt")
EXECUTE, PROVE = "leanvm_prover_execute", "leanvm_prover_prove"
# Objects with addresses of data, or that `used` takes for a panic's, that the hand-written lists of the image need: an
# address of data, a vtable that no ingested code names, the text of a panic, the search functions for the mount points
# of the control groups, and the tables of slices of `layout_of`.
LISTED = {".Lanon.607ba1a7bd7acfc380732952602b524f.15", ".Lanon.5b0891c04f682e9f79adc2d5f0bf2573.38",
          ".Lanon.8452a034753561ef8dfe2924a1481160.106", ".Lanon.d74135bdccc798679365a46b1d65ca28.479"} | {
              f".Lanon.94652743c5a109e45c8ff487e7f2c5e1.{n}" for n in (224, 236, 249, 253, 266, 283)}
FROBENIUS = "5field6gf2_649FROBENIUS"  # the end of the table's symbol
# functions that `prover-names.txt` does not have yet and whose data a proof will read: symbol -> the ingestion's name.
# A line of `prover-names.txt` for one of them must give the same name.
AWAITED = {"_RNvNtCs2L9M1WNSt1a_8verifier6keccak10weights_of": "KeccakWeightsOf",
           "_RNvNtCsd8h9mZOP97a_3isa6keccak11place_value": "KeccakPlaceValue",
           "_RNvMsa_NtCskADBYZwJmSU_4core3fmtNtB5_9Formatter3pad": "FmtPad",
           "_RNvMsa_NtCskADBYZwJmSU_4core3fmtNtB5_9Formatter12pad_integral": "FmtPadIntegral"}
CHUNK = 32  # the entries of one list literal: a longer one is too deep for the elaborator
LONG = 512  # the bytes of one list literal, for the same reason
WIDTH = 116


def load(name: str, path: str):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


rc = load("rodata_closure", os.path.join(INGEST, "rodata-closure.py"))
sites = load("field_sites", os.path.join(HERE, "field-sites.py"))


def need(ok: bool, text: str) -> None:
    if not ok:
        sys.exit(f"image-gen.py: {text}")


def ingested_prefixes() -> dict[str, str]:
    """The prefix `P` of the local labels `.L<P>_<k>` that the ingestion gives each function."""
    prefix: dict[str, str] = {}
    for path in sorted(glob.glob(os.path.join(CODE, "**", "*.lean"), recursive=True)):
        text = open(path, encoding="utf-8").read()
        for m in re.finditer(r'^ingest_x64_prover(_cut)?((?:\s+"[^"]*")+)', text, re.M):
            a = re.findall(r'"([^"]*)"', m[2])
            p = a[2] if m[1] else a[3]
            need(prefix.setdefault(a[1], p) == p, f"{path}: two prefixes for {a[1]}")
    return prefix


SYMBOL = re.compile(r"\.Lanon\.[0-9a-f]+\.\d+|\.LCPI\d+_\d+|\.LJTI\d+_\d+|\.Lswitch\.table\.[\w.$]+|[A-Za-z_][\w.$]*")
LOCAL_DATA = re.compile(r"\.(Lanon|LCPI|LJTI|Lswitch)")


class Graph:
    """The labels of the assembly, what each names, its line and its data directives."""

    def __init__(self, path: str) -> None:
        self.kind: dict[str, str] = {}
        self.line: dict[str, int] = {}
        self.refs: dict[str, set[str]] = collections.defaultdict(set)
        self.items: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
        self.number: dict[str, int] = {}
        text = open(path, encoding="utf-8", errors="replace").read().split("\n")
        typed = {m.group(1): m.group(2) for l in text if (m := re.match(r"\t\.type\t([^,]+),@(\w+)", l))}
        cur = None
        for n, raw in enumerate(text, 1):
            if raw[:1] not in ("\t", "#", " ", "") and raw.endswith(":"):
                s = raw[:-1]
                if s in typed or LOCAL_DATA.match(s):
                    cur = s
                    self.kind[s], self.line[s] = typed.get(s, "object"), n
                elif cur and (m := re.fullmatch(r"\.Lfunc_begin(\d+)", s)):
                    self.number[cur] = int(m.group(1))
                continue
            if cur is None or raw[:1] != "\t":
                continue
            op, _, arg = raw[1:].partition("\t")
            if op in (".section", ".text", ".data", ".bss"):
                if self.kind[cur] != "function":
                    cur = None
                continue
            if op.startswith(".") and op not in (".quad", ".long", ".zero", ".ascii", ".asciz", ".byte", ".short"):
                continue
            if op.startswith("."):
                self.items[cur].append((op, arg.strip()))
                if op not in (".quad", ".long"):
                    continue
            for m in SYMBOL.finditer(arg):
                self.refs[cur].add(m.group(0))

    def reach(self, root: str, stops: frozenset[str]) -> set[str]:
        seen, todo = {root}, [root]
        while todo:
            for s in self.refs[todo.pop()]:
                if s in self.kind and s not in seen and s not in stops:
                    seen.add(s)
                    todo.append(s)
        return seen


def layout(items: list[tuple[str, str]], labels: dict[str, str], label: str) -> tuple[list[tuple[int, str]],
                                                                                   list[tuple[int, bytes]]]:
    """An object with addresses: the offsets of the 8-byte words that hold a label's address, and the runs of bytes
    between them."""
    words, runs, o = [], [], 0
    for op, arg in items:
        if op == ".quad" and arg in labels:
            words.append((o, arg))
            o += 8
            continue
        if op in (".ascii", ".asciz"):
            b = bytes(arg[1:-1], "utf-8").decode("unicode_escape").encode("latin-1") + b"\0" * (op == ".asciz")
        elif op == ".zero":
            n, _, v = arg.partition(",")
            b = bytes([int(v or "0", 0)]) * int(n)
        elif op in (".quad", ".long", ".short", ".byte"):
            n = {".quad": 8, ".long": 4, ".short": 2, ".byte": 1}[op]
            try:
                b = b"".join((int(v, 0) % 2 ** (8 * n)).to_bytes(n, "little") for v in arg.split(","))
            except ValueError:
                sys.exit(f"image-gen.py: {label}: `{op} {arg}` is no number and no label's address")
        else:
            sys.exit(f"image-gen.py: {label}: directive {op}")
        if runs and runs[-1][0] + len(runs[-1][1]) == o:
            runs[-1] = (runs[-1][0], runs[-1][1] + b)
        else:
            runs.append((o, b))
        o += len(b)
    return words, runs


def wrap(parts: list[str], indent: str, first: str) -> str:
    """`parts` joined by commas, lines at most `WIDTH` characters."""
    lines, cur = [], first
    for i, p in enumerate(parts):
        t = p + (", " if i + 1 < len(parts) else "")
        if len(cur) + len(t.rstrip()) > WIDTH and cur.strip():
            lines.append(cur.rstrip())
            cur = indent
        cur += t
    return "\n".join(lines + [cur])


def symbol(s: str) -> str:
    """The string literal of `s` on its own lines, broken by string gaps."""
    n = WIDTH - 6
    return "\\\n".join(("    \"" if i == 0 else "      ") + s[i:i + n] for i in range(0, len(s), n)) + '"'


def lit_open(s: str, rest: str) -> str:
    """A pair's first part, the literal `s`, and `rest`: on one line when it fits."""
    one = f'  ("{s}"{rest}'
    return one if len(one) + 4 <= WIDTH else f"  ({symbol(s).lstrip()}{rest}"


def joined(names: list[str]) -> str:
    """The sum of the lists `names`, five on a line."""
    return " ++\n    ".join(" ++ ".join(names[i:i + 5]) for i in range(0, len(names), 5))


def chunks(name: str, typ: str, doc: str, rows: list[str]) -> str:
    cs = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)]
    out = [f"/-- {doc}, part {k}. -/\ndef {name}{k} : {typ} := [\n" + ",\n".join(c) + "]\n" for k, c in enumerate(cs)]
    names = [f"{name}{k}" for k in range(len(cs))]
    body = joined(names) or "[]"
    out.append(f"/-- {doc}. -/\ndef {name} : {typ} :=\n  {body}\n")
    return "\n".join(out)


def main() -> None:
    parser = argparse.ArgumentParser(description="Writes the image's objects from the pinned assembly.")
    mode = parser.add_mutually_exclusive_group()  # `--check` writes no file, a report neither
    mode.add_argument("--check", action="store_true", help="fail when the file is stale; write nothing")
    mode.add_argument("--report", metavar="FILE", help="write what is reached, and what is not written")
    args = parser.parse_args()
    need(os.path.isfile(ASM), f"{ASM}: missing (run Bridge/rustc_prover/build.sh)")
    need(sites.sha256(sites.ASM) == sites.pinned_hash(), f"{ASM}: SHA-256 is not the pinned one")
    g, asm = Graph(ASM), rc.Asm(ASM)
    stops = rc.Lean(rc.DEFAULT_LEAN, []).stop_entries()
    prefix = ingested_prefixes()
    ingested = {c[0]: prefix[c[0]] for line in open(NAMES, encoding="utf-8")
                if line.strip() and not line.startswith("#") for c in [line.split()] if c[3] == "1"}
    namers: dict[str, list[str]] = collections.defaultdict(list)
    for d in g.kind:
        for s in g.refs[d] if g.kind[d] != "function" else ():
            namers[s].append(d)
    known: dict[str, bool] = {}

    def used(s: str) -> bool:
        """Whether code names the data `s` for more than a panic, or other data that is `used` names it."""
        if s not in known:
            known[s] = False
            fs = callers.get(s, [])
            lea = all(asm.reads.get(f, {}).get(s, [set()])[0] == {"lea"} for f in fs)
            known[s] = bool(fs) and not (lea and asm.panic_operand(s, fs, stops)) or any(map(used, namers.get(s, [])))
        return known[s]

    exe, prv = g.reach(EXECUTE, stops), g.reach(PROVE, stops)
    readers: dict[str, list[str]] = collections.defaultdict(list)
    for f, name in AWAITED.items():
        if ingested.setdefault(f, name) != name or f not in g.kind:
            sys.exit(f"image-gen.py: AWAITED: {f} is {ingested[f]} in prover-names.txt, or not in the assembly")
    callers: dict[str, list[str]] = collections.defaultdict(list)
    for f, kind in g.kind.items():
        for s in g.refs[f] if kind == "function" else ():
            callers[s].append(f)
            if f in ingested:
                readers[s].append(f)
    by_number = {n: f for f, n in g.number.items()}
    rep, body, counts = [], [], []
    for var, objs, who in (("runAll", exe, "both entries read"), ("proveAll", prv - exe, "only Prove reads")):
        longs, tables, parts, aligns, jumps, slots = [], [], [], [], [], []
        for s in sorted(objs, key=lambda x: g.line[x]):
            if g.kind[s] == "function":
                continue
            fs = sorted(f for f in readers.get(s, []) if f in objs or f in exe)
            every = sorted(f for f in callers.get(s, []) if f in objs or f in exe)
            lineno = g.line[s]
            if s.startswith(".LJTI"):
                n = int(s[5:].split("_")[0])
                f = by_number.get(n)
                if f not in ingested:
                    rep.append(f"{s}\t{lineno}\tno: its function is not ingested")
                    continue
                ts = []
                for op, arg in g.items[s]:
                    m = re.fullmatch(rf"\.LBB{n}_(\d+)-{re.escape(s)}", arg)
                    if op != ".long" or m is None:
                        sys.exit(f"image-gen.py: {s}: `{op} {arg}` is not a block of its function")
                    ts.append(f'".L{ingested[f]}_{m.group(1)}"')
                jumps.append(wrap(ts, "      ", f'  ("{s}", [') + "])")
                rep.append(f"{s}\t{lineno}\tjump table\t{4 * len(ts)}\t{ingested[f]}")
                continue
            who_reads = " ".join(ingested[f] for f in fs)
            d = asm.data.get(s)
            if d is None or s.endswith(FROBENIUS) or s not in LISTED and not used(s):
                why = ("not read-only data" if d is None else "FROBENIUS" if s.endswith(FROBENIUS) else
                       "only panics name it")
                rep.append(f"{s}\t{lineno}\tno: {why}\t{who_reads}")
                continue
            if d["unknown"]:
                if s.startswith(".LCPI"):
                    sys.exit(f"image-gen.py: {s}: relocated data")
                if s.startswith(".Lswitch") and s.endswith(".rel"):
                    rep.append(f"{s}\t{lineno}\tno: distances between data\t{who_reads}")
                    continue
                ws, bs = layout(g.items[s], g.kind, s) if fs or s in LISTED else ([], [])
                if s not in LISTED:  # a vtable: its functions only
                    ws, bs = [w for w in ws if g.kind[w[1]] == "function"], []
                parts += [wrap([str(b) for b in run], "      ", lit_open(s, f", {o}, [")) + "])" for o, run in bs]
                slots += [f"{lit_open(s, f', {o},')}\n{symbol(fn)})" for o, fn in ws]
                rep.append(f"{s}\t{lineno}\t" + (f"addresses\t{len(ws)}" if ws else
                                                 "no: addresses of data, or no ingested function names it") +
                           f"\t{who_reads}")
                continue
            uses = [asm.reads[f][s] for f in every if s in asm.reads.get(f, {})]
            nd = max((u[1] for u in uses), default=1)
            if d["align"] % nd:
                sys.exit(f"image-gen.py: {s}: the code needs alignment {nd}, the assembly gives {d['align']}")
            bs = [str(b) for b in d["bytes"]]
            if len(bs) <= LONG:
                tables.append(wrap(bs, "      ", lit_open(s, ", [")) + "])")
            else:
                cut = [bs[i:i + LONG] for i in range(0, len(bs), LONG)]
                names = [f"{var}Long{len(longs)}Part{i}" for i in range(len(cut))]
                longs.append("\n".join(f"/-- Bytes {i * LONG} to {i * LONG + len(part)} of a table. -/\ndef {name} : "
                                       f"List UInt8 :=\n{wrap(part, '   ', '  [')}]\n"
                                       for i, (name, part) in enumerate(zip(names, cut))))
                tables.append(lit_open(s, ",") + f"\n    {joined(names)})")
            if nd > 1:
                aligns.append(lit_open(s, f", {nd})"))
            rep.append(f"{s}\t{lineno}\tconstant\t{len(d['bytes'])}\talign {nd}\t{who_reads}")
        counts.append((var, len(tables), len(jumps), len(slots)))
        body += longs
        body.append(chunks(f"{var}Tables", "List (Label × List UInt8)", f"The constants that {who}", tables))
        body.append(chunks(f"{var}Parts", "List (Label × Nat × List UInt8)",
                           f"The bytes beside the addresses in the objects that {who}", parts))
        body.append(chunks(f"{var}Aligns", "List (Label × Nat)", f"The alignments of the constants that {who}", aligns))
        body.append(chunks(f"{var}Jumps", "List (Label × List Label)", f"The jump tables that {who}", jumps))
        body.append(chunks(f"{var}Slots", "List (Label × Nat × Label)", f"The addresses in the objects that {who}",
                           slots))
        body.append(f"/-- **The objects that {who}.** -/\n"
                    f"def {var}Objects : Image where\n  tables := {var}Tables\n  parts := {var}Parts\n"
                    f"  aligns := {var}Aligns\n"
                    f"  slots := {var}Slots\n  jumps := {var}Jumps\n")
    n_run, n_prove = (f"{t} tables, {j} jump tables, {w} addresses" for _, t, j, w in counts)
    text = f"""module

public import ProverAsm.Contract.Prove.LoadedImage

/-!
# The objects of the pinned assembly that the entries read

Written by `scripts/image-gen.py` from the pinned assembly. Do not edit. `runAllObjects`: the objects that both entries
read: {n_run}. `proveAllObjects`: the objects that only
Prove reads: {n_prove}. An entry reads an object when a chain of names from
the entry point leads to it, so the lists are an upper bound. Other lists of `proveImageAll` (`ImageListsAll.lean`) name
some of these objects too.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64

@[expose] public section

{chr(10).join(body)}
end

end ProverAsm.Contract.Prove.EntryImage
"""
    if args.report:
        open(args.report, "w", encoding="utf-8").write("\n".join(rep) + "\n")
    for n, line in enumerate(text.split("\n"), 1):
        need(len(line) <= 120, f"{OUT}:{n}: a line is too long: {line}")
    old = open(OUT, encoding="utf-8").read() if os.path.exists(OUT) else None
    if args.check and old != text:
        sys.exit(f"image-gen.py --check: {os.path.relpath(OUT, FORMAL)} is stale (run image-gen.py)")
    if not args.check and old != text:
        open(OUT, "w", encoding="utf-8").write(text)
    print("image-gen.py: " + ("the file is up to date" if args.check else "written") + ": " + "; ".join(
        f"{v}: {t} tables, {j} jump tables, {w} addresses" for v, t, j, w in counts))


if __name__ == "__main__":
    main()
