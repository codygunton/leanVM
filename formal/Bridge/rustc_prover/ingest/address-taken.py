#!/usr/bin/env python3
"""The functions whose address the ingested code of the prover pin takes (`../build.sh` writes the assembly).

Usage: address-taken.py ASM [--report]

`callees.txt` (`gaps.py`) has the functions that the ingested code calls by name. A function can also run without a call
by name: the code takes its address and calls it through a register, or gives it to the library (a vtable, the start
routine of a thread, a destructor). This check finds each function whose address an ingested function takes:

- by an operand that is not the target of a call or a jump (`leaq sym(%rip)`, `movq sym@GOTPCREL(%rip)`);
- through a data object that it names: the functions in its words, and in the objects that its words name, to any depth;
- by `.cfi_personality`, which only an unwinding calls.

Each is ingested itself (`prover-names.txt`), or a symbol of the C library with a line in `callees.txt`, or has a line
in `address-taken.txt`, whose head gives the classes. The check fails on a function without a line and on a line that is
not needed, so that the list stays the exact one.

The class `stop` is not a claim of the list: the script computes it. A run without a stop passes only instructions from
which a path leads to a return or to a loop, and not only to a stop entry (`stopEntries` of
`ProverAsm/Statement/Runtime/Basic.lean`) or to `ud2`. So it reaches from the entry points only what such instructions
name (a call, a jump, an address, a data object), through every function of the assembly. A function that nobody names
there is `stop`. The search counts more runs than there are: an indirect jump may return, each branch may go both ways,
and each address that is taken may be called. It assumes that a call through a register returns or ends the run.

`--report` prints each function with its class and the instructions that take its address.
"""

import collections
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = os.path.join(HERE, "prover-names.txt")
CALLEES = os.path.join(HERE, "callees.txt")
LISTED = os.path.join(HERE, "address-taken.txt")
STATEMENT = os.path.join(HERE, "..", "..", "ProverAsm")
PROOFS = os.path.join(HERE, "..", "..", "..", "Proofs", "lean_prover_asm")
STOPS = os.path.join(STATEMENT, "Statement", "Runtime", "Basic.lean")
ENTRIES = ("leanvm_prover_prove", "leanvm_prover_execute")
CLASSES = ("stop", "never", "exit", "premise", "contract", "data")
NAMED = ("exit", "premise", "contract")  # the classes whose line names a definition

LABEL = re.compile(r"([A-Za-z_.$][\w.$]*):")
SECTION = re.compile(r"\s*\.(?:section\s+\"?([^,\"\s]+)|(text|data|bss)\b)")
WORDS = re.compile(r"\s*\.(?:quad|8byte|long|4byte|int|word|short|2byte)\s+(.*)")
SYMBOL = re.compile(r"(?<![%\w.$])(\.?[A-Za-z_][\w.$]*)(@[A-Za-z]+)?")
PREFIX = re.compile(r"(?:(?:lock|rep|repe|repz|repne|repnz|data16|notrack|rex64)\s+)+")
TLS = ("@TLSLD", "@TLSGD", "@DTPOFF", "@TPOFF", "@GOTTPOFF")

Ins = collections.namedtuple("Ins", "line label op args")
# The instruction's index, whether it is a call by name, the symbol, the data object that holds it.
Ref = collections.namedtuple("Ref", "at call target via")


class Asm:
    """The functions of the assembly, each with its instructions and labels, and the symbols in each data object."""

    def __init__(self, lines):
        self.code: dict[str, list[Ins]] = {}
        self.data: dict[str, list[str]] = {}
        self.personality: dict[str, str] = {}
        self.closures: dict[str, set[str]] = {}
        section, fn, open_data = ".text", None, []
        sized = {m[1] for l in lines if (m := re.match(r"\s*\.size\s+([\w.$]+),", l))}
        for n, raw in enumerate(lines, 1):
            line = raw.split("#", 1)[0].rstrip()
            if m := SECTION.match(line):
                section, open_data = m[1] or "." + m[2], []
            elif section.startswith(".text"):
                if m := LABEL.match(line):
                    if not m[1].startswith(".L"):
                        fn = m[1]
                        self.code[fn] = []
                    if fn:
                        self.code[fn].append(Ins(n, m[1], "", ""))
                elif m := re.match(r"\s*\.cfi_personality\s+\d+,\s*(\S+)", line):
                    self.personality[fn] = m[1]
                elif line.startswith("\t") and not line.startswith("\t."):
                    op, _, args = PREFIX.sub("", line.strip()).replace("\t", " ").partition(" ")
                    self.code[fn].append(Ins(n, None, op, args.strip()))
            elif not section.startswith((".debug", ".gcc_except_table", ".note", ".comment")):
                if m := LABEL.match(line):
                    # An object with a size lasts up to its `.size`, past a label inside it; another, to the next label.
                    open_data = [d for d in open_data if d in sized] + [m[1]]
                    self.data.setdefault(m[1], [])
                elif m := re.match(r"\s*\.size\s+([\w.$]+),", line):
                    open_data = [d for d in open_data if d != m[1]]
                elif m := WORDS.match(line):
                    symbols = [s for s, _ in SYMBOL.findall(m[1])]
                    if symbols and not open_data:
                        sys.exit(f"address-taken.py: line {n}: a word of no data object")
                    for d in open_data:
                        self.data[d] += symbols
        self.blocks = {i.label for body in self.code.values() for i in body if i.label}

    def names(self, d: str) -> set[str]:
        """The functions, and the symbols that the assembly does not define, that the data object `d` leads to."""
        if d not in self.closures:
            seen, todo, out = {d}, [d], set()
            while todo:
                for s in self.data[todo.pop()]:
                    if s in self.data:
                        if s not in seen:
                            seen.add(s)
                            todo.append(s)
                    elif s in self.code or s not in self.blocks:
                        out.add(s)
            self.closures[d] = out
        return self.closures[d]

    def refs(self, fn: str) -> list[Ref]:
        """What the instructions of `fn` name."""
        out = []
        for k, i in enumerate(self.code[fn]):
            branch = i.op.startswith(("call", "j"))
            for s, suffix in SYMBOL.findall(i.args):
                if s in self.data:
                    out += [Ref(k, False, t, s) for t in self.names(s)]
                elif s in self.code or not (s in self.blocks or s.startswith(".L") or suffix in TLS):
                    out.append(Ref(k, branch and (not i.args.startswith("*") or suffix == "@GOTPCREL"), s, None))
        return out


def target(args: str) -> str | None:
    """The symbol that a call or a jump names, `None` through a register or memory."""
    if args.startswith("*") and "@GOTPCREL" not in args:
        return None
    return args.lstrip("*").split("@", 1)[0]


def flow(body: list[Ins], stops: set[str], endless: set[str]) -> list[tuple[list[int], bool, bool]]:
    """For each instruction: its successors, whether it may return, whether the run may go on for ever in its callee."""
    at = {i.label: k for k, i in enumerate(body) if i.label}
    out = []
    for k, i in enumerate(body):
        after = [k + 1] if k + 1 < len(body) else []
        if i.label:
            out.append((after, False, False))
        elif i.op in ("ud2", "hlt"):
            out.append(([], False, False))
        elif i.op.startswith("ret"):
            out.append(([], True, False))
        elif i.op.startswith("call"):
            t = target(i.args)
            out.append(([] if t in stops or t in endless else after, False, t in endless))
        elif i.op in ("jmp", "jmpq"):
            t = target(i.args)
            out.append(([at[t]], False, False) if t in at else ([], t not in stops and t not in endless, t in endless))
        elif i.op.startswith("j"):
            out.append((after + [at[i.args]], False, False) if i.args in at else (after, True, False))
        else:
            out.append((after, False, False))
    return out


def returns(edges) -> bool:
    """Whether a path from the first instruction returns."""
    seen, todo = set(), [0]
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            if edges[k][1]:
                return True
            todo += edges[k][0]
    return False


def stopping(edges) -> list[bool]:
    """For each instruction, whether every path from it ends at a stop entry: none returns, and none has a loop."""
    state, result = [0] * len(edges), [False] * len(edges)
    for first in range(len(edges)):
        if state[first]:
            continue
        state[first], result[first] = 1, not (edges[first][1] or edges[first][2])
        stack = [(first, iter(edges[first][0]))]
        while stack:
            k, after = stack[-1]
            for j in after:
                if not state[j]:
                    state[j], result[j] = 1, not (edges[j][1] or edges[j][2])
                    stack.append((j, iter(edges[j][0])))
                    break
                if state[j] == 1 or not result[j]:
                    result[k] = False
            else:
                stack.pop()
                state[k] = 2
                if stack and not result[k]:
                    result[stack[-1][0]] = False
    return result


def stop_functions(asm: Asm, entries: set[str]) -> tuple[set[str], dict[str, list[bool]]]:
    """The functions of which every call ends the run, from the stop entries on, and `stopping` of each function."""
    stops, endless, ends = set(entries), set(), {}
    users = collections.defaultdict(set)
    for f, body in asm.code.items():
        for i in body:
            if i.op.startswith(("call", "j")) and (t := target(i.args)):
                users[t].add(f)
    todo = set(asm.code)
    while todo:
        changed = set()
        for f in todo - stops - endless:
            if not returns(flow(asm.code[f], stops, endless)):
                endless.add(f)
                changed.add(f)
        for f in todo - stops | endless:
            ends[f] = stopping(flow(asm.code[f], stops, endless - {f}))
            if ends[f][0]:
                stops.add(f)
                endless.discard(f)
                changed.add(f)
        todo = {u for f in changed for u in users[f]}
    for f in entries & asm.code.keys():
        ends[f] = [True] * len(asm.code[f])
    return stops, ends


def reached(asm: Asm, refs: dict[str, list[Ref]], ends: dict[str, list[bool]]) -> set[str]:
    """What a run without a stop can reach from the entry points, by the rule of this file's head."""
    seen, todo = set(), list(ENTRIES)
    while todo:
        f = todo.pop()
        if f not in seen:
            seen.add(f)
            todo += [r.target for r in refs.get(f, ()) if not ends[f][r.at]]
    return seen


def read_list(path: str) -> list[list[str]]:
    with open(path, encoding="utf-8") as f:
        return [l.split(None, 2) for l in f if l.strip() and not l.startswith("#")]


def definitions() -> set[str]:
    """The names of the definitions and structures of the statement and of the package's proofs."""
    out = set()
    for top in (STATEMENT, PROOFS):
        for root, dirs, files in os.walk(top):
            dirs[:] = [d for d in dirs if d != ".lake"]
            for f in files:
                if f.endswith(".lean"):
                    with open(os.path.join(root, f), encoding="utf-8") as h:
                        out |= {n.rsplit(".", 1)[-1] for n in re.findall(
                            r"^(?:@\[[^\]]*\] )?(?:public )?(?:def|abbrev|structure) ([^\s:({\[]+)", h.read(), re.M)}
    return out


def taken(asm: Asm, ingested: set[str], stop_entries: set[str]) -> dict[str, tuple[bool, list[str]]]:
    """Each function outside `ingested` whose address `ingested` code takes: whether it is `stop`, and the sites."""
    refs = {f: asm.refs(f) for f in asm.code}
    _, ends = stop_functions(asm, stop_entries)
    live = reached(asm, refs, ends)
    sites = collections.defaultdict(list)
    for f in sorted(ingested):
        for r in refs[f]:
            if not r.call and r.target not in ingested:
                sites[r.target].append(f"{asm.code[f][r.at].line} {f}{' by ' + r.via if r.via else ''}")
        if f in asm.personality:
            p = asm.personality[f]
            for t in asm.names(p) if p in asm.data else {p}:
                sites[t].append(f"{asm.code[f][0].line} {f} by .cfi_personality")
    return {t: (t not in live, s) for t, s in sites.items()}


def check(found: dict[str, tuple[bool, list[str]]], lines: list[list[str]], callees: set[str], defined: set[str],
          code) -> list[str]:
    """The errors of `address-taken.txt`'s `lines` against the addresses `found`."""
    errors, listed = [], {}
    for line in lines:
        sym, cls, rest = (line + ["", ""])[:3]
        if sym in listed:
            errors.append(f"{sym}: twice")
        listed[sym] = cls
        if cls not in CLASSES:
            errors.append(f"{sym}: no class `{cls}`")
        elif cls in NAMED:
            name, _, reason = rest.strip().partition(" ")
            if name not in defined:
                errors.append(f"{sym}: `{name}` is not a definition of the statement or the proofs")
            if cls != "contract" and not reason:
                errors.append(f"{sym}: `{cls}` takes a reason")
        elif cls != "stop" and not rest.strip():
            errors.append(f"{sym}: `{cls}` takes a reason")
    for sym, (stop, sites) in sorted(found.items()):
        if sym not in listed:
            if sym in code or sym not in callees:
                errors.append(f"{sym}: an ingested function takes its address (line {sites[0]}), and it is neither "
                              f"ingested nor in address-taken.txt{'; its class is `stop`' if stop else ''}")
        elif sym not in code and sym in callees:
            errors.append(f"{sym}: in callees.txt already")
        elif stop != (listed[sym] == "stop"):
            errors.append(f"{sym}: `{listed[sym]}`, but a run without a stop "
                          + ("does not reach it: `stop`" if stop else "may reach it"))
    errors += [f"{sym}: in address-taken.txt, but ingested or its address not taken by ingested code"
               for sym in sorted(listed.keys() - found.keys())]
    return errors


def read_stops() -> set[str]:
    with open(STOPS, encoding="utf-8") as f:
        m = re.search(r"^def stopEntries : List Label := \[(.*?)\]", f.read(), re.M | re.S)
    if not m:
        sys.exit(f"address-taken.py: no stopEntries in {STOPS}")
    return set(re.findall(r'"([^"]+)"', m[1]))


def main() -> None:
    args = sys.argv[1:]
    report = "--report" in args
    args = [a for a in args if a != "--report"]
    if len(args) != 1:
        sys.exit("usage: address-taken.py ASM [--report]")
    with open(args[0], encoding="utf-8") as f:
        asm = Asm(f.read().split("\n"))
    ingested = {l[0] for l in read_list(NAMES) if l[2].split()[1] == "1"}
    missing = (ingested | set(ENTRIES)) - asm.code.keys()
    if missing:
        sys.exit(f"address-taken.py: not in the assembly: {', '.join(sorted(missing))}")
    found = taken(asm, ingested, read_stops())
    lines = read_list(LISTED)
    if report:
        cls = {l[0]: l[1] for l in lines}
        for sym, (stop, sites) in sorted(found.items()):
            print(f"{cls.get(sym, 'callees.txt')}\t{sym}\t" + "\t".join(sites))
    errors = check(found, lines, {l[0] for l in read_list(CALLEES)}, definitions(), asm.code)
    for e in errors:
        print(f"address-taken.txt: {e}", file=sys.stderr)
    if errors:
        sys.exit(f"address-taken.txt: {len(errors)} errors")
    count = collections.Counter(l[1] for l in lines)
    print(f"address-taken.txt: {len(lines)} symbols ({', '.join(f'{n} {c}' for c, n in count.most_common())}): each whose "
          "address the ingested code takes, that is not ingested and that callees.txt does not have", file=sys.stderr)


if __name__ == "__main__":
    main()
