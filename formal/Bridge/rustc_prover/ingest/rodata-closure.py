#!/usr/bin/env python3
"""The read-only data each prover function reads, its closure over direct calls, and a check against the Lean tables.

Usage: rodata-closure.py ASM [--lean DIR] MODE
  MODE is one of
    --functions            each function with the labels it reads, as TSV (function, label, kind, align, mnemonics)
    --closure SYMBOL       the labels read in the closure of SYMBOL (a symbol, or a unique suffix or substring of one), as markdown
    --check CONFIG [--out FILE] [--tables DUMP]
                           per contract of CONFIG (`rodata-contracts.json`): the labels read in its entry's closure that the
                           Lean table lists it states (`TablesAt`) lack, and the alignment mismatches against `tableAlign`

A function reads a label `.LCPI<n>_<k>`, `.Lanon.<hash>.<k>`, `.Lswitch.table.<fn>` or a named read-only object (a symbol `.type`d `@object` in a
`.rodata*` section, such as `gf2_64::FROBENIUS`) by naming it `(%rip)`: a `load` when an instruction
takes it as a memory operand, a `lea` when it only takes its address (a table indexed afterwards, a panic string). The
alignment an instruction needs of the label: 32 for `vmovdqa`/`vmovaps`/`vmovapd` on a `ymm`, 16 on an `xmm` and for a
legacy SSE instruction with an `xmm` and a memory operand (not a scalar or unaligned move), 64 on a `zmm`, else 1. A
label's data is classed `const` (numbers, in a `.rodata*` section), `str` (`.ascii`/`.asciz` of UTF-8 text: a message;
`.ascii` of other bytes, such as Keccak's round constants, is `data`, read data like `const`) or `reloc` (holds
relocations, `.data.rel.ro*`: panic locations, vtables). A label only `lea`d, of any class, is not listed but counted when
it is a panic's operand: on every path through its function from each `lea`, the register is overwritten before any use,
or the path reaches a call or jump to a stop entry (`stopEntries`) before any return or other call (a panic's format
template or argument). Any other label read is data and must be listed, or, a `str` or `reloc` label only `lea`d, be
among the config's `unstated` (a gap the report shows, the contracts' statements to close).

The closure follows `callq SYM` and `jmp SYM` to a function defined in the assembly, and stops (does not enter) at the
runtime's stop entries (`stopEntries`) and the symbols of the runtime's contracts (`Statement/Runtime/*.lean`). A call
through the GOT
(`callq *SYM@GOTPCREL(%rip)`), an indirect call and a call to a symbol the assembly does not define stop there: the
runtime's. `--fnptr` also follows a function whose address a `lea` takes (a closure or a function pointer).

The Lean side: `def <name> ... : List (Label × List UInt8) := ...` in `Statement/**/*.lean` (a table list's labels are
its string literals, its label constants and the lists it names), and `tableAlign`'s two lists in `Statement/Tables.lean`.

With `--tables DUMP` (the output of `lake exe dump-tables`, `Proofs/lean_prover_asm/cli/DumpTables.lean`: list, label,
`tableAlign`, byte count, bytes in hex, per line) the table lists and their alignments are the Lean values, and every
table the config names is compared byte for byte with the assembly's data under its label (`.byte`, `.short`, `.long`,
`.quad`, `.zero`, `.ascii`, up to the next label or section): a wrong size or byte makes the contract's precondition
false at the real call site. A table whose data is relocated (`.quad SYMBOL`) cannot be compared and is reported.

`--check` also compares each `TableVtable` of the Statement (`def <name> : TableVtable where …`) with the assembly:
the field `f` (but `vtable`) names the function whose relocation the vtable at the label `vtable` holds at the offset
`table<F>` (a `def table<F> : Nat := <n>`, `f` capitalized), within the vtable's `.size`; a mismatch fails the check
(with `--fail-on-missing`), so the `VtableSlotAt`s the contracts state from these structures are the pinned image's.

A config entry has `name`, an entry (`entry` a symbol, `entry_def` a Lean `Label` definition, or `entry_match` a unique
suffix or substring), `tables` (list names), and optionally `rcat` (the contract states the round constants, `RcAt`,
which stand for `keccakFTables`), `lines` (a fragment: only the entry's reads and calls at these assembly lines, a
`[first, last]` pair or a list of them for a fragment whose blocks are not contiguous, the closure of its callees
whole), `assumes` (callees, as `entry_match` keys, whose own contracts the contract's proof
takes as hypotheses: the closure stops at them, and their read-only data is their contracts'; for a `clean` contract each
must be the entry of a whole-function contract of the config (else MISSING) that is `clean` (else OUT OF SCOPE) and
passes, with its own `assumes` (else FAILING); the report lists each), `vtables` (Lean `List (Label × Label)` lists of
`dyn Fn` vtables, each `(vtable, trampoline)`: the contract states their labels, and `--fail-on-missing` fails when the
relocation at a vtable's `call` slot, `vtableCall` of `Statement/Runtime/Pool.lean`, is not the trampoline the list
names), `labels` (Lean `Label`
definitions the contract states other than in a list, such as a vtable's slot), `lean` (directories outside
`Statement/` holding the contract's definitions, relative to this script), `clean` (`--fail-on-missing` fails when it
has a missing label or an alignment mismatch), `direct_reads_required` (`--fail-on-missing` fails when a label the entry
function itself reads, not a callee, is neither stated, nor a panic operand with the entry as its reader, nor an
`unstated` gap, or has an alignment mismatch: for an entry that is not `clean`, whose callees' reads are not its own;
`assumes` does not exempt a direct read, and it does not make the entry `clean`) and `note`; `clean` and
`direct_reads_required` are `true` or `false`, any other value fails. The config's `unstated` groups (`class`, `note`, `labels`) are
the `str` and `reloc` labels the contracts read, address only and not as a panic's operand, and do not state yet:
`--fail-on-missing` also fails when one is no longer such a label of any contract.

A contract that states a label's alignment itself (a `(addrOf l).toNat % 16 = 0` beside its bytes, outside `tableAlign`)
has it in the config's `stated_align` entries (`label`, `align`, `note`), one per label. A stated label's alignment is
then the larger of its `tableAlign` and its entry's, and like `tableAlign`'s it is checked against the assembly (the
label's section and the `.p2align`/`.balign` before it): `--fail-on-missing` fails on an entry whose alignment the
assembly does not give, and on an entry no contract both reads and states any more. The `lean` directories' `Label`
and list definitions join the Statement's.

`--check` also takes every label `tableAlign` lists, read by a contract or not, and `--fail-on-missing` fails when its
alignment is not a consequence of the assembly: the last `.p2align` of its section, the bytes emitted since, and in a
mergeable section (flag `M`) the entry size, as a linker moves each entry of one on its own. What is not known gives 1: a
section entered with no `.p2align` yet, a directive or an instruction whose size this script does not know, a `.p2align`
that may skip. It fails too when the source of `tableAlign` is not its lists of label literals, or when an alignment of
the dump is not the one its source gives.
The readers are checked too, over every function of the assembly: `--fail-on-missing` fails when an instruction needs
more of a listed label, or of a label of the config's `constants`, than `tableAlign` gives it. A listed label whose
readers all need less is only reported: a callee may load through its address, and the assembly gives the alignment.
With `--tables` the check also fails on a label of a list of the dump that no contract states (its `tables`, `rcat` or
`labels`): a table-specific omission. Without `--tables`, `--fail-on-missing` fails.

Jump tables: the dump's `@jt` lines (joined to it from `lake env lean --run cli/DumpJumpTables.lean`, `rodata.sh`) are the
relative jump tables (`.long .LBB<n>_<k>-.LJTI<n>_<m>`) the proofs state as hypotheses, each with its targets in order,
as the Lean values (`RelJtAt`, `HintsJtAt`, `ProgramNew.JumpTablesOk`, `JTEntryAt`, `DecodeOp.TableAt`,
`JumpTableAt`, `WalkMem.JtAt`, `SegRun.SegJtAt`). A target `.L<Fn>_<k>` (the ingest's renaming) is the
block `.LBB<n>_<k>` of the function `Fn` names in `prover-names.txt`, `n` its `.Lfunc_begin<n>`; a target `.LBB<n>_<k>`
is itself. `--check` fails when a table is not exactly once in the assembly or not exactly once in the dump, when a
target is not a block of the table's function, and when the assembly's entries are not the Lean's targets in order,
repeats included (an entry missing, an extra one, a reordering, a different target; the report names the first entry
that differs). It also fails on a `.LJTI` label that the dump's scan of the elaborated declarations
(`@jtlabel`) or a string literal in the Lean sources under `JT_SOURCES` names, no `@jt` line states and the config does
not list as unstated (the literals are a cross-check, not the set of tables). The config's `jump_tables` entries
(`label`, `note`) must be exactly the labels the Lean states, each once, without `targets`: the targets are the Lean's.

The dump's `@jtrelro` lines are the jump tables of the image's list `proverRelro`, whose generator writes the targets
from the assembly: they are compared with it as the `@jt` lines are, but state nothing for a proof. Each must have an
`@jt` line of the same label or an entry of the config's `unstated_jump_tables`, never both: a table whose targets no
proof of this tree states. An entry has `label`; `function`, the function (as `prover-names.txt` names it) whose table
it is; `owner`, who owes the proof; `named_in`, the Lean files under `JT_SOURCES` that name the label, `proverRelro`'s
own aside, relative to `formal/`; and `note`. `--check` fails when an entry is not in `proverRelro`, when a proof
states its table, when the function is not the label's, when the owner is empty and when `named_in` is not the files
that name it, so a proof that starts to use a table must state it or change its entry. It also fails when a table a
proof states is not in `proverRelro`.
"""

import argparse
import collections
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_LEAN = os.path.join(HERE, "..", "..", "ProverAsm", "Statement")

LABEL = re.compile(r"(\.L(?:CPI\d+_\d+|anon\.[0-9a-f]+\.\d+|switch\.table\.[A-Za-z0-9_$.]+?))(?:[+-]\d+)?\(%rip\)")
# A name that starts with `_R`, not the `_R…` inside another name (`.Lswitch.table._R…`).
FUNC_REF = re.compile(r"(?<![\w.$])(_R[A-Za-z0-9_$.]+)(?:[+-]\d+)?\(%rip\)")
VEC = re.compile(r"%([xyz])mm\d+")
ALIGNED_MOVES = {"vmovdqa", "vmovaps", "vmovapd", "vmovdqa32", "vmovdqa64", "vmovntdqa"}
# A legacy SSE mnemonic that takes a memory operand without needing 16-byte alignment.
UNALIGNED = re.compile(
    r"^(movdqu|movups|movupd|movq|movd|movss|movsd|movlps|movhps|movlpd|movhpd|lddqu|cvt.*|pinsr.*|pextr.*|"
    r"pmov[sz]x.*|ucomis[sd]|comis[sd]|.*[sp]?s[sd]|pbroadcast.*|movddup|insertps|extractps|roundss|roundsd)$")
ALIGN_NEEDS = {"x": 16, "y": 32, "z": 64}
INT_WIDTH = {".byte": 1, ".short": 2, ".value": 2, ".word": 2, ".2byte": 2, ".long": 4, ".int": 4, ".4byte": 4,
             ".quad": 8, ".8byte": 8}
# The directives that emit no byte in the current section.
NO_BYTES = re.compile(r"^\.(type|size|globl|local|weak|hidden|protected|internal|set|file|ident|cfi_\w+|addrsig(_sym)?)$")


# A 64-bit register's names, the names whose write sets all of it, the System V argument and caller-saved registers.
_GP = {"rax": ("eax", "ax", "al", "ah"), "rbx": ("ebx", "bx", "bl", "bh"), "rcx": ("ecx", "cx", "cl", "ch"),
       "rdx": ("edx", "dx", "dl", "dh"), "rsi": ("esi", "si", "sil"), "rdi": ("edi", "di", "dil"),
       "rbp": ("ebp", "bp", "bpl"), "rsp": ("esp", "sp", "spl")}
_GP.update({f"r{k}": (f"r{k}d", f"r{k}w", f"r{k}b") for k in range(8, 16)})
REG_NAMES = {r: (r,) + al for r, al in _GP.items()}
WRITE64 = {r: (r, al[0]) for r, al in _GP.items()}
ARG_REGS = {"rdi", "rsi", "rdx", "rcx", "r8", "r9"}
CALLER_SAVED = ARG_REGS | {"rax", "r10", "r11"}


def reg64(op: str) -> str | None:
    """The 64-bit register a register operand names, or `None`."""
    return next((r for r, ns in REG_NAMES.items() if op.lstrip("%") in ns), None) if op.startswith("%") else None


def split_ops(arg: str) -> list[str]:
    """An instruction's operands, split at the commas outside parentheses."""
    out, depth, cur = [], 0, ""
    for ch in arg:
        if ch == "," and depth == 0:
            out.append(cur)
            cur = ""
            continue
        depth += ch == "("
        depth -= ch == ")"
        cur += ch
    return out + [cur] if cur.strip() else out


def ascii_bytes(op: str, arg: str) -> bytes:
    """The bytes an `.ascii`, `.asciz` or `.string` emits."""
    s = bytes(arg.strip()[1:-1], "utf-8").decode("unicode_escape").encode("latin-1", "replace")
    return s + (b"\0" if op != ".ascii" else b"")


def emitted(op: str, arg: str) -> int | None:
    """The number of bytes a directive emits in the current section, `None` when not known."""
    if op in INT_WIDTH:
        return INT_WIDTH[op] * len(split_ops(arg))
    if op == ".zero" and arg.split(",")[0].strip().isdigit():
        return int(arg.split(",")[0])
    if op in (".ascii", ".asciz", ".string"):
        return len(ascii_bytes(op, arg))
    return 0 if NO_BYTES.match(op) else None


def is_text(bs: bytes) -> bool:
    """The bytes are UTF-8 text: printable, or tab, newline, carriage return."""
    try:
        t = bs.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return all(ch.isprintable() or ch in "\t\n\r" for ch in t)


def need(mnemonic: str, ops: str) -> int:
    """The alignment the instruction needs of its memory operand."""
    widths = [ALIGN_NEEDS[w] for w in VEC.findall(ops)]
    if not widths:
        return 1
    if mnemonic in ALIGNED_MOVES:
        return max(widths)
    if not mnemonic.startswith("v") and "x" in VEC.findall(ops) and not UNALIGNED.match(mnemonic):
        return 16
    return 1


class Asm:
    """The functions (their label reads and calls) and the data labels of one assembly file."""

    def __init__(self, path: str) -> None:
        self.path = path
        # function -> {label -> [kinds set, need, mnemonics set]}
        self.reads: dict[str, dict[str, list]] = {}
        # direct calls and jumps: function -> callee -> lines
        self.calls: dict[str, dict[str, list[int]]] = collections.defaultdict(lambda: collections.defaultdict(list))
        # functions whose address a lea takes: function -> function -> lines
        self.fnptrs: dict[str, dict[str, list[int]]] = collections.defaultdict(lambda: collections.defaultdict(list))
        self.stops: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
        # each function's instructions (mnemonic, operands) and its local labels' positions among them
        self.code: dict[str, list[tuple[str, str]]] = collections.defaultdict(list)
        self.locals: dict[str, dict[str, int]] = collections.defaultdict(dict)
        # the `lea`s of each label: (function, label) -> [(position, destination register)]
        self.leas: dict[tuple[str, str], list[tuple[int, str | None]]] = collections.defaultdict(list)
        self.line: dict[str, int] = {}
        # data label -> dict(align, bytes, size, section, cls)
        self.data: dict[str, dict] = {}
        # symbols `.type`d `@object`, and the `_R…(%rip)` operands of each function, kept until the objects are known
        self.objects: set[str] = set()
        self.symrefs: dict[str, list] = collections.defaultdict(list)
        self._parse(path)
        for func, refs in self.symrefs.items():
            for sym, kind, nd, op, n in refs:
                if sym in self.data:
                    r = self.reads[func].setdefault(sym, [set(), 1, set(), []])
                    r[0].add(kind)
                    r[1] = max(r[1], nd)
                    r[2].add(op)
                    r[3].append(n)

    def _parse(self, path: str) -> None:
        func = None
        section = ""
        align = 1  # the last `.p2align` of the section (1 when not known), with `off` the bytes emitted since it
        off = 0
        entry = 0  # the entry size of a mergeable section, 0 in another one
        label = None
        with open(path, encoding="utf-8", errors="replace") as f:
            for n, raw in enumerate(f, 1):
                line = raw.rstrip("\n")
                if not line:
                    continue
                if line[0] == "\t":
                    parts = line[1:].split("\t", 1)
                    op = parts[0]
                    arg = parts[1] if len(parts) > 1 else ""
                    if op == ".section":
                        fields = arg.split(",")
                        section = fields[0].strip('"')
                        align, off = 1, 0
                        entry = 0
                        if len(fields) > 1 and "M" in fields[1]:
                            entry = int(fields[3]) if len(fields) > 3 and fields[3].strip().isdigit() else 1
                        func = None if not section.startswith(".text") else func
                        label = None
                    elif op in (".text", ".data", ".bss"):
                        section = op
                        align, off, entry = 1, 0, 0
                        label = None
                    elif op in (".p2align", ".balign", ".align"):
                        fields = arg.split(",")
                        v = int(fields[0])
                        # a third operand bounds the padding: the assembler may then not align at all
                        align = 1 if len(fields) > 2 else 1 << v if op == ".p2align" else v
                        off = 0
                    elif op == ".type":
                        sym, _, kind = arg.partition(",")
                        if kind.strip() == "@function":
                            func = sym.strip()
                            self.reads.setdefault(func, {})
                            self.line[func] = n
                        elif kind.strip() == "@object":
                            self.objects.add(sym.strip())
                    elif op == ".size" and label is not None and not arg.startswith(".Lfunc"):
                        sym, _, sz = arg.partition(",")
                        if sym.strip() == label and sz.strip().isdigit():
                            self.data[label]["size"] = int(sz)
                    elif op.startswith("."):
                        if label is not None:
                            self._data_directive(label, op, arg)
                        size = emitted(op, arg)
                        align, off = (align, off + size) if size is not None else (1, 0)
                    else:
                        align, off = 1, 0  # an instruction
                    if func is not None and section.startswith(".text") and not op.startswith("."):
                        self._insn(func, op, arg, n)
                    continue
                if func is not None and line.startswith(".LBB") and line.endswith(":"):
                    self.locals[func][line[:-1]] = len(self.code[func])
                    continue
                if line[0] == "." and line.startswith((".LBB", ".Lfunc", ".Ltmp", ".Lcfi", ".Lexception")):
                    continue
                if line.endswith(":") and not line.startswith("#"):
                    name = line[:-1]
                    if name.startswith((".LCPI", ".Lanon.", ".Lswitch.table.")) or (name in self.objects and section.startswith((".rodata", ".data.rel.ro"))):
                        label = name
                        # LLVM aligns the first constant of a run; the next ones sit after the bytes before them
                        eff = min(align, off & -off) if off else align
                        # a linker may move an entry of a mergeable section to any multiple of the entry size
                        eff = min(eff, entry & -entry) if entry else eff
                        self.data[name] = dict(align=eff, bytes=bytearray(), unknown=False, size=None,
                                               section=section, cls="const", line=n,
                                               obj=not name.startswith(".L"))
                        if section.startswith(".data.rel.ro"):
                            self.data[name]["cls"] = "reloc"
                    else:
                        label = None

    def _data_directive(self, label: str, op: str, arg: str) -> None:
        d = self.data[label]
        b = d["bytes"]
        try:
            if op == ".zero":
                cnt, _, val = arg.partition(",")
                b.extend([int(val, 0) & 0xFF if val else 0] * int(cnt))
            elif op == ".byte":
                b.extend(int(v, 0) & 0xFF for v in arg.split(","))
            elif op in (".short", ".value", ".word", ".2byte", ".long", ".int", ".4byte", ".quad", ".8byte"):
                width = INT_WIDTH[op]
                for v in arg.split(","):
                    try:
                        b.extend((int(v.strip(), 0) & ((1 << 8 * width) - 1)).to_bytes(width, "little"))
                    except ValueError:
                        # a symbol operand: a relocation, kept by its offset (a vtable's slot) with zero bytes in
                        # its place so that the offsets after it stay right
                        d.setdefault("relocs", {})[len(b)] = v.strip()
                        b.extend(bytes(width))
                        d["unknown"] = True
                        d["cls"] = "reloc"
            elif op in (".ascii", ".asciz", ".string"):
                s = ascii_bytes(".ascii", arg)
                # a named object's bytes, and bytes that are not text, are data the compiler printed as a string
                if not d["obj"] and d["cls"] in ("const", "str"):
                    d["cls"] = "str" if is_text(s) and (d["cls"] == "str" or not b) else "data"
                b.extend(s + (b"\0" if op != ".ascii" else b""))
        except ValueError:
            d["unknown"] = True  # a symbol operand: a relocation
            d["cls"] = "reloc"

    def _insn(self, func: str, op: str, arg: str, n: int) -> None:
        pos = len(self.code[func])
        self.code[func].append((op, arg.strip()))
        if op in ("callq", "call", "jmp", "jmpq") or op.startswith("j"):
            target = arg.strip()
            if target.startswith("_R") and "@" not in target and not target.startswith("*"):
                if op in ("callq", "call", "jmp", "jmpq"):
                    self.calls[func][target].append(n)
            elif op in ("callq", "call", "jmpq", "jmp") and not target.startswith(".L"):
                self.stops[func][("got" if "@GOT" in target or "@PLT" in target else "indirect")
                                 if target.startswith("*") or "@" in target else "extern"] += 1
        for m in LABEL.finditer(arg):
            kind = "lea" if op.startswith("lea") else "load"
            if kind == "lea":
                self.leas[(func, m.group(1))].append((pos, reg64(arg.rsplit(",", 1)[-1].strip())))
            r = self.reads[func].setdefault(m.group(1), [set(), 1, set(), []])
            r[0].add(kind)
            r[1] = max(r[1], need(op, arg))
            r[2].add(op)
            r[3].append(n)
        for m in FUNC_REF.finditer(arg):
            self.symrefs[func].append((m.group(1), "lea" if op.startswith("lea") else "load", need(op, arg), op, n))
        if op.startswith("lea"):
            m = FUNC_REF.search(arg)
            if m:
                self.fnptrs[func][m.group(1)].append(n)

    def panic_operand(self, lab: str, readers: list[str], panics: frozenset[str]) -> bool:
        """Every `lea` of `lab` in `readers` is a panic's argument: on every path through its function the register
        it loads is overwritten before any use, or reaches (itself or the value it was used for) a call or jump to a
        stop entry before any return or other call."""
        sites = [(f, p, r) for f in readers for p, r in self.leas.get((f, lab), [])]
        return bool(sites) and len(sites) == sum(len(self.reads[f][lab][3]) for f in readers) and all(
            r is not None and self._dead_or_stop(f, p + 1, r, panics) for f, p, r in sites)

    def _dead_or_stop(self, f: str, start: int, r: str, panics: frozenset[str]) -> bool:
        """Every path from `start` reaches a stop entry, or overwrites `r` before any use; once `r` is used (its value
        escapes), only a stop entry ends the path well: a return, another call or a jump out fails."""
        code, locs, names = self.code[f], self.locals[f], REG_NAMES[r]
        todo, seen = [(start, False)], set()
        while todo:
            i, esc = todo.pop()
            while (i, esc) not in seen:
                seen.add((i, esc))
                if i >= len(code):
                    return False
                op, arg = code[i]
                if op in ("callq", "call", "jmp", "jmpq") and arg in panics:
                    break
                if op == "ud2":
                    break
                if op in ("ret", "retq"):
                    if esc or r == "rax":
                        return False
                    break
                if op in ("callq", "call"):
                    if esc or r in ARG_REGS:
                        return False
                    if r in CALLER_SAVED:
                        break
                    i += 1
                    continue
                if op.startswith("j"):
                    if arg not in locs:
                        return False  # a tail call or an indirect jump
                    if op in ("jmp", "jmpq"):
                        i = locs[arg]
                        continue
                    todo.append((locs[arg], esc))
                    i += 1
                    continue
                if not esc:
                    ops = [o.strip() for o in split_ops(arg)]
                    used = [o for o in ops if any(re.search(rf"%{n}\b", o) for n in names)]
                    if used:
                        if len(used) == 1 and used[0] == ops[-1] and used[0][1:] in WRITE64[r] and (
                                op.startswith(("mov", "lea")) or (op.startswith("xor") and ops[0] == ops[-1])):
                            break
                        esc = True
                i += 1
        return True

    def resolve(self, key: str) -> str:
        if key in self.reads:
            return key
        hits = [f for f in self.reads if f.endswith(key)] or [f for f in self.reads if key in f]
        if len(hits) != 1:
            raise SystemExit(f"{key!r}: {len(hits)} functions match" + "".join(f"\n  {h}" for h in hits[:5]))
        return hits[0]

    def closure(self, entry: str, fnptr: bool = False, stops: frozenset[str] = frozenset(),
                lines: list[tuple[int, int]] | None = None) -> tuple[list[str], set[str]]:
        """The functions reachable from `entry`, and the stop functions met (not entered). With `lines`, only the
        calls of `entry` inside those ranges of assembly lines count."""
        def inside(ls: list[int]) -> bool:
            return lines is None or any(a <= l <= b for l in ls for a, b in lines)

        seen = {entry}
        met: set[str] = set()
        todo = [entry]
        while todo:
            f = todo.pop()
            edges = dict(self.calls.get(f, {}))
            if fnptr:
                edges.update(self.fnptrs.get(f, {}))
            for g, ls in edges.items():
                if f == entry and not inside(ls):
                    continue
                if g in stops:
                    met.add(g)
                elif g in self.reads and g not in seen:
                    seen.add(g)
                    todo.append(g)
        return sorted(seen, key=lambda s: self.line[s]), met

    def labels_of(self, funcs: list[str], entry: str | None = None,
                  lines: list[tuple[int, int]] | None = None) -> dict[str, dict]:
        """label -> kinds, the greatest alignment needed, mnemonics, readers; `entry`'s reads only inside `lines`."""
        out: dict[str, dict] = {}
        for f in funcs:
            for lab, (kinds, nd, mns, ls) in self.reads[f].items():
                if f == entry and lines is not None and not any(a <= l <= b for l in ls for a, b in lines):
                    continue
                o = out.setdefault(lab, dict(kinds=set(), need=1, mns=set(), readers=[]))
                o["kinds"] |= kinds
                o["need"] = max(o["need"], nd)
                o["mns"] |= mns
                o["readers"].append(f)
        return out


# Lean side ---------------------------------------------------------------------------------------------------

DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:abbrev|def)\s+(\w+)", re.M)
BLOCK_END = re.compile(r"^(?:/--|/-!|-/|def |abbrev |theorem |lemma |structure |inductive |instance |end\b|namespace |"
                       r"section\b|variable|open |@\[|#|set_option|attribute|macro|syntax|notation)", re.M)


class Lean:
    def __init__(self, root: str, extra: list[str] = ()) -> None:
        self.consts: dict[str, str] = {}  # `def n : Label := "…"`
        self.nats: dict[str, int] = {}  # `def n : Nat := <literal>`
        self.vtables: dict[str, dict[str, str]] = {}  # `def n : TableVtable where f := …`: field -> literal or name
        self.pairs: dict[str, str] = {}  # `def n : List (Label × Label) := …`: its right-hand side
        self.lists: dict[str, dict] = {}  # name -> labels, other lists, file
        self.align: dict[int, set[str]] = {}
        self.root = root
        self.dump: dict[str, list[tuple[str, int, bytes]]] = {}
        # the dump's jump tables: (hypothesis, table label, targets in order), and its `.LJTI` literals: label -> decl
        self.jts: list[tuple[str, str, list[str]]] = []
        self.jt_labels: dict[str, str] = {}
        # the jump tables of the image's list `proverRelro`, as `jts`
        self.relro_jts: list[tuple[str, str, list[str]]] = []
        self._stops: frozenset[str] | None = None
        for r in [root, *extra]:
            files = []
            for dp, _, fs in os.walk(r):
                files += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
            if not files:
                raise SystemExit(f"no Lean files under {r}")
            for p in sorted(files):
                self._file(p, os.path.relpath(p, root))
        self._table_align(os.path.join(root, "Tables.lean"))

    @staticmethod
    def _strip(text: str) -> str:
        text = re.sub(r"/-.*?-/", lambda m: " " * 0, text, flags=re.S)
        return re.sub(r"--[^\n]*", "", text)

    def _file(self, path: str, rel: str) -> None:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        code = self._strip(text)
        for m in DEF.finditer(code):
            name = m.group(1)
            end = BLOCK_END.search(code, m.end())
            body = code[m.start():end.start() if end else len(code)]
            sig, _, rhs = body.partition(":=")
            if not rhs:
                continue
            sig_flat = " ".join(sig.split())
            if re.search(r":\s*Nat\s*$", sig_flat) and re.fullmatch(r"\s*\d+\s*", rhs):
                self.nats[name] = int(rhs)
            if re.search(r":\s*Label\s*$", sig_flat):
                lit = re.search(r'"([^"]*)"', rhs)
                if lit:
                    self.consts[name] = lit.group(1)
            elif "List (Label × List UInt8)" in sig_flat and "(" not in sig_flat.split(name, 1)[1].split(":")[0]:
                self.lists[name] = dict(rhs=rhs, file=rel)
            elif re.search(r":\s*List \(Label × Label\)\s*$", sig_flat):
                self.pairs[name] = rhs
        for m in re.finditer(r"^def\s+(\w+)\s*:\s*TableVtable\s+where(.*?)(?=^\S)", code + "\n.", re.M | re.S):
            self.vtables[m.group(1)] = dict(re.findall(r'(\w+)\s*:=\s*("[^"]*"|\w+)', m.group(2)))

    def label(self, v: str) -> str:
        """A field's label: a string literal's text, or the `Label` constant it names."""
        return v[1:-1] if v.startswith('"') else self.consts.get(v, v)

    def vtable_list(self, name: str) -> list[tuple[str, str]]:
        """The `(vtable, trampoline)` pairs of the Lean list `name`, a literal list of pairs."""
        pair = r'\(\s*("[^"]*"|\w+)\s*,\s*("[^"]*"|\w+)\s*\)'
        rhs = self.pairs.get(name)
        if rhs is None or re.sub(r"[\s,\[\]]", "", re.sub(pair, "", rhs)):
            raise SystemExit(f"Lean vtable list {name!r} (a literal `List (Label × Label)`) not found")
        return [(self.label(vt), self.label(tramp)) for vt, tramp in re.findall(pair, rhs)]

    def _table_align(self, path: str) -> None:
        """`tableAlign`'s lists, in the order of its tests: its source must be nothing else, so that no alignment it
        gives is left out of the check."""
        with open(path, encoding="utf-8") as f:
            text = self._strip(f.read())
        m = re.search(r"def tableAlign \(l : Label\) : Nat :=(.*?)(?=\n\S|\Z)", text, re.S)
        body = m.group(1) if m else ""
        branch = r'if\s+l\s*∈\s*\[(\s*"[^"]*"(?:\s*,\s*"[^"]*")*\s*)\]\s*then\s+(\d+)\s+else\s+'
        if not re.fullmatch(rf"\s*(?:{branch})+1\s*", body):
            raise SystemExit(f"{path}: `tableAlign` is not a chain of `if l ∈ [labels] then n else`, ending in 1")
        self.align = {}
        for lst, n in re.findall(branch, body):
            if int(n) in self.align:
                raise SystemExit(f"{path}: `tableAlign` has two lists for {n}")
            self.align[int(n)] = set(re.findall(r'"([^"]*)"', lst))

    def source_align(self, label: str) -> int:
        """`tableAlign` of the label, from its source."""
        return next((n for n, ls in self.align.items() if label in ls), 1)

    def stop_entries(self) -> frozenset[str]:
        """`stopEntries` (`Runtime/Basic.lean`): the entries that do not return."""
        with open(os.path.join(self.root, "Runtime", "Basic.lean"), encoding="utf-8") as h:
            m = re.search(r"def stopEntries.*?\]", self._strip(h.read()), re.S)
        return frozenset(re.findall(r'"([^"]+)"', m.group(0))) if m else frozenset()

    def stops(self) -> frozenset[str]:
        """The functions the closure stops at: `stopEntries` (`Runtime/Basic.lean`) and the symbols of the runtime's
        contracts (`Runtime/*.lean`)."""
        if self._stops is None:
            found: set[str] = set()
            rt = os.path.join(self.root, "Runtime")
            for f in sorted(os.listdir(rt)):
                with open(os.path.join(rt, f), encoding="utf-8") as h:
                    code = self._strip(h.read())
                found |= set(re.findall(r'"(_R[A-Za-z0-9_]+)"', code))
                m = re.search(r"def stopEntries.*?\]", code, re.S)
                if m:
                    found |= set(re.findall(r'"([^"]+)"', m.group(0)))
            self._stops = frozenset(found)
        return self._stops

    def load_dump(self, path: str) -> None:
        with open(path, encoding="utf-8") as f:
            for i, line in enumerate(f, 1):
                if not line.strip():
                    continue
                fields = line.rstrip("\n").split("\t")
                want = {"@jt": 5, "@jtrelro": 5, "@jtlabel": 3}.get(fields[0], 5)
                jt = fields[0] in ("@jt", "@jtrelro")
                if len(fields) != want or (want == 5 and not jt and not (
                        fields[2].isdigit() and fields[3].isdigit()
                        and re.fullmatch(r"(?:[0-9a-f]{2})*", fields[4]))) or (
                        jt and not fields[3].isdigit()):
                    raise SystemExit(f"dump line {i}: {line.rstrip()}: not a dump record")
                if jt:
                    kind, src, label, n, ts = fields
                    targets = ts.split(" ") if ts else []
                    if len(targets) != int(n):
                        raise SystemExit(f"{path}: jump table {label} ({src}): {n} targets but {len(targets)} listed")
                    (self.jts if kind == "@jt" else self.relro_jts).append((src, label, targets))
                    continue
                if fields[0] == "@jtlabel":
                    _, label, src = fields
                    self.jt_labels.setdefault(label, src)
                    continue
                name, label, align, size, hx = fields
                data = bytes.fromhex(hx)
                if len(data) != int(size):
                    raise SystemExit(f"{path}: {name} {label}: {size} bytes but {len(data)} in hex")
                self.dump.setdefault(name, []).append((label, int(align), data))

    def table_align(self, label: str) -> int:
        for entries in self.dump.values():
            for lab, al, _ in entries:
                if lab == label:
                    return al
        return self.source_align(label)

    def labels(self, name: str, seen: set[str] | None = None) -> set[str]:
        if name in self.dump:
            return {lab for lab, _, _ in self.dump[name]}
        if self.dump:
            raise SystemExit(f"Lean table list {name!r} is not in the dump of dump-tables (add it to DumpTables.lean)")
        seen = seen if seen is not None else set()
        if name in seen:
            return set()
        if name not in self.lists:
            raise SystemExit(f"Lean table list {name!r} not found")
        seen.add(name)
        rhs = self.lists[name]["rhs"]
        out = set(re.findall(r'"(\.L[^"]*)"', rhs))
        for w in re.findall(r"[\w.]+", rhs):
            w = w.split(".")[-1]
            if w in self.consts:
                out.add(self.consts[w])
            elif w in self.lists and w != name:
                out |= self.labels(w, seen)
        return out


# Reports -----------------------------------------------------------------------------------------------------

def hexbytes(d: dict, cap: int = 32) -> str:
    b = bytes(d["bytes"])
    s = b[:cap].hex()
    return ("<reloc> " if d["unknown"] else "") + s + ("…" if len(b) > cap else "")


def label_row(asm: Asm, lab: str, info: dict) -> str:
    d = asm.data.get(lab)
    meta = (f"align {d['align']}, {len(d['bytes'])}B `{hexbytes(d)}`, {d['cls']}" if d
            else "no data in the assembly")
    return f"`{lab}` {'+'.join(sorted(info['kinds']))}, needs {info['need']}, {meta}; `{' '.join(sorted(info['mns']))}`"


def mode_functions(asm: Asm) -> None:
    for f, labs in asm.reads.items():
        for lab, (kinds, nd, mns, _) in sorted(labs.items()):
            print(f"{f}\t{lab}\t{'+'.join(sorted(kinds))}\t{nd}\t{' '.join(sorted(mns))}\t"
                  f"{asm.data[lab]['align'] if lab in asm.data else '?'}\t{hexbytes(asm.data[lab]) if lab in asm.data else ''}")


def mode_closure(asm: Asm, lean: Lean, key: str, fnptr: bool) -> None:
    entry = asm.resolve(key)
    fs, met = asm.closure(entry, fnptr, lean.stops())
    labs = asm.labels_of(fs)
    print(f"# Closure of `{entry}`\n\n{len(fs)} functions, {len(labs)} labels read, {len(met)} stop functions met.\n")
    for lab, info in sorted(labs.items()):
        print(f"- {label_row(asm, lab, info)}")


def check_one(asm: Asm, lean: Lean, c: dict, fnptr: bool, unstated: set[str],
              stated_align: dict[str, int]) -> tuple[str, dict]:
    if "entry" in c:
        entry = asm.resolve(c["entry"])
    elif "entry_match" in c:
        entry = asm.resolve(c["entry_match"])
    else:
        entry = asm.resolve(lean.consts[c["entry_def"]])
    frag = None
    if "lines" in c:
        ls = c["lines"]
        frag = [tuple(r) for r in ls] if ls and isinstance(ls[0], list) else [tuple(ls)]
    assumed = frozenset(asm.resolve(a) for a in c.get("assumes", []))
    fs, met = asm.closure(entry, fnptr, lean.stops() | assumed, frag)
    labs = asm.labels_of(fs, entry, frag)
    # the labels read only through the assumed callees: their entries', out of this contract's scope
    via_assumed = sorted(set(asm.labels_of(asm.closure(entry, fnptr, lean.stops(), frag)[0], entry, frag)) - set(labs)
                         ) if assumed else []
    panics = lean.stop_entries()
    stated: set[str] = lean.labels("keccakFTables") if c.get("rcat") else set()
    for name in c["tables"]:
        stated |= lean.labels(name)
    stated |= {lean.consts[name] for name in c.get("labels", [])}
    stated |= {vt for name in c.get("vtables", []) for vt, _ in lean.vtable_list(name)}
    missing, addr_only, mism, underalign, gaps, aligned = classify(asm, lean, labs, stated, stated_align, unstated,
                                                                  panics)
    # `direct_reads_required`: the entry function's own reads alone (reader the entry, not a callee), classified alike
    dmissing, dmism = [], []
    if c.get("direct_reads_required") is True:
        own = asm.labels_of([entry], entry, frag)
        dmissing, _, dmism, _, _, _ = classify(asm, lean, own, stated, stated_align, unstated, panics)
    unread = sorted(stated - set(labs))
    res = dict(met=len(met), entry=entry, funcs=len(fs), labels=len(labs), missing=missing, mism=mism,
               under=underalign, unread=unread, gaps=gaps, aligned=aligned, clean=c.get("clean") is True,
               stated=stated, assumed=sorted(assumed), whole=frag is None,
               direct=c.get("direct_reads_required") is True, dmissing=dmissing, dmism=dmism)
    out = [f"## {c['name']}", "", f"- entry `{entry}`; closure {len(fs)} functions, {len(labs)} labels read; "
           f"{len(met)} stop functions met"]
    if frag:
        out.append("- fragment: the entry's reads and calls at assembly lines "
                   f"{', '.join(f'{a} to {b}' for a, b in frag)} only")
    if assumed:
        out.append(f"- callees whose own contracts it assumes (not entered): "
                   + ", ".join(f"`{short(a)}`" for a in sorted(assumed)))
        out.append(f"- read only through those callees (their entries' scope, not this one's): {len(via_assumed)}")
    out.append(f"- Lean lists: {', '.join(f'`{t}`' for t in c['tables']) or 'none'}"
               f"{' and the round constants (`RcAt`)' if c.get('rcat') else ''}"
               f"{''.join(f', `{n}`' for n in c.get('labels', []) + c.get('vtables', []))} ({len(stated)} labels)")
    if c.get("note"):
        out.append(f"- note: {c['note']}")
    out.append(f"- **missing from the lists: {len(missing)}**; panic operands (not listed): {dict(addr_only)}")
    for lab in missing:
        out.append(f"  - {label_row(asm, lab, labs[lab])}; read in `{short(labs[lab]['readers'][0])}`")
    if res["direct"]:
        out.append(f"- **direct reads required** (`direct_reads_required`, not closure: the entry stays "
                   f"{'clean' if res['clean'] else 'not clean'}): {len(dmissing)} direct reads not stated"
                   + "".join(f", `{lab}`" for lab in dmissing) + f"; {len(dmism)} alignment mismatches"
                   + "".join(f", `{lab}` needs {nd}, stated {al}" for lab, nd, al in dmism))
    out.append(f"- not stated yet (`unstated`): {len(gaps)}" + (": " + ", ".join(f"`{g}`" for g in gaps) if gaps else ""))
    if aligned:
        out.append(f"- alignment stated by the contract (`stated_align`): " + ", ".join(
            f"`{lab}` {stated_align[lab]}" for lab in aligned))
    out.append(f"- **alignment mismatches (needed > stated alignment): {len(mism)}**")
    for lab, nd, ta in mism:
        out.append(f"  - `{lab}` needs {nd}, stated {ta}; {label_row(asm, lab, labs[lab])}")
    out.append(f"- stated alignment above the assembly's `.p2align`: {len(underalign)}")
    for lab, ta, pa in underalign:
        out.append(f"  - `{lab}` stated {ta}, `.p2align` {pa}")
    out.append(f"- listed but not read in the closure: {len(unread)}"
               + (": " + ", ".join(f"`{u}`" for u in unread) if unread else ""))
    out.append("")
    return "\n".join(out), res


def check_assumes(results: list[tuple[dict, dict]]) -> tuple[list[str], list[str]]:
    """Each `assumes` callee of a clean contract has a whole-function entry of its own (else it is MISSING), marked
    clean (else it is OUT OF SCOPE) and passing, its own assumed callees included (else it FAILS)."""
    by_entry: dict[str, list[tuple[dict, dict]]] = collections.defaultdict(list)
    for c, r in results:
        if r["whole"]:
            by_entry[r["entry"]].append((c, r))
    passing: dict[str, bool] = {}

    def passes(sym: str, stack: tuple[str, ...]) -> bool:
        if sym in passing:
            return passing[sym]
        if sym in stack:
            return False  # a cycle of assumptions proves nothing
        ok = bool(by_entry.get(sym)) and all(
            r["clean"] and not r["missing"] and not r["mism"] and all(passes(a, stack + (sym,)) for a in r["assumed"])
            for _, r in by_entry[sym])
        passing[sym] = ok
        return ok

    lines, bad = [], []
    for c, r in results:
        for a in r["assumed"]:
            entries = by_entry.get(a, [])
            if not entries:
                state = "MISSING: no whole-function contract entry of its own"
            elif not all(e[1]["clean"] for e in entries):
                state = ("OUT OF SCOPE: its entry " + ", ".join(f"`{e[0]['name']}`" for e in entries if not e[1]["clean"])
                         + " is deliberately not clean")
            elif not passes(a, ()):
                state = "FAILING: its entry, or a callee it assumes, does not pass"
            else:
                state = "covered: its entry " + ", ".join(f"`{e[0]['name']}`" for e in entries) + " passes"
            lines.append(f"- `{c['name']}` assumes `{short(a)}`: {state}")
            if r["clean"] and not state.startswith("covered"):
                bad.append(f"{c['name']}: assumed callee {short(a)}: {state}")
    return lines, bad


def classify(asm: Asm, lean: Lean, labs: dict[str, dict], stated: set[str], stated_align: dict[str, int],
             unstated: set[str], panics: frozenset[str]) -> tuple[list, collections.Counter, list, list, list, list]:
    """The labels `labs` reads, against what the contract states: missing, panic operands (by class), alignment
    mismatches, stated alignments above the assembly's, `unstated` gaps and labels with a `stated_align`."""
    missing, addr_only, mism, underalign, gaps, aligned = [], collections.Counter(), [], [], [], []
    for lab, info in sorted(labs.items(), key=lambda kv: asm.data.get(kv[0], {}).get("line", 0)):
        d = asm.data.get(lab)
        cls = d["cls"] if d else "?"
        if lab in stated:
            al = max(lean.table_align(lab), stated_align.get(lab, 1))
            if lab in stated_align:
                aligned.append(lab)
            if info["need"] > al:
                mism.append((lab, info["need"], al))
            if d and al > d["align"]:
                underalign.append((lab, al, d["align"]))
            continue
        if info["kinds"] == {"lea"} and asm.panic_operand(lab, info["readers"], panics):
            addr_only[cls] += 1
            continue
        if info["kinds"] == {"lea"} and cls in ("str", "reloc") and lab in unstated:
            gaps.append(lab)
            continue
        missing.append(lab)
    return missing, addr_only, mism, underalign, gaps, aligned


def short(sym: str, n: int = 90) -> str:
    return sym if len(sym) <= n else sym[:n] + "…"


def check_bytes(asm: Asm, lean: Lean, names: list[str]) -> tuple[list[str], list[str]]:
    """The lines of the byte comparison of the lists `names` with the assembly's data, and the mismatches among them."""
    lines, bad, seen = [], [], set()
    for name in names:
        for lab, _, want in lean.dump[name]:
            if (name, lab) in seen:
                continue
            seen.add((name, lab))
            d = asm.data.get(lab)
            if d is None:
                msg = f"`{name}` `{lab}`: no data under the label in the assembly"
            elif d["unknown"]:
                lines.append(f"- `{name}` `{lab}`: relocated data, not comparable")
                continue
            else:
                got = bytes(d["bytes"])
                if got == want:
                    lines.append(f"- `{name}` `{lab}`: {len(want)} bytes equal")
                    continue
                at = next((i for i in range(min(len(got), len(want))) if got[i] != want[i]), min(len(got), len(want)))
                msg = (f"`{name}` `{lab}`: Lean {len(want)} bytes `{want[:48].hex()}`, assembly {len(got)} bytes "
                       f"`{got[:48].hex()}`, first difference at byte {at}")
            lines.append(f"- **MISMATCH** {msg}")
            bad.append(msg)
    return lines, bad


def check_table_align(asm: Asm, lean: Lean, constants: list[str]) -> tuple[list[str], list[str]]:
    """Every alignment `tableAlign` lists against the one the assembly gives the label, and the dump's against it; and
    for the listed labels and the config's `constants`, `tableAlign` against what the instructions that read them need."""
    lines, bad = [], []
    listed = set().union(*lean.align.values())
    needs: dict[str, int] = collections.Counter()
    for reads in asm.reads.values():
        for lab, (_, nd, _, _) in reads.items():
            needs[lab] = max(needs[lab], nd)
    for lab in sorted(listed | set(constants)):
        if needs[lab] > lean.source_align(lab):
            bad.append(f"`tableAlign` `{lab}`: {lean.source_align(lab)}, an instruction that reads it needs {needs[lab]}")
    loose = [lab for lab in sorted(listed) if needs[lab] < lean.source_align(lab)]
    for lab in sorted(listed):
        want, d = lean.source_align(lab), asm.data.get(lab)
        if d is None:
            bad.append(f"`tableAlign` `{lab}`: no data under the label in the assembly")
        elif d["align"] % want:
            bad.append(f"`tableAlign` `{lab}`: {want}, the assembly gives {d['align']} "
                       f"(section `{d['section']}`, line {d['line']})")
        else:
            lines.append(f"- `{lab}`: {want}, the assembly gives {d['align']}")
    for lab, al in sorted({(lab, al) for entries in lean.dump.values() for lab, al, _ in entries}):
        if al != lean.source_align(lab):
            bad.append(f"`tableAlign` `{lab}`: {al} in the dump, {lean.source_align(lab)} in the source")
    return [f"{len(lines)} labels, {len(bad)} failures.", "",
            f"No instruction needs the alignment listed for: {', '.join(f'`{lab}`' for lab in loose) or 'none'}.", ""
            ] + [f"- **MISMATCH** {b}" for b in bad] + lines, bad


JT_LITERAL = re.compile(r'"(\.LJTI\d+_\d+)"')
# The Lean sources whose `.LJTI` literals `source_jt_labels` cross-checks against the dump, relative to this script.
JT_SOURCES = ["../../ProverAsm", "../../../Proofs/lean_prover_asm"]
# The file of `proverRelro`, relative to `formal/` (`JT_ROOT`).
JT_ROOT = "../../.."
RELRO_FILE = "Bridge/ProverAsm/StatementX64/Rodata.lean"


def function_numbers(asm_path: str, names_path: str) -> dict[str, int]:
    """The ingest's name of each function (`prover-names.txt`: symbol, name) -> its number `n` in the assembly (the
    `.Lfunc_begin<n>` after its `symbol:`), so that `.L<Name>_<k>` names the block `.LBB<n>_<k>`."""
    sym_n: dict[str, int] = {}
    prev = None
    with open(asm_path, encoding="utf-8", errors="replace") as f:
        for raw in f:
            ln = raw.strip()
            if not ln:
                continue
            m = re.fullmatch(r"\.Lfunc_begin(\d+):", ln)
            if m and prev is not None and prev.endswith(":"):
                sym_n[prev[:-1]] = int(m.group(1))
            prev = ln
    out: dict[str, int] = {}
    with open(names_path, encoding="utf-8") as f:
        for ln in f:
            parts = ln.split()
            if len(parts) >= 2 and not ln.startswith("#") and parts[0] in sym_n:
                out[parts[1]] = sym_n[parts[0]]
    return out


def source_jt_labels(dirs: list[str]) -> dict[str, dict[str, int]]:
    """Each string literal `".LJTI<n>_<m>"` in the `.lean` files under `dirs` -> the files that name it (relative to
    `formal/`), each with its first line. Not the set of jump tables the Lean states (the dump's is): only a cross-check
    that no module the dump does not import names one."""
    out: dict[str, dict[str, int]] = {}
    root = os.path.normpath(os.path.join(HERE, JT_ROOT))
    for d in dirs:
        for dp, dns, fs in os.walk(d):
            dns[:] = sorted(x for x in dns if x != ".lake")
            for fn in sorted(fs):
                if not fn.endswith(".lean"):
                    continue
                p = os.path.join(dp, fn)
                with open(p, encoding="utf-8") as f:
                    for i, ln in enumerate(f, 1):
                        for m in JT_LITERAL.finditer(ln):
                            out.setdefault(m.group(1), {}).setdefault(os.path.relpath(p, root), i)
    return out


def check_jump_tables(asm: Asm, lean: Lean, config: list[dict], unstated: list[dict], names: dict[str, int],
                      source: dict[str, dict[str, int]]) -> tuple[list[str], list[str]]:
    """Each jump table the Lean states (the dump's `@jt` lines) and each of the image's list (`@jtrelro`) against the
    assembly's entries, in order; every `.LJTI` label the Lean names (the list's, the dump's `@jtlabel` lines, and the
    sources' literals) stated by a `@jt` line or listed in `unstated`, not both; and the config's `jump_tables` labels
    exactly the Lean's."""
    with open(asm.path, encoding="utf-8", errors="replace") as f:
        text = [ln.strip() for ln in f]
    starts = collections.defaultdict(list)
    for i, ln in enumerate(text):
        if ln.startswith(".LJTI") and ln.endswith(":"):
            starts[ln[:-1]].append(i)
    lines, bad = [], []

    def fail(msg: str) -> None:
        lines.append(f"- **MISMATCH** {msg}")
        bad.append(msg)

    def block(label: str) -> tuple[int, int] | None:
        m = re.fullmatch(r"\.LBB(\d+)_(\d+)", label)
        if m:
            return int(m.group(1)), int(m.group(2))
        fn, _, k = label[2:].rpartition("_") if label.startswith(".L") else ("", "", "")
        return (names[fn], int(k)) if fn in names and k.isdigit() else None

    stated = {lab for _, lab, _ in lean.jts}
    listed = {lab for _, lab, _ in lean.relro_jts}
    excused = {t.get("label") for t in unstated}
    if not listed:
        fail("no jump table of `proverRelro` in the dump (its `@jtrelro` lines)")
    for lab, k in sorted(collections.Counter(lab for _, lab, _ in lean.jts).items()):
        if k > 1:
            fail(f"`{lab}`: stated by {k} jump-table hypotheses of the dump, not one")
    for lab, k in sorted(collections.Counter(lab for _, lab, _ in lean.relro_jts).items()):
        if k > 1:
            fail(f"`{lab}`: {k} entries of `proverRelro`, not one")
    for src, lab, targets in lean.jts + lean.relro_jts:
        m = re.fullmatch(r"\.LJTI(\d+)_\d+", lab)
        if m is None or len(starts.get(lab, [])) != 1:
            fail(f"`{lab}` ({src}): {len(starts.get(lab, []))} jump tables under the label in the assembly, not one")
            continue
        n = int(m.group(1))
        want = [block(t) for t in targets]
        unknown = [t for t, b in zip(targets, want) if b is None or b[0] != n]
        if unknown:
            fail(f"`{lab}` ({src}): Lean targets not blocks of function {n}: {', '.join(unknown)}")
            continue
        got = []
        for ln in text[starts[lab][0] + 1:]:
            e = re.fullmatch(r"\.long\s+\.LBB(\d+)_(\d+)-" + re.escape(lab), ln)
            if e is None:
                break
            got.append((int(e.group(1)), int(e.group(2))))
        if got == want:
            lines.append(f"- `{lab}` ({src}): {len(got)} targets equal")
            continue
        show = lambda bs: " ".join(f"{a}_{b}" if a != n else str(b) for a, b in bs)
        kind = ("entries missing" if len(got) < len(want) else "extra entries" if len(got) > len(want)
                else "entries reordered" if sorted(got) == sorted(want) else "different targets")
        at = next((i for i, (a, b) in enumerate(zip(want, got)) if a != b), min(len(want), len(got)))
        fail(f"`{lab}` ({src}): {kind}, first difference at entry {at}: Lean [{show(want)}], assembly [{show(got)}]")
    for lab in sorted(stated - listed):
        fail(f"`{lab}`: a jump table the proofs state, not in `proverRelro`")
    for lab in sorted(listed - stated - excused):
        fail(f"`{lab}`: a jump table of `proverRelro`, but no jump-table hypothesis of the dump states its targets and "
             f"config `unstated_jump_tables` does not list it")
    for lab, src in sorted(lean.jt_labels.items()):
        if lab not in stated | listed | excused:
            fail(f"`{lab}`: named by `{src}`, but no jump-table hypothesis of the dump states its targets")
    for lab, files in sorted(source.items()):
        if lab not in stated | listed | excused:
            where = "{}:{}".format(*min(files.items()))
            fail(f"`{lab}`: named at {where}, but no jump-table hypothesis of the dump states its targets "
                 f"(add its module to DumpJumpTables.lean's roots)")
    for lab, k in sorted(collections.Counter(str(t.get("label")) for t in unstated).items()):
        if k > 1:
            fail(f"config `unstated_jump_tables` lists `{lab}` {k} times")
    for t in unstated:
        lab, before = str(t.get("label")), len(bad)
        at = f"config `unstated_jump_tables` `{lab}`"
        if set(t) != {"label", "function", "owner", "named_in", "note"}:
            fail(f"{at}: its fields are not `label`, `function`, `owner`, `named_in` and `note`")
            continue
        if lab in stated:
            fail(f"{at}: a jump-table hypothesis of the dump states its targets (move it to `jump_tables`)")
        if lab not in listed:
            fail(f"{at}: not a jump table of `proverRelro` (drop it)")
        m = re.fullmatch(r"\.LJTI(\d+)_\d+", lab)
        if m is None or names.get(t["function"]) != int(m.group(1)):
            fail(f"{at}: not a table of the function `{t['function']}`")
        if not t["owner"].strip():
            fail(f"{at}: no owner")
        used = sorted(set(source.get(lab, {})) - {RELRO_FILE})
        if used != sorted(t["named_in"]):
            fail(f"{at}: `named_in` is {sorted(t['named_in'])}, the files that name it are {used}")
        if len(bad) == before:
            lines.append(f"- `{lab}` of `{t['function']}`: **no proof of this tree states its targets**; "
                         f"owner: {t['owner']}")
    seen: set[str] = set()
    for t in config:
        lab = t["label"]
        if "targets" in t:
            fail(f"config `jump_tables` `{lab}`: has `targets`; the targets are the Lean's (DumpJumpTables.lean)")
        if lab in seen:
            fail(f"config `jump_tables` lists `{lab}` twice")
        seen.add(lab)
        if lab not in stated:
            fail(f"config `jump_tables` `{lab}`: no jump-table hypothesis of the Lean states it (drop it)")
    for lab in sorted(stated - seen):
        fail(f"`{lab}`: a jump table the Lean states, with no config `jump_tables` entry")
    return lines, bad


def check_list_coverage(lean: Lean, stated: set[str]) -> tuple[list[str], list[str]]:
    """Every label of every list the dump holds stated by some contract (its lists, `rcat`, `labels`)."""
    lines, bad = [], []
    for name in sorted(lean.dump):
        miss = sorted({lab for lab, _, _ in lean.dump[name]} - stated)
        if miss:
            msg = f"Lean list `{name}`: labels no contract entry states (table-specific omission): {', '.join(miss)}"
            lines.append(f"- **OMISSION** {msg}")
            bad.append(msg)
        else:
            lines.append(f"- `{name}`: every label stated by a contract")
    return lines, bad


def check_vtables(asm: Asm, lean: Lean) -> tuple[list[str], list[str]]:
    """The lines of the check of the Lean `TableVtable`s (`Statement/Build/X64.lean`) against the assembly's vtables,
    and the mismatches among them: each field `f` but `vtable` names the function at the slot `table<F>` (a `Nat`
    constant, `f` capitalized: `nCommitted` at `tableNCommitted`) of the vtable at the label `vtable`, which the
    assembly's relocation at that offset must name, the slot within the vtable's `.size`. A `VtableSlotAt` the
    contracts state from these structures is then the pinned image's, not trusted text."""
    lines, bad = [], []
    for name, fields in sorted(lean.vtables.items()):
        if "vtable" not in fields:
            bad.append(f"`{name}`: no `vtable` field")
            continue
        vt = lean.label(fields["vtable"])
        d = asm.data.get(vt)
        if d is None:
            bad.append(f"`{name}`: no data under `{vt}` in the assembly")
            continue
        relocs = d.get("relocs", {})
        for f, v in sorted(fields.items()):
            if f == "vtable":
                continue
            slot = "table" + f[0].upper() + f[1:]
            off = lean.nats.get(slot)
            want = lean.label(v)
            if off is None:
                bad.append(f"`{name}.{f}`: no `def {slot} : Nat` for its offset")
            elif d["size"] is not None and off + 8 > d["size"]:
                bad.append(f"`{name}.{f}`: slot {off} past `{vt}`'s {d['size']} bytes")
            elif relocs.get(off) != want:
                bad.append(f"`{name}.{f}`: Lean `{short(want)}`, assembly `{short(str(relocs.get(off)))}` at "
                           f"`{vt}` + {off}")
            else:
                lines.append(f"- `{name}.{f}`: `{vt}` + {off} is `{short(want, 60)}`")
    return lines, [f"vtable {b}" for b in bad]


def check_vtable_lists(asm: Asm, lean: Lean, contracts: list[dict]) -> tuple[list[str], list[str]]:
    """Each vtable of the contracts' `vtables` lists: the relocation at its `call` slot (`vtableCall`) in the assembly,
    against the trampoline the Lean names."""
    lines, bad = [], []
    for name in sorted({n for c in contracts for n in c.get("vtables", [])}):
        slot = lean.nats["vtableCall"]
        for vt, want in lean.vtable_list(name):
            got = asm.data.get(vt, {}).get("relocs", {}).get(slot)
            if got == want:
                lines.append(f"- `{name}`: `{vt}` + {slot} is `{short(want, 60)}`")
            else:
                bad.append(f"`{name}`: Lean `{short(want)}`, assembly `{short(str(got))}` at `{vt}` + {slot}")
    return lines, [f"vtable {b}" for b in bad]


def mode_check(asm: Asm, lean: Lean, config: str, out: str | None, fnptr: bool, fail: bool) -> int:
    with open(config, encoding="utf-8") as f:
        cfg = json.load(f)
    contracts = cfg["contracts"]
    unstated = {lab for g in cfg.get("unstated", []) for lab in g["labels"]}
    seen_gaps: set[str] = set()
    stated_align: dict[str, int] = {}
    for e in cfg.get("stated_align", []):
        if e["label"] in stated_align:
            raise SystemExit(f"{config}: `stated_align` lists {e['label']} twice")
        stated_align[e["label"]] = int(e["align"])
    seen_aligned: set[str] = set()
    parts = ["# Read-only data closure report", "",
             "Per contract: the labels its entry's closure reads (stopping at the runtime's stop entries and contracts) "
             "that its Lean table lists lack, and the alignment mismatches against `tableAlign`. `clean` contracts "
             "are the ones `--fail-on-missing` guards.", "",
             "| contract | functions | labels read | stops met | missing | unstated | align mismatches | clean |",
             "|---|---|---|---|---|---|---|---|"]
    bodies, bad = [], []
    results = []
    for c in contracts:
        for key in ("clean", "direct_reads_required"):
            if key in c and not isinstance(c[key], bool):
                raise SystemExit(f"{config}: contract {c['name']!r}: `{key}` is {c[key]!r}, not true or false")
        text, r = check_one(asm, lean, c, fnptr, unstated, stated_align)
        results.append((c, r))
        seen_gaps |= set(r["gaps"])
        seen_aligned |= set(r["aligned"])
        parts.append(f"| {c['name']} | {r['funcs']} | {r['labels']} | {r['met']} | {len(r['missing'])} | "
                     f"{len(r['gaps'])} | {len(r['mism'])} | {'yes' if r['clean'] else ''} |")
        bodies.append(text)
        if r["clean"] and (r["missing"] or r["mism"]):
            bad.append(f"{c['name']}: {len(r['missing'])} missing ({', '.join(r['missing'][:6])}), "
                       f"{len(r['mism'])} alignment mismatches")
        if r["direct"]:
            bad += [f"{c['name']}: `{lab}` ({'+'.join(sorted(asm.reads[r['entry']][lab][0]))}), a direct read of "
                    f"`{r['entry']}`, not stated" for lab in r["dmissing"]]
            bad += [f"{c['name']}: `{lab}`, a direct read of `{r['entry']}`, needs {nd}, stated {al}"
                    for lab, nd, al in r["dmism"]]
    as_lines, as_bad = check_assumes(results)
    if as_lines:
        bodies += ["## Assumed callees", ""] + as_lines + [""]
    bad += as_bad
    stale = sorted(unstated - seen_gaps)
    if stale:
        bad.append(f"`unstated` labels no contract reads unstated, address only and not as a panic's operand "
                   f"(drop them): {', '.join(stale)}")
    stale_al = sorted(set(stated_align) - seen_aligned)
    if stale_al:
        bad.append(f"`stated_align` labels no contract both reads and states (drop them): {', '.join(stale_al)}")
    for lab, al in sorted(stated_align.items()):
        d = asm.data.get(lab)
        if d is None:
            bad.append(f"`stated_align` {lab}: no data under the label in the assembly")
        elif al > d["align"]:
            bad.append(f"`stated_align` {lab}: stated {al}, the assembly gives {d['align']} "
                       f"(section `{d['section']}`, line {d['line']})")
    al_lines, al_bad = check_table_align(asm, lean, [c["label"] for c in cfg.get("constants", [])])
    bodies += ["## `tableAlign` against the assembly", ""] + al_lines + [""]
    bad += al_bad
    if lean.dump:
        fn_numbers = function_numbers(asm.path, os.path.join(HERE, "prover-names.txt"))
        source = source_jt_labels([os.path.join(HERE, d) for d in JT_SOURCES])
        jt_lines, jt_bad = check_jump_tables(asm, lean, cfg.get("jump_tables", []),
                                             cfg.get("unstated_jump_tables", []), fn_numbers, source)
        bodies += ["## Jump tables the Lean states or lists, against the assembly", ""] + jt_lines + [""]
        bad += jt_bad
        stated_all = set().union(*(r["stated"] for _, r in results))
        cov_lines, cov_bad = check_list_coverage(lean, stated_all)
        bodies += ["## The Lean lists' labels stated by a contract", ""] + cov_lines + [""]
        bad += cov_bad
    else:
        bad.append("jump tables and list coverage: no dump of the Lean (`--tables`, the output of dump-tables)")
    vt_lines, vt_bad = check_vtables(asm, lean)
    bad += vt_bad
    bodies += ["## `TableVtable` slots against the assembly's vtables", "",
               f"{len(vt_bad)} mismatches.", ""] + vt_lines + [f"- **MISMATCH** {b}" for b in vt_bad] + [""]
    vl_lines, vl_bad = check_vtable_lists(asm, lean, contracts)
    bad += vl_bad
    bodies += ["## The vtable lists' `call` slots against the assembly's vtables", "",
               f"{len(vl_bad)} mismatches.", ""] + vl_lines + [f"- **MISMATCH** {b}" for b in vl_bad] + [""]
    byte_bad: list[str] = []
    if lean.dump:
        names = sorted(lean.dump)  # every list the dump holds, the config's among them
        byte_lines, byte_bad = check_bytes(asm, lean, names)
        bodies += ["## Table bytes against the assembly's data", "",
                   f"{len(byte_bad)} mismatches in the lists {', '.join(f'`{n}`' for n in names)}.", ""] + byte_lines + [""]
    gap_lines = [f"## Not stated yet (`unstated`): {len(unstated)}", ""] + [
        f"- {g['class']} ({len(g['labels'])}), {g['note']}: {', '.join(f'`{lab}`' for lab in g['labels'])}"
        for g in cfg.get("unstated", [])] + [""]
    report = "\n".join(parts + [""] + bodies + gap_lines)
    print(report)
    if out:
        with open(out, "w", encoding="utf-8") as f:
            f.write(report + "\n")
    if fail and byte_bad:
        print("rodata-closure: a table's size or bytes differ from the assembly's:\n  " + "\n  ".join(byte_bad),
              file=sys.stderr)
    if fail and bad:
        print("rodata-closure: contracts expected clean are not:\n  " + "\n  ".join(bad), file=sys.stderr)
    return 1 if fail and (bad or byte_bad) else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("asm")
    ap.add_argument("--lean", default=DEFAULT_LEAN)
    ap.add_argument("--fnptr", action="store_true")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--functions", action="store_true")
    g.add_argument("--closure")
    g.add_argument("--check")
    ap.add_argument("--out")
    ap.add_argument("--tables", help="the output of `lake exe dump-tables`: the Lean lists, alignments and bytes")
    ap.add_argument("--fail-on-missing", action="store_true",
                    help="exit 1 when a contract marked clean in the config has a missing label or an alignment mismatch")
    a = ap.parse_args()
    asm = Asm(a.asm)
    if a.functions:
        mode_functions(asm)
    elif a.closure:
        mode_closure(asm, Lean(a.lean), a.closure, a.fnptr)
    else:
        with open(a.check, encoding="utf-8") as f:
            roots = sorted({r for c in json.load(f)["contracts"] for r in c.get("lean", [])})
        lean = Lean(a.lean, [os.path.join(HERE, r) for r in roots])
        if a.tables:
            lean.load_dump(a.tables)
        return mode_check(asm, lean, a.check, a.out, a.fnptr, a.fail_on_missing)
    return 0


if __name__ == "__main__":
    sys.exit(main())
