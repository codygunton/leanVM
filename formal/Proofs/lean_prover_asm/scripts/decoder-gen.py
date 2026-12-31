#!/usr/bin/env python3
"""The decoder and the ELF parser of the bridge on a reader of bytes, and the decoder's leaves, as plain Lean text.

Usage: decoder-gen.py [--check]

Writes three modules to `ProverAsm/Runtime/X64/Decoder/Gen/` (git ignores them):

- `Elf.lean`: the functions of `Bridge/Elf/Binary/Elf64.lean` that read bytes, with `Rd` for `ByteArray`;
- `X64.lean`: those of `Bridge/Elf/Binary/DecodeX64.lean`. The decoder is cut after the prefixes, after the REX byte, after the opcode and at each
  question on the opcode, and each cut has a name;
- `Leaves.lean`: for each head in `scripts/decoder-heads.txt` (first bytes, in hexadecimal), the section where the decoder ends, one line each.

Nothing rests on this program: the kernel proves that each copy is the bridge's function (`…_eq`), and checks each leaf. `--check` writes nothing and fails
if a module is not what the script writes.
"""
import os
import re
import sys
import textwrap

PKG = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMAL = os.path.dirname(os.path.dirname(PKG))
BINARY = os.path.join(FORMAL, "Bridge", "Elf", "Binary")
OUT = os.path.join(PKG, "ProverAsm", "Runtime", "X64", "Decoder", "Gen")
HEADS = os.path.join(PKG, "scripts", "decoder-heads.txt")
WHERE = "Written by `scripts/decoder-gen.py`. Do not edit."


def read(p):
    with open(p, encoding="utf-8") as f:
        return f.read()


def need(ok, msg):
    if not ok:
        sys.exit("decoder-gen.py: " + msg)


def fn(src, name):
    """The text of the definition `name`."""
    ls = src.split("\n")
    at = [k for k, l in enumerate(ls) if re.match(rf"def {name}\b", l)]
    need(len(at) == 1, f"{name}: {len(at)} definitions in the bridge")
    j = at[0] + 1
    while ls[j] == "" or ls[j][0] in " |":
        j += 1
    return "\n".join(ls[at[0]:j]).rstrip() + "\n"


def rd(t):
    """The text with the reader for the byte array."""
    t = t.replace("(bs : ByteArray)", "(bs : Rd)").replace("bs.get! ", "bs.bang ")
    for f, g in (("readU8", "u8"), ("readU16LE", "u16"), ("readU32LE", "u32"), ("readU64LE", "u64")):
        t = t.replace(f + " bs", "bs." + g)
    return re.sub(r"readI64LE bs (\([^()]*\)|\w+)", r"((bs.u64 \1).map fun u => Int64.ofBitVec u.toBitVec)", t)


def eq(ns, f, args):
    """`f` of the bridge is the copy, from an equation without variables."""
    a = "".join(" " + x for x in args)
    pf = f"(show (fun bs ↦ {ns}.{f} bs) =\n    fun bs ↦ {f} (Rd.of bs) from by kernel_rfl)"
    for x in ["bs"] + args:
        pf = f"(congrFun {pf} {x})" if x != (["bs"] + args)[-1] else f"congrFun {pf} {x}"
    binder = f" ({' '.join(args)})" if args else ""
    return f"theorem {f}_eq (bs : ByteArray){binder} :\n    {ns}.{f} bs{a} = {f} (Rd.of bs){a} :=\n  {pf}\n"


def module(imports, title, doc, body):
    return f"""module

{chr(10).join('public import ' + m for m in imports)}
import ProverAsm.Witness.ImageSplit

/-!
# {title}

{WHERE} {doc}
-/

@[expose] public section

{body}
end
"""


# ---- the ELF parser

ELF = {"readCStrBytesAux": None, "readCStrBytes": None, "readCStr": "a b c", "parseEhdr": "", "parsePhdrsAux": "a b c d e",
       "parseShdrsAux": "a b c d e", "parseSymsAux": "a b c d e f", "parseRelasAux": "a b c d", "vaddrToFileOff": None,
       "parseDynEntriesAux": "a b c d", "parseSysvHashCount": None, "scanGnuBucketsAux": None, "scanGnuChainAux": None,
       "parseGnuHashCount": None, "parseDynamic": "a b c", "collectSymtab": "a"}


def elf():
    src = read(os.path.join(BINARY, "Elf64.lean"))
    out = [rd(fn(src, f)) for f in ELF]
    d = rd(fn(src, "parseDynamic"))
    w = d.replace("def parseDynamic (bs : Rd)", "abbrev dynW (bs : Rd) (F : Nat → Nat → Nat → List Rela → Except String (List Rela))\n"
                  "    (G : Nat → Nat → Nat → Nat → Nat → List Sym → Except String (List Sym))")
    w = w.replace("parseRelasAux bs", "F").replace("parseSymsAux bs", "G")
    out.append("/-- `parseDynamic` with `F` for the parser of a table of relocations and `G` for that of a table of symbols. -/\n" + w)
    ns = "NativeRustc.Binary.Elf64"
    out += [eq(ns, f, a.split()) for f, a in ELF.items() if a is not None]
    out.append("theorem dynW_eq (bs : Rd) (eh : Ehdr) (ph : List Phdr) (sh : List Shdr) :\n"
               "    parseDynamic bs eh ph sh = dynW bs (parseRelasAux bs) (parseSymsAux bs) eh ph sh :=\n"
               "  congrFun (congrFun (congrFun (congrFun (show (fun bs ↦ parseDynamic bs) =\n"
               "    fun bs ↦ dynW bs (parseRelasAux bs) (parseSymsAux bs) from by kernel_rfl) bs) eh) ph) sh\n")
    body = "namespace ProverAsm.Runtime.X64.ParseFast.P\n\nopen NativeRustc.Binary.Elf64\n\n" + "\n".join(out) + "\nend ProverAsm.Runtime.X64.ParseFast.P\n"
    return module(["ProverAsm.Runtime.X64.Decoder.Rd"], "The ELF parser on a reader", "`dynW` leaves the parsers of the tables open.", body)


# ---- the decoder

ERR = ('  let err {α : Type} (msg : String) : Except String α :=\n'
       '    throw s!"x86-64 decode error at {hexNat pc} (off {off}): {msg}"\n')
RET = "Except String (Instr × Nat)"


def cut(t, mark):
    need(t.count(mark) == 1, f"the decoder has {t.count(mark)} times: {mark.strip()}")
    i = t.index(mark)
    return t[:i], t[i:]


def avx(src):
    """`decodeVexAvx`: one definition for each arm of its table."""
    pre, t = cut(rd(fn(src, "decodeVexAvx")), "  let m ← decodeVexModRM")
    lets, t = cut(t, "  match v.map, v.pp, op with")
    pre, hd = cut(pre, "  let op := opByte.toNat\n")
    hd = hd.split("\n", 1)[1]
    un = cut(hd, "  -- VZEROUPPER")[0]
    first = "  let m ← decodeVexModRM v bs (pos + 1)\n"
    lets = cut(lets, first)[1][len(first):]
    args = "(v : Vex) (op : Nat) (bs : Rd) (off : Nat) (m : VexModRM)"
    arms = []
    for l in t.split("\n")[1:]:
        x = re.match(r"  \| (.+?) =>(.*)$", l)
        if x:
            arms.append((x.group(1), [x.group(2)] if x.group(2).strip() else []))
        elif arms and l.strip() and not l.startswith("  --"):
            arms[-1][1].append(l)
    out = []
    table = "  match v.map, v.pp, op with\n"
    for n, (p, b) in enumerate(arms):
        text = "\n".join("  " + y.strip() if len(b) == 1 else y[2:] for y in b)
        out.append(f"def avx{n} {args} : {RET} := do\n{un}{lets}{text}\n")
        table += f"  | {p} => avx{n} v op bs off m\n"
    out.append(f"def avxTable {args} : {RET} :=\n{table}")
    out.append(f"def avxOp (v : Vex) (op : Nat) (bs : Rd) (off pos : Nat) : {RET} := do\n{hd}{first}  avxTable v op bs off m\n")
    out.append(pre + "  avxOp v opByte.toNat bs off pos\n")
    return out, [p for p, _ in arms]


def sections(t, ind, pre, args, call, head):
    """The blocks `if COND then BODY` at the indentation `ind`, as definitions, and the chain of questions."""
    ls = t.split("\n")
    i, secs, last = 0, [], ""
    while i < len(ls):
        l = ls[i]
        if re.match(" " * ind + r"if .* then$", l):
            j, body = i + 1, []
            while j < len(ls) and (ls[j] == "" or ls[j].startswith(" " * (ind + 2))):
                body.append(ls[j][ind:])
                j += 1
            secs.append((l.strip()[3:-5], "\n".join(body).rstrip()))
            i = j
        else:
            if l.strip() and not l.strip().startswith("--"):
                last += l[ind - 2:] + "\n"
            i += 1
    out = [f"def {pre}{k} {args} : {RET} := do\n{head(b)}{b}\n" for k, (_, b) in enumerate(secs)]
    chain = "".join(f"  if {c} then {pre}{k} {call}\n  else\n" for k, (c, _) in enumerate(secs)).rstrip("\n")
    out.append(f"def {pre}Chain {args} : {RET} :=\n{chain} do\n{head(last)}{last}")
    return out, [c for c, _ in secs]


def x64():
    src = read(os.path.join(BINARY, "DecodeX64.lean"))
    out = [rd(fn(src, f)) for f in ("readS8", "readImmU8", "readS32", "readS64", "parseRex", "decodeModRM", "parseVex",
                                    "decodeVexModRM", "decodeVexBmi")]
    arms_out, arms = avx(src)
    out += arms_out + [rd(fn(src, "tryDecodeNop")), rd(fn(src, "checkNopPadding"))]
    core = rd(fn(src, "decodeX64InstrCore"))
    need(ERR in core, "the decoder has another text for its errors")
    p0, t = cut(core, "  -- Reject every other legacy prefix")
    p1, t = cut(t, "  let opW : Width")
    p2, t = cut(t, "  -- The immediate of operand size")
    imz, t = cut(t, "  -- Two-byte 0x0F escape")
    two, one = cut(t, "  -- Standard 1-byte ALU opcodes")

    def head(b):
        return (ERR if "err " in b else "") + (imz if "readImmZ" in b else "")

    pre = "(p66 : Bool) (rex : Rex) (opW : Width) "
    two = cut(two, "    -- UD2")[1]
    d2, s2 = sections(two, 4, "two", pre + "(op2 : Nat) (bs : Rd) (off pc pos0 pos1 pos2 : Nat)",
                      "p66 rex opW op2 bs off pc pos0 pos1 pos2", head)
    d1, s1 = sections(one, 2, "one", pre + "(op : Nat) (bs : Rd) (off pc pos1 : Nat)", "p66 rex opW op bs off pc pos1", head)
    out += d2 + d1
    out.append(f"def opcode {pre}(op : Nat) (bs : Rd) (off pc pos0 pos1 : Nat) : {RET} := do\n{ERR}"
               "  if op == 0x0F then\n    let some op2Byte := bs.u8 pos1 | err \"truncated 0x0F second opcode byte\"\n"
               "    twoChain p66 rex opW op2Byte.toNat bs off pc pos0 pos1 (pos1 + 1)\n  else oneChain p66 rex opW op bs off pc pos1\n")
    p2 = cut(p2, "  let some opByte")[1].rstrip()
    out.append(f"def afterRex (p66 pF3 pF0 : Bool) (rex : Rex) (opW : Width) (bs : Rd) (off pc pos0 : Nat) : {RET} := do\n"
               f"{ERR}{p2}\n  opcode p66 rex opW op bs off pc pos0 pos1\n")
    out.append(f"def afterPrefix (p66 pF3 pF0 : Bool) (bs : Rd) (off pc posP : Nat) : {RET} := do\n{ERR}{p1.rstrip()}\n"
               "  afterRex p66 pF3 pF0 rex (if p66 then .W16 else if rex.w then .W64 else .W32) bs off pc pos0\n")
    out.append(p0.rstrip() + "\n  afterPrefix p66 pF3 pF0 bs off pc posP\n")
    w, t = cut(rd(fn(src, "decodeX64Instr")), "  let r ← ")
    out.append(f"/-- The check of a `ud2`, on the result of the core. -/\ndef ud2Ok (off pc : Nat) (x : {RET}) : {RET} := do\n"
               "  let r ← x\n" + t.split("\n", 1)[1])
    out.append(w + "  ud2Ok off pc (decodeX64InstrCore bs off pc)\n")
    ns = "NativeRustc.Binary.X64"
    out += [eq(ns, "decodeX64Instr", ["off", "pc"]), eq(ns, "checkNopPadding", ["off", "k"])]
    body = ("namespace ProverAsm.Runtime.X64.RdDec\n\nopen NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 Kraken.X64\n"
            "open Kraken.X64 (Operation)\nopen ParseFast (Rd)\n\nset_option linter.unusedVariables false\n\n" + "\n".join(out) +
            "\nend ProverAsm.Runtime.X64.RdDec\n")
    text = module(["ProverAsm.Runtime.X64.Decoder.Rd", "Bridge.Elf.Binary.DecodeX64"], "The x86-64 decoder on a reader, in sections",
                  "`one…`, `two…`: the opcodes of one byte and those after `0F`; `avx…`: the vector table.", body)
    return text, {"one": s1, "two": s2, "avx": arms}


# ---- the leaves

CC = "o no c nc z nz be a s ns p np l ge le g".split()


def holds(cond, op):
    """The decoder's question on the opcode."""
    c = cond.replace("op2", "op")
    need(re.fullmatch(r"[\sop0-9A-Fa-fx≤<&|=()]*", c), f"a question that the script does not read: {cond}")
    c = c.replace("≤", "<=").replace("&&&", "&").replace("&&", " and ").replace("||", " or ")
    return eval(c, {"__builtins__": {}, "op": op})  # noqa: S307 - the text has only numbers, `op` and operators


def lean(x):
    return ("true" if x else "false") if isinstance(x, bool) else str(x)


def leaves():
    sec = SECTIONS
    out, seen = [], set()

    def section(kind, op):
        for n, c in enumerate(sec[kind]):
            if holds(c, op):
                return f"RdDec.{kind}{n}"
        need(False, f"no section for the opcode {op:#x}")

    def arm(m, pp, op):
        if (m, pp, op) == (1, 0, 0x77):
            return "RdDec.avxOp"
        for n, p in enumerate(sec["avx"]):
            for q in p.split("|"):
                a = [x.strip() for x in q.split(",")]
                if all(x == "_" or int(x, 0) == y for x, y in zip(a, (m, pp, op))):
                    need("_" not in p, f"no arm for the vector opcode {m} {pp} {op:#x}")
                    return f"(armV RdDec.avx{n})"
        need(False, f"no arm for the vector opcode {m} {pp} {op:#x}")

    def add(name, typ, val):
        if name not in seen:
            seen.add(name)
            out.append(textwrap.fill(f"def {name} : {typ} := {val}", 120, subsequent_indent="  ", break_long_words=False))

    for h in read(HEADS).split():
        b = bytes.fromhex(h)
        x = [f"0x{c:02x}" for c in b]
        key = "0x" + b[::-1].hex()
        end = "(by kernel_rfl)"
        name = f"op{h}_l"
        if b[0] in (0xC4, 0xC5):
            three = b[0] == 0xC4
            p, op = b[-2], b[-1]
            m = b[1] & 31 if three else 1
            vex = (not b[1] & 0x80, three and not b[1] & 0x40, three and not b[1] & 0x20, m, three and bool(p & 0x80),
                   15 - (p >> 3 & 15), bool(p & 4), p & 3)
            v = "⟨" + ", ".join(map(lean, vex)) + "⟩"
            pp = p & 3
            gpr = (m == 2 and (pp == 0 and op in (0xF2, 0xF3, 0xF5) or op == 0xF7 and pp in (1, 3) or pp == 3 and op in (0xF5, 0xF6))
                   or m == 3 and pp == 3 and op == 0xF0)
            if three and gpr:
                add(f"op{h[:6]}_l", "Leaf", f"leafB4 0x{b[:3][::-1].hex()} {x[1]} {x[2]} {v} rfl rfl rfl rfl")
            elif three:
                add(name, "Leaf", f"leafV4 {key} {x[3]} {x[1]} {x[2]} {x[3]} {v} {arm(m, pp, op)} {'rfl ' * 7}{end}")
            else:
                add(name, "Leaf", f"leafV5 {key} {x[2]} {x[1]} {x[2]} {v} {arm(m, pp, op)} {'rfl ' * 6}{end}")
        elif 0x40 <= b[0] < 0x50:
            rex = "⟨true, " + ", ".join(lean(bool(b[0] & k)) for k in (8, 4, 2, 1)) + "⟩ " + (".W64" if b[0] & 8 else ".W32")
            if b[1] == 0x0F:
                add(name, "Leaf", f"leafR0 {key} {x[2]} {x[0]} {x[2]} {rex} {section('two', b[2])} {'rfl ' * 7}{end}")
            else:
                add(name, "Leaf", f"leafR {key} {x[1]} {x[0]} {x[1]} {rex} {section('one', b[1])} {'rfl ' * 6}{end}")
        elif b[0] == 0x0F:
            add(name, "Leaf", f"leaf0 {key} {x[1]} {x[1]} {section('two', b[1])} {'rfl ' * 4}{end}")
            if b[1] >> 4 == 8:
                add(f"op{h}_j", "JLeaf", f"leafJ0 .{CC[b[1] & 15]} {name} {x[1]} rfl rfl rfl")
        else:
            add(name, "Leaf", f"leaf1 {key} {x[0]} {x[0]} {section('one', b[0])} {'rfl ' * 3}{end}")
            if b[0] >> 4 == 7:
                add(f"op{h}_j", "JLeaf", f"leafJ1 .{CC[b[0] & 15]} {name} {x[0]} rfl rfl rfl")
    body = "namespace ProverAsm.Runtime.X64.Head\n\n" + "\n".join(out) + "\n\nend ProverAsm.Runtime.X64.Head\n"
    return module(["ProverAsm.Runtime.X64.Decoder.Leaf"], "The decoder for the first bytes that occur in the prover",
                  "`op…_l` for the bytes in the name; `op…_j`: the conditional jumps.", body), len(out)


if __name__ == "__main__":
    need(sys.argv[1:] in ([], ["--check"]), "usage: decoder-gen.py [--check]")
    check = len(sys.argv) > 1
    X64, SECTIONS = x64()
    LEAVES, count = leaves()
    texts = {"Elf.lean": elf(), "X64.lean": X64, "Leaves.lean": LEAVES}
    if check:
        for name, text in texts.items():
            p = os.path.join(OUT, name)
            need(os.path.exists(p) and read(p) == text, f"--check: {os.path.relpath(p, FORMAL)} is stale (run decoder-gen.py)")
        extra = sorted(set(os.listdir(OUT)) - set(texts))
        need(not extra, f"--check: the script does not write {extra}")
    else:
        os.makedirs(OUT, exist_ok=True)
        for name, text in texts.items():
            p = os.path.join(OUT, name)
            if not os.path.exists(p) or read(p) != text:
                with open(p, "w", encoding="utf-8") as f:
                    f.write(text)
    print(f"decoder-gen.py: {'up to date' if check else 'written'}: {count} leaves, {sum(map(len, texts.values()))} characters")
