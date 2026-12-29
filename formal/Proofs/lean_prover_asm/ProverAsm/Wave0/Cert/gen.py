#!/usr/bin/env python3
"""Writes gen/Cert/Gen/*.lean from the image, its layout and the dump of the pinned spec. Run in w0-cert/.
  gen.py            write the files and gen/SHA256SUMS
  gen.py --check    compare the literals in the written files with the image and the layout, byte for byte
Inputs: ../w0-p02/image/wave0.elf, ../w0-p02/image/layout.json, dump/dump.json (dump/Cert/Dump.lean's output)."""
import hashlib, json, os, re, struct, subprocess, sys
ELF, LAY, DUMP, OUT = "../w0-p02/image/wave0.elf", "../w0-p02/image/layout.json", "dump/dump.json", "gen/Cert/Gen"
SHA = {ELF: "f5710578a8cac068e1d632c11b236f84fdb28d48784f6c2b245cc6b283c4aa8e", LAY: "2c98ea36d2a5bd11f807bd8bff74979b02c35ab1c9080c71928c6301febf91d6",
       DUMP: "3ccc31babd9054964a87dcb6629ba3c11a2e9cfe587a59f28d0c6e6ef212a24d"}
BASE = "e584b425c5f929dbd690e919fcf4edc6fbdedca0"
for f, h in SHA.items():
    assert hashlib.sha256(open(f, "rb").read()).hexdigest() == h, f
B, L, D = open(ELF, "rb").read(), json.load(open(LAY)), json.load(open(DUMP))
N = len(B); BLK = [int.from_bytes(B[i:i + 1024], "little") for i in range(0, N, 1024)]
HEAD = "Written by `w0-cert/gen.py`; do not edit."
win = {l: a for l, a in D["dtpoff"]}

def tree(xs, d):
    if d == 0: return ".leaf " + (hex(xs[0]) if xs else "0")
    return f".node\n ({tree(xs[0::2], d - 1)})\n ({tree(xs[1::2], d - 1)})"
DEPTH = 12; assert len(BLK) <= 1 << DEPTH
files = {}
for j in range(8):
    files[f"Img{j}"] = f"import Bridge.Elf.ElfWitness\n\n/-! {HEAD} The blocks `k` of 1,024 bytes of `wave0.elf` with `k % 8 = {j}`. -/\n\nopen NativeRustc.ElfWitness\n\ndef Wave0.Cert.imgT{j} : NatTree :=\n {tree(BLK[j::8], DEPTH - 3)}\n"

nats = lambda xs: "[" + ", ".join(map(str, xs)) + "]"
q = lambda s: json.dumps(s, ensure_ascii=False)
pack = lambda s: hex(sum(x << 4 * i for i, x in enumerate(s)))
assert max(map(max, L["instrSizes"])) < 16
out = [f"import ProverAsm.Wave0.Cert.Bytes\n\n/-! {HEAD} The layout of `wave0.elf`: `layout.json`, and the windows of its thread-locals. -/\n\nnamespace Wave0.Cert\n"]
out.append(f"def imgSize : Nat := {N}\n")
for i, s in enumerate(L["instrSizes"]): out.append(f"def sz{i} : List Nat := digits {len(s)} {pack(s)}")
out.append("\ndef sizes0 : List (List Nat) := [" + ", ".join(f"sz{i}" for i in range(len(L["instrSizes"]))) + "]\n")
for n, k in (("code0", "codeAddrs"), ("rodata0", "rodataAddrs"), ("relro0", "relroAddrs"), ("data0", "dataAddrs")):
    out.append(f"def {n} : List Nat := {nats(L[k])}\n")
pairs = lambda xs: "[" + ",\n  ".join(f"({q(l)}, {a})" for l, a in xs) + "]"
out.append(f"def got0 : List (Kraken.Label × Nat) := {pairs(L['gotAddrs'])}\n")
out.append(f"def dtpoff0 : List (Kraken.Label × Nat) := {pairs(D['dtpoff'])}\n\nend Wave0.Cert\n")
files["Layout"] = "\n".join(out)

# The parsed file's literals
u = lambda f, o: struct.unpack_from("<" + f, B, o)
et, em, ev, entry, phoff, shoff, fl, ehs, phes, phn, shes, shn, shx = u("HHIQQQIHHHHHH", 16)
ph = [u("IIQQQQQQ", phoff + i * phes) for i in range(phn)]
sh = [u("IIQQQQIIQQ", shoff + i * shes) for i in range(shn)]
def off(va, n): return next(p[2] + va - p[3] for p in ph if p[0] == 1 and p[3] <= va and va + n <= p[3] + p[5])
dyn = next(p for p in ph if p[0] == 2); tags = {}
for i in range(dyn[5] // 16):
    t, v = u("QQ", dyn[2] + 16 * i)
    if t == 0: break
    tags[t] = v
def relas(va, n): return [(o, i >> 32, i & 0xFFFFFFFF, a) for o, i, a in (u("QQQ", off(va, n) + 24 * k) for k in range(n // 24))]
rlD, rlP = relas(tags[7], tags[8]), relas(tags[23], tags[2]); rl = rlD + rlP
def key(bs):
    k = 0
    for b in reversed(bs): k = b + 1 + 257 * k
    return k
def syms(o, n, s, sz):
    r = []
    for i in range(n):
        nm, info, oth, shndx, val, size = u("IBBHQQ", o + 24 * i)
        r.append((key(B[s + nm:B.index(b"\0", s + nm)]) if nm < sz else 0, info, shndx, val, size))
    return r
st = [s for s in sh if s[1] == 2]; assert len(st) == 1; st = st[0]; str_ = sh[st[6]]
SY = syms(st[4], st[5] // 24, str_[4], str_[5])
ds = next(s for s in sh if s[1] == 11); DY = syms(off(tags[6], ds[5]), ds[5] // 24, off(tags[5], tags[10]), tags[10])
o = [f"import ProverAsm.Wave0.Cert.Sym\n\n/-! {HEAD} What the parser returns on `wave0.elf`, as literals: the headers, the relocations, the symbols by key. -/\n\nnamespace Wave0.Cert\n\nopen NativeRustc.Binary.Elf64\n",
     "/-- A relocation from numbers. -/\ndef mkRela (o s t a : Nat) : Rela := ⟨o, UInt32.ofNat s, UInt32.ofNat t, Int64.ofBitVec (BitVec.ofNat 64 a)⟩\n",
     f"def eh0 : Ehdr := ⟨{et}, {em}, {entry}, {phoff}, {shoff}, {phes}, {phn}, {shes}, {shn}, {shx}⟩\n",
     "def ph0 : List Phdr := [" + ",\n  ".join(f"⟨{p[0]}, {p[1]}, {p[2]}, {p[3]}, {p[5]}, {p[6]}⟩" for p in ph) + "]\n",
     "def raw0 : List Shdr := [" + ",\n  ".join(f'⟨{s[0]}, "", {s[1]}, {s[2]}, {s[3]}, {s[4]}, {s[5]}, {s[6]}, {s[7]}, {s[9]}⟩' for s in sh) + "]\n",
     f'def str0 : Shdr := ⟨{sh[shx][0]}, "", ' + ", ".join(str(sh[shx][k]) for k in (1, 2, 3, 4, 5, 6, 7, 9)) + "⟩\n",
     f"/-- `.symtab`: its offset, its strings' offset and size. -/\ndef symSec : Nat × Nat × Nat := ({st[4]}, {str_[4]}, {str_[5]})\n"]
chunk = lambda xs, n: [xs[i:i + n] for i in range(0, len(xs), n)]
RC, SC = chunk(rlD, 50) + [rlP], chunk(SY, 50); assert len(rlP) <= 50
for i, c in enumerate(RC): o.append(f"def rl0_{i} : List Rela := [" + ",\n  ".join(f"mkRela {a} {b} {c_} {d}" for a, b, c_, d in c) + "]\n")
o.append("def rlD0 : List Rela := " + " ++ ".join(f"rl0_{i}" for i in range(len(RC) - 1)) + "\n")
o.append(f"def rlP0 : List Rela := rl0_{len(RC) - 1}\n\ndef rl0 : List Rela := rlD0 ++ rlP0\n\n/-- `DT_RELA` and `DT_JMPREL`: file offset and number of entries. -/\ndef relTabs : Nat × Nat × Nat × Nat := ({off(tags[7], tags[8])}, {len(rlD)}, {off(tags[23], tags[2])}, {len(rlP)})\n")
sk = lambda c: "[" + ",\n  ".join(f"⟨{hex(k)}, {a}, {b}, {v}, {z}⟩" for k, a, b, v, z in c) + "]"
for i, c in enumerate(SC): o.append(f"def sy0_{i} : List SymK := {sk(c)}\n")
o.append("def sy0 : List SymK := " + " ++ ".join(f"sy0_{i}" for i in range(len(SC))) + "\n")
o.append(f"def dy0K : List SymK := {sk(DY)}\n\nend Wave0.Cert\n")
files["Elf"] = "\n".join(o)

# The functions' certificates
FN = "formal/Bridge/ProverAsm/StatementX64/Functions.lean"
src = subprocess.run(["git", "-C", ".", "show", f"{BASE}:{FN}"], capture_output=True, text=True).stdout
order = re.search(r"def proverDirs.*?:= \[(.*?)\]", src).group(1).split(", "); names = []
for d in order:
    i = src.index("def " + d + " :"); names += re.findall(r"(ProverX64V3Clmul\.[\w.]+)\.code\b", src[i:src.index("]\n", i)])
assert len(names) == len(D["fns"]) == len(L["codeAddrs"])
lab = {l: a for l, a in D["labels"]}; ext = {l: a for l, a in D["extern"]}
def refs(i):
    r = []
    for l in D["fns"][i]["refs"]:
        if l in lab: r.append((l, 0, lab[l]))
        elif l in ext: r.append((l, 1, 0 if ext[l] is None else ext[l] + 1))
    return r
MODS = 36; cost = [len(f["kinds"]) + 20 for f in D["fns"]]; tot = sum(cost); groups = [[]]; acc = 0
for i, c in enumerate(cost):
    if acc >= tot / MODS and len(groups) < MODS: groups.append([]); acc = 0
    groups[-1].append(i); acc += c
for g, idx in enumerate(groups):
    imp = "\n".join(sorted(f"import Bridge.ProverX64V3Clmul.Code.{names[i].split('.', 1)[1]}" for i in idx))
    body = "\n\n".join(f"#fn {i} {names[i]}.code {L['codeAddrs'][i]} sz{i} [" + ", ".join(f"({q(l)} {k} {v})" for l, k, v in refs(i)) + "]" for i in idx)
    files[f"Fn{g:02}"] = f"import ProverAsm.Wave0.Cert.FnCmd\n{imp}\n\n/-! {HEAD} The certificates of the functions {idx[0]} to {idx[-1]} of the layout. They use neither `proverExtern` nor a table list. -/\n\nnamespace Wave0.Cert\n\n{body}\n\nend Wave0.Cert\n"
# Their links to the whole image (depends on the pinned lists)
li = 0
for g, idx in enumerate(groups):
    fs = ",\n  ".join(f"{i} {names[i]}.code" for i in idx)
    files[f"Lk{g:02}"] = f"import ProverAsm.Wave0.Cert.LinkCmd\nimport ProverAsm.Wave0.Cert.Gen.Fn{g:02}\n\n/-! {HEAD} The functions {idx[0]} to {idx[-1]} in the whole image. Depends on the pinned lists. -/\n\nnamespace Wave0.Cert\n\n#links {g} {li} [{fs}]\n\nend Wave0.Cert\n"
    li += sum(D["fns"][i]["kinds"].count("L") for i in idx)
# The scan for the one jump through `_Unwind_Resume`'s slot (the image alone)
TOTAL, STEP = 0x168311 - 5, 4096; NS = (TOTAL + STEP - 1) // STEP; SM = 8
for m in range(SM):
    a, b = NS * m // SM, NS * (m + 1) // SM
    # the kernel's step budget is one command's: 12 parts each
    cmds = "\n".join(f"#scan_chunks {i} {min(i + 12, b)}" for i in range(a, b, 12))
    files[f"Scan{m}"] = f"import ProverAsm.Wave0.Cert.ScanCmd\n\n/-! {HEAD} The parts {a} to {b - 1} of the executable segment. -/\n\nnamespace Wave0.Cert\n\n{cmds}\n\nend Wave0.Cert\n"
steps = "\n".join(f"  have h{k + 1} := scan_step (b := {min(STEP * (k + 1), TOTAL)}) {f'h{k}' if k else '(a := 0) (acc := []) rfl'} scan_{k} rfl rfl" for k in range(NS))
files["Scan"] = "\n".join(f"import ProverAsm.Wave0.Cert.Gen.Scan{m}" for m in range(SM)) + f"""

/-! {HEAD} One place of the executable segment jumps through the slot. -/

namespace Wave0.Cert

theorem scan_all : P.scanRipJmpsAux (win imgTree 0 imgSize) 0xb000 0xb000 unwSlot scanTotal 0 [] = [unwStub] := by
{steps}
  exact h{NS}

end Wave0.Cert
"""
G = len(groups); blocks = []; li = 0
for idx in groups:
    n = sum(D["fns"][i]["kinds"].count("L") for i in idx); blocks.append((li, li + n)); li += n
files["Blocks"] = "\n".join(f"import ProverAsm.Wave0.Cert.Gen.Lk{g:02}" for g in range(G)) + f"""

/-! {HEAD} All the functions: the groups are the checker's own list. Depends on the pinned lists. -/

namespace Wave0.Cert

open Wave0.Host

#kernel_eq grp_all : (pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes =
  {" ++ (".join(f"grp_{g}" for g in range(G))}{")" * (G - 1)}

theorem blk_join {{xs ys : List FnX}} {{i j k m n : Nat}} (h : ∃ d, Nat.ble d m = true ∧ Blk xs i j d)
    (h' : ∃ d, Nat.ble d n = true ∧ Blk ys j k d) : ∃ d, Nat.ble d (m + n) = true ∧ Blk (xs ++ ys) i k d := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨e, he, h'⟩ := h'
  exact ⟨d + e, Nat.ble_eq.mpr (Nat.add_le_add (Nat.ble_eq.mp hd) (Nat.ble_eq.mp he)), Block.append h h'⟩

theorem blk_all : ∃ d, Nat.ble d {20000 * G} = true ∧
    Blk ((pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes) 0 {li} d := by
  rw [grp_all]
  exact {" (".join(f"blk_join blk_{g}" for g in range(G - 1))} blk_{G - 1}{")" * (G - 2)}

#print axioms blk_all

end Wave0.Cert
"""
json.dump({"groups": groups}, open("gen/groups.json", "w")) if os.path.isdir("gen") else None

if "--check" in sys.argv:
    # read the literals back from the written files and rebuild the image and the sizes
    def leaves(j):
        t = open(f"{OUT}/Img{j}.lean").read(); xs = [int(x, 0) for x in re.findall(r"\.leaf (0x[0-9a-f]+|0)", t)]; assert len(xs) == 1 << DEPTH - 3
        return [xs[int(format(k, f"0{DEPTH - 3}b")[::-1], 2)] for k in range(len(xs))]
    T = [leaves(j) for j in range(8)]
    got = b"".join(T[k % 8][k // 8].to_bytes(1024, "little") for k in range(len(BLK)))[:N]
    assert got == B and all(T[k % 8][k // 8] == 0 for k in range(len(BLK), 1 << DEPTH))
    t = open(f"{OUT}/Layout.lean").read(); s = {int(i): [int(v, 16) >> 4 * k & 15 for k in range(int(n))] for i, n, v in re.findall(r"def sz(\d+) : List Nat := digits (\d+) (0x[0-9a-f]+)", t)}
    assert [s[i] for i in range(len(s))] == L["instrSizes"]
    for n, k in (("code0", "codeAddrs"), ("rodata0", "rodataAddrs"), ("relro0", "relroAddrs"), ("data0", "dataAddrs")):
        assert json.loads(re.search(rf"def {n} : List Nat := (\[.*?\])", t).group(1)) == L[k]
    for f, x in files.items(): assert open(f"{OUT}/{f}.lean").read() == x, f
    print(f"the literals of {OUT} are the {N} bytes of {ELF} ({SHA[ELF][:12]}) and the layout {SHA[LAY][:12]}; {len(files)} files as generated")
else:
    os.makedirs(OUT, exist_ok=True); sums = []
    json.dump({"groups": groups}, open("gen/groups.json", "w"))
    for f, x in sorted(files.items()):
        open(f"{OUT}/{f}.lean", "w").write(x); sums.append(f"{hashlib.sha256(x.encode()).hexdigest()}  Cert/Gen/{f}.lean")
    open("gen/SHA256SUMS", "w").write("\n".join(sums) + "\n")
    print(len(files), "files,", sum(len(x) for x in files.values()), "bytes; largest", max((len(x), f) for f, x in files.items()))
