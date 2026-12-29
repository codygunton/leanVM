#!/usr/bin/env python3
"""The bytes of the pinned assembly's read-only tables, taken from clang's object file.

Usage: tables.py ASM LABELS OUT TREE GROUPS

ASM: the pinned `prover-x86v3clmul.s`. LABELS: one label per line, in the order of `pinnedSpec.rodataSecs` (the
order and the choice of labels are the spec's; only the bytes are independent). For each label the reader puts a
symbol of its own at the label's definition, assembles the pin with clang, and reads `.size` many bytes there. It
fails if a label is defined other than once, has no size, lies in an executable or writable section, or if a
relocation falls in its bytes. It uses neither `dump-tables` nor the ingestion's reader of data directives.
GROUPS: `<list>\t<label>` lines, the lists that `proverRodata` joins, in order, with
their labels. Writes OUT/Tables.lean and OUT/TablesEq.lean (the kernel check against the spec's list).
"""
import hashlib
import os
import re
import struct
import subprocess
import sys
import tempfile

PIN = "643eaaae3eec256f1ad25cbf04b6f53c1f5418cd1f4f1f4310b4449fe56f724a"

LEMMAS = '''private theorem filter_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} {a : α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = f a → x = a) →
      (xs.map f).filter (fun b => !b == f a) = (xs.filter fun b => !b == a).map f
  | [], _ => rfl
  | x :: xs, h => by
    have ih := filter_map_inj (f := f) (a := a) (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases e : x = a
    · subst e; simp [ih]
    · have : f x ≠ f a := fun e' => e (h x List.mem_cons_self e')
      simp [ih, e, this]
private theorem eraseDups_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} (n : Nat) :
    ∀ xs : List α, xs.length ≤ n → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
      (xs.map f).eraseDups = xs.eraseDups.map f := by
  induction n with
  | zero => intro xs h _; obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp h); rfl
  | succ n ih =>
    intro xs hl hinj
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons,
        filter_map_inj fun x hx => hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self]
      rw [ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hl)) fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1) y
          (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1)]
def lab (s : String) : Nat := s.toList.foldl (fun n c => n * 131 + c.toNat) 0
/-- From the first `n` tables of `T`, distinct by `lab` of their label. -/
theorem eraseDups_at {T : List (String × List UInt8)} (hT : (T.map fun t => lab t.1).Nodup) {idx : List Nat}
    (hi : ∀ i ∈ idx, i < T.length) :
    (idx.map fun i => T.getD i ("", [])).eraseDups = idx.eraseDups.map fun i => T.getD i ("", []) := by
  refine eraseDups_map _ idx (Nat.le_refl _) fun x hx y hy h => ?_
  have hx := hi x hx
  have hy := hi y hy
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
    Option.getD_some] at h
  exact (hT.getElem_inj (hi := by simpa using hx) (hj := by simpa using hy)).mp (by simp [h])'''


def read_object(data):
    shoff, = struct.unpack_from("<Q", data, 40)
    shnum, = struct.unpack_from("<H", data, 60)
    secs = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + 64 * i) for i in range(shnum)]
    syms, relocs = {}, {}
    for i, (_, ty, _, _, off, size, link, info, _, _) in enumerate(secs):
        if ty == 2:
            stroff = secs[link][4]
            for o in range(off, off + size, 24):
                name, _, _, shndx, value, _ = struct.unpack_from("<IBBHQQ", data, o)
                end = data.index(b"\0", stroff + name)
                s = data[stroff + name:end].decode()
                if s.startswith("p01dat."):
                    syms[int(s[7:])] = (shndx, value)
        if ty == 4:
            relocs.setdefault(info, []).extend(struct.unpack_from("<Q", data, o)[0] for o in range(off, off + size, 24))
    return secs, syms, relocs


def main():
    asm, labels, out, tree, groups = sys.argv[1:6]
    raw = open(asm, "rb").read()
    assert hashlib.sha256(raw).hexdigest() == PIN, "the assembly is not the pin"
    lines = raw.decode().split("\n")
    names = open(labels, encoding="utf-8").read().split()
    assert len(names) == len(set(names)), "a label twice"
    want = {n: k for k, n in enumerate(names)}
    size, src, seen = {}, [], set()
    for l in lines:
        s = l.split("#")[0].strip() if '"' not in l else l.strip()
        m = re.fullmatch(r"\.size\s+([^,\s]+),\s*(\d+)", s)
        if m and m[1] in want:
            size[m[1]] = int(m[2])
        if s.endswith(":") and s[:-1] in want:
            assert s[:-1] not in seen, f"{s} defined twice"
            seen.add(s[:-1])
            src.append(f"p01dat.{want[s[:-1]]}:")
        src.append(l)
    assert seen == set(names), f"not defined: {sorted(set(names) - seen)[:5]}"
    with tempfile.TemporaryDirectory() as tmp:
        a, o = os.path.join(tmp, "a.s"), os.path.join(tmp, "a.o")
        open(a, "w", encoding="utf-8").write("\n".join(src))
        subprocess.run(["clang", "--target=x86_64-unknown-linux-gnu", "-c", a, "-o", o], check=True)
        data = open(o, "rb").read()
    secs, syms, relocs = read_object(data)
    rows, unsized = [], []
    for n in names:
        sh, v = syms[want[n]]
        _, ty, flags, _, off, secsize, _, _, _, _ = secs[sh]
        assert ty == 1 and flags & 2 and not flags & 5, f"{n}: section type {ty}, flags {flags}"
        if n in size:
            k = size[n]
        else:
            unsized.append(n)
            k = pool_size(lines, n)
        assert v + k <= secsize, n
        assert not any(v <= r < v + k for r in relocs.get(sh, [])), f"{n}: a relocation in its bytes"
        rows.append((n, data[off + v:off + v + k]))
    head = f"Written by `tables.py` from the pinned assembly (sha256 643eaaae3eec). Compared tree:\n`{tree}`."
    os.makedirs(out, exist_ok=True)
    chunks = [rows[i:i + 32] for i in range(0, len(rows), 32)]

    big = {}  # a long table is the concatenation of pieces: a long literal exceeds the elaborator's recursion depth

    def one(b):
        t = ", ".join(map(str, b))
        return "[" + "\n      ".join(re.findall(r".{1,100}(?:, |$)", t)).rstrip() + "]" if b else "[]"

    def lit(b):
        if len(b) <= 128:
            return one(b)
        k = big.setdefault(b, len(big))
        return f"big{k}"
    body = []
    for i, c in enumerate(chunks):
        body.append(f"def tables{i} : List (Label × List UInt8) := [\n  "
                    + ",\n  ".join(f'("{n}",\n    {lit(b)})' for n, b in c) + "]\n\n")
    bigs = []
    for b, k in big.items():
        ps = [b[j:j + 128] for j in range(0, len(b), 128)]
        bigs += [f"def big{k}_{j} : List UInt8 :=\n    {one(q)}\n\n" for j, q in enumerate(ps)]
        bigs.append(f"def big{k} : List UInt8 := List.flatten [\n    "
                    + ",\n    ".join(f"big{k}_{j}" for j in range(len(ps))) + "]\n\n")
    with open(os.path.join(out, "Tables.lean"), "w") as f:
        f.write(f"module\n\npublic import Kraken.X64.Syntax\n\n/-!\n# The tables read from the pinned assembly\n\n{head}\n-/"
                "\n\n@[expose] public section\n\nnamespace Wave0.P01.Parsed\n\n")
        f.write("".join(bigs) + "".join(body))
        f.write("/-- `P01`'s `tables`. -/\ndef tables : List (Label × List UInt8) := List.flatten [\n  "
                + ",\n  ".join(f"tables{i}" for i in range(len(chunks))) + "]\n\nend Wave0.P01.Parsed\n")
    pos = {n: i for i, n in enumerate(names)}
    order, idx = [], {}
    for l in open(groups, encoding="utf-8"):
        g, n = l.rstrip("\n").split("\t")
        if g not in idx:
            order.append(g)
            idx[g] = []
        idx[g].append(pos[n])
    n0 = max(i for v in idx.values() for i in v) + 1
    nats = lambda v: "[\n    " + "\n    ".join(re.findall(r".{1,100}(?:, |$)", ", ".join(map(str, v)))).rstrip() + "]"
    nat_list = lambda v: nats(v) if len(v) <= 128 else "List.flatten [" + ",\n    ".join(
        nats(v[j:j + 128]) for j in range(0, len(v), 128)) + "]"
    short = lambda g: g.replace(".", "_")
    with open(os.path.join(out, "TablesEq.lean"), "w") as f:
        f.write("module\n\npublic import Bridge.ProverAsm.StatementX64.Rodata\npublic import ProverAsm.Runtime.X64.Tables\n"
                f"\n/-!\n# The spec's tables are what the assembly says\n\n{head}\n-/\n\npublic section\n\n"
                "namespace Wave0.P01.Parsed\n\nopen ProverAsm.Statement ProverAsm.Statement.X64\n\n" + LEMMAS
                + "\n\n/-- The tables of `tables` at the given places. -/\n"
                "@[expose] def pick (is : List Nat) : List (Label × List UInt8) := is.map fun i => tables.getD i (\"\", [])\n\n")
        f.write("theorem eraseDups_pick (hT : (tables.map fun t => lab t.1).Nodup) {is : List Nat}\n"
                "    (hi : ∀ i ∈ is, i < tables.length) : (pick is).eraseDups = pick is.eraseDups := eraseDups_at hT hi\n\n")
        for g in order:
            f.write(f"def at_{short(g)} : List Nat := {nat_list(idx[g])}\n\n"
                    f"theorem eq_{short(g)} : {g} =\n    pick at_{short(g)} := by decide +kernel\n\n")
        join = ",\n    ".join(f"at_{short(g)}" for g in order)
        chain = "(congr (congrArg List.cons " + ")\n    (congr (congrArg List.cons ".join(f"eq_{short(g)}" for g in order) + ") rfl" + ")" * len(order)
        f.write(f"def places : List Nat := List.flatten [{join}]\n\n"
                "theorem labels_nodup : (tables.map fun t => lab t.1).Nodup := by decide +kernel\n\n"
                "theorem places_lt : ∀ i ∈ places, i < tables.length := by decide +kernel\n\n"
                f"theorem places_dedup : places.eraseDups = List.range {n0} := by decide +kernel\n\n"
                f"theorem locals_eq : proverRelroLocals = tables.drop {n0} := by decide +kernel\n\n"
                f"theorem pick_range : pick (List.range {n0}) = tables.take {n0} := by decide +kernel\n\n"
                "theorem rodata_eq : proverRodata = pick (List.range " + str(n0) + ") := by\n"
                f"  have h : List.flatten [{(","+chr(10)+"      ").join(order)}] =\n      pick places := by\n"
                f"    refine (congrArg List.flatten\n    {chain}).trans ?_\n"
                "    simp only [pick, places, List.map_flatten, List.map_cons, List.map_nil]\n"
                "  rw [proverRodata, h, eraseDups_pick labels_nodup places_lt, places_dedup]\n\n"
                "/-- **`P01`'s third conjunct**: the pinned spec's tables are those read from the assembly. -/\n"
                "theorem tables_eq : proverRodata ++ proverRelroLocals = tables := by\n"
                f"  rw [rodata_eq, pick_range, locals_eq, List.take_append_drop]\n\nend Wave0.P01.Parsed\n")
    print(f"{len(rows)} tables, {sum(len(b) for _, b in rows)} bytes, {len(unsized)} without .size")


def pool_size(lines, n):
    """The bytes of a label without `.size`: those its data directives emit up to the next label or section."""
    i = lines.index(n + ":") + 1
    k = 0
    while i < len(lines):
        s = lines[i].split("#")[0].strip()
        i += 1
        if not s:
            continue
        m = re.fullmatch(r"\.(byte|short|value|long|quad|zero|octa)\s+(.*)", s)
        if not m:
            assert s.endswith(":") or s.startswith((".section", ".text", ".p2align", ".size", ".type", ".globl")), s
            break
        k += int(m[2].split(",")[0]) if m[1] == "zero" else {"byte": 1, "short": 2, "value": 2, "long": 4, "quad": 8, "octa": 16}[m[1]]
    assert k, n
    return k


if __name__ == "__main__":
    main()
