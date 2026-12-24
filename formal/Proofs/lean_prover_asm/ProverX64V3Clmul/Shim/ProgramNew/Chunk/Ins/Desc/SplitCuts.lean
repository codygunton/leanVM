module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Iface

/-!
# A full leaf's split: its cuts

From `SA i` (`malloc(368)` returned, RAX `81`), a full leaf (region `11`, `80`) splits for a key at
`i` around its middle entry `smid i` (`4`, `5` or `6`), the key going into the left half (the old
node) or the right half (the new node, region `12`, `81`) at `sidx i`:

- `SA' i`: `SA i` with the leaf's length (`11`) a known word, so that the walks decide the
  `slice_index_fail` panic (`.LBB188_342`) on `11 - smid i - 1 < 12`: it has no leaf; and, when
  the key goes right, `112(%rsp)`'s low byte `1` (`side1`, of `sideS`), so that they decide the
  side.
- `SB i` (`.LBB188_163 + 6`): `malloc` returned a node, region `12`; the walk stores its `parent`
  and length, keeps the middle entry (ghosts `96` key, `97` capacity, `98` buffer, `99` length) in
  the frame and calls `memcpy` for the right half's keys.
- `C1 i`, `C2 i` (`+ 36`, `+ 44`): after the keys' `memcpy`, after the values'.
- `M1 i`, `M2 i` (`+ 65`, `+ 73`): when the key is not the half's last, after the keys' and the
  values' `memmove` of the half from the key on.
- `E i` (`.LBB188_167`): the half `sxr i` (R11) ready for the key at `sidx i` (R10).

The walks' cuts are `ecuts`: the insert's (`cuts`) and these, with `Cl` and `NR`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The split's middle entry for a key at `i` (`splitpoint`). -/
def smid (i : Nat) : Nat := if i < 5 then 4 else if i ≤ 6 then 5 else 6

/-- The key's index in its half. -/
def sidx (i : Nat) : Nat := if i < 5 then i else if i = 5 then 5 else if i = 6 then 0 else i - 7

/-- The key goes into the right half. -/
def sgt (i : Nat) : Bool := decide (6 ≤ i)

/-- The key's half's region: the right half's `12`, the left's `11`. -/
def sxr (i : Nat) : Nat := if sgt i then 12 else 11

/-- The key's half's length before the key. -/
def sxlen (i : Nat) : Nat := if sgt i then 10 - smid i else smid i

/-- The walks' cuts. -/
def ecuts : List Nat :=
  cuts ++ [label_163Offset + 6, label_163Offset + 36, label_163Offset + 44, label_163Offset + 65,
    label_163Offset + 73, label_167Offset, label_171Offset, label_218Offset]

/-- The full leaf's length. -/
def len11 : Write := ⟨11, 362, 2, .lit 11⟩

/-- The low byte of `112(%rsp)` when the key goes right (`sideS`'s): `1`. -/
def side1 : Write := ⟨0, slot 112, 1, .lit 1⟩

/-- `112(%rsp)` as the split's cuts know it: `0`, or its low byte `1` when the key goes right. -/
def sideW (i : Nat) : Write := if i ≤ 5 then ⟨0, slot 112, 4, .lit 0⟩ else side1

/-- `SA i` knowing the leaf's length and, when the key goes right, `112(%rsp)`'s low byte. -/
def SA' (i : Nat) : Cut2 :=
  { SA i with words := len11 :: (if i ≤ 5 then [] else [side1]) ++ (SA i).words }

/-- The split's frame words: the leaf's insert's, the key's index in its half, the keys' address,
the side. -/
def spW (i : Nat) : List Write := lmW ++ [slotW 72 (.lit (sidx i)), slotW 56 (.ptr 11 8), sideW i]

/-- The registers the split keeps: the key, the root, the next word. -/
def kR : List (Reg64 × Sym) := [(.r14, .var 78), (.rbx, .var 69), (.rbp, .var 74)]

/-- The split's regions: the leaf, the new node. -/
def sRs : List (Nat × Nat) := [(80, 368), (81, 368)]

/-- **The new node** (`.LBB188_163 + 6`), region `12`. -/
def SB (i : Nat) : Cut2 :=
  mk (label_163Offset + 6) ((.rax, .ptr 12 0) :: (.r15, .lit (smid i)) :: kR) (spW i ++ [len11])
    (extra := sRs) (born := [11, 12]) (ret := label_163Offset + 36)

/-- The middle entry in the frame: the leaf's values' address, the capacity, buffer, length, key. -/
def midS : List Write :=
  [slotW 176 (.ptr 11 96), slotW 16 (.var 97), slotW 128 (.var 98), slotW 184 (.var 99),
    slotW 200 (.var 96)]

/-- The new node's length (the walk from `C2` reads it). -/
def newW (i : Nat) : List Write := [⟨12, 362, 2, .lit (10 - smid i)⟩]

/-- The copies' registers: the new node, the keys' bytes copied, the middle. -/
def cR (i : Nat) : List (Reg64 × Sym) :=
  (.r12, .ptr 12 0) :: (.r13, .lit (8 * (10 - smid i))) :: (.r15, .lit (smid i)) :: kR

/-- The copies' words. -/
def cW (i : Nat) : List Write := spW i ++ [len11] ++ midS ++ newW i

/-- **The right half's keys copied** (`.LBB188_163 + 36`). -/
def C1 (i : Nat) : Cut2 :=
  mk (label_163Offset + 36) (cR i) (cW i) (extra := sRs) (born := [11, 12])
    (ret := label_163Offset + 44)

/-- **The right half's values copied** (`.LBB188_163 + 44`). -/
def C2 (i : Nat) : Cut2 :=
  mk (label_163Offset + 44) (cR i) (cW i) (extra := sRs) (born := [11, 12])
    (ret := label_163Offset + 65)

/-- The insert's words: the frame's, the key's index, the middle entry. -/
def eW (i : Nat) : List Write := lmW ++ [slotW 72 (.lit (sidx i))] ++ midS

/-- The `memmove`s' registers: the bytes moved, the half, its length. -/
def mR (i : Nat) : List (Reg64 × Sym) :=
  (.r12, .lit (8 * (sxlen i - sidx i))) :: (.r13, .ptr (sxr i) 0) :: (.r15, .lit (sxlen i)) :: kR

/-- **The half's keys moved** (`.LBB188_163 + 65`). -/
def M1 (i : Nat) : Cut2 :=
  mk (label_163Offset + 65) (mR i) (eW i ++ [slotW 112 (.ptr 12 0)]) (extra := sRs)
    (born := [11, 12]) (ret := label_163Offset + 73)

/-- **The half's values moved** (`.LBB188_163 + 73`). -/
def M2 (i : Nat) : Cut2 :=
  mk (label_163Offset + 73) (mR i) (eW i ++ [slotW 112 (.ptr 12 0)]) (extra := sRs)
    (born := [11, 12])

/-- **The half ready for the key** (`.LBB188_167`). -/
def E (i : Nat) : Cut2 :=
  mk label_167Offset ((.r11, .ptr (sxr i) 0) :: (.r10, .lit (sidx i)) :: (.r15, .lit (sxlen i)) ::
    (.r12, .ptr 12 0) :: (.rdi, .ptr 11 0) :: kR) (eW i) (extra := sRs) (born := [11, 12])

/-- The ghosts at `SB`: the middle entry, read from the leaf. -/
def σMid (i : Nat) : List (Nat × Sym) :=
  [(96, .load 11 (8 + 8 * smid i) 8), (97, .load 11 (96 + 24 * smid i) 8),
    (98, .load 11 (104 + 24 * smid i) 8), (99, .load 11 (112 + 24 * smid i) 8)]

/-- The ghosts at the climb: the halves (regions `11`, `13`) and the parent (`12`) new, the split
at height `0`, the middle entry, the key's entry. -/
def σCl (i : Nat) : List (Nat × Sym) :=
  [(88, .ptr 11 0), (89, .load 11 0 8), (95, .ptr 12 0), (90, .lit 0), (91, .var 97),
    (92, .var 98), (93, .var 99), (94, .var 96), (79, .lit (sidx i)), (80, .ptr (sxr i) 0)]

/-- The ghosts at a new root: the right half new (region `12`), the rest as at the climb. -/
def σNR (i : Nat) : List (Nat × Sym) :=
  [(95, .ptr 12 0), (90, .lit 0), (91, .var 97), (92, .var 98), (93, .var 99), (94, .var 96),
    (79, .lit (sidx i)), (80, .ptr (sxr i) 0)]

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
