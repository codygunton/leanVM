module

public import ProverAsm.Layout.FillJob.Keccak.RowClmul

/-!
# `KECCAK`'s rows: the lookups of `pc`, `fp` and the ten offsets

Where the code keeps a row's indices and words (`ixHome`, `gwHome`), the table of lookup `i`'s cuts (`headT`), and
the checks of the walks from them (`HeadChk`, to lookup `i + 1`, `i < 11`; `CmChk`, `clmul`'s call), which
`RowWalksHead` proves: the kernel reads a walk's states only in the walk's module.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code)

@[expose] public section

/-- The ghost that holds lookup `i`'s word once stored, `i < 12`. -/
def gwHome (i : Nat) : Nat := [1056, 115, 113, 1052, 1028, 1016, 1012, 1024, 1072, 1020, 1068, 111].getD i 0

/-- The ghost that holds offset `i - 2`, lookup `i`'s index, until it is looked up. -/
def ixHome (i : Nat) : Nat := [0, 0, 1008, 1032, 1028, 1016, 1012, 1024, 1072, 1020, 1068, 1048].getD i 0

/-- **The table of lookup `i`'s cuts**: the flag word, the words looked up, the offsets left. -/
def headT (i : Nat) : List (Nat × Val) :=
  (1044, .flag) :: ((List.range i).map fun p => (gwHome p, .gw p)) ++
    ((List.range 12).filter fun q => decide (i < q) && decide (2 ≤ q)).map fun q => (ixHome q, .ix q)

/-- The table at a `gpow` load's cut, RAX `gpow`'s length. -/
def headG (i : Nat) : List (Nat × Val) := (100, .glen) :: headT i

/-- Lookup `i`'s cuts, `i < 12`. -/
def hG (i : Nat) : Cut2 := [rG0, rG1, rG2, rG3, rG4, rG5, rG6, rG7, rG8, rG9, rG10, rG11].getD i cE
def hT (i : Nat) : Cut2 := [rT0, rT1, rT2, rT3, rT4, rT5, rT6, rT7, rT8, rT9, rT10, rT11].getD i cE
def hM (i : Nat) : Cut2 := [rM0, rM1, rM2, rM3, rM4, rM5, rM6, rM7, rM8, rM9, rM10, rM11].getD i cE
def hZ (i : Nat) : Cut2 := [rZ0, rZ1, rZ2, rZ3, rZ4, rZ5, rZ6, rZ7, rZ8, rZ9, rZ10, rZ11].getD i cE

/-- Lookup `i`, `i < 12`. -/
def hN (i : Nat) : Nx := ⟨i, hG i, hT i, hZ i, if i < 11 then headG i else headT i, headT i, headT i⟩

/-- Lookup `i`'s index and its high half, at the cuts before it. -/
def ixE (i : Nat) : Sym := if i = 1 then .load 23 164 4 else .var (ixHome i)
def hiE (i : Nat) : Sym := if i = 1 then .bin .shr .W32 (.load 23 164 4) (.lit 16) else hiIx (.var (ixHome i))

/-- The head's third check: the program's length at most the row's `pc`. -/
def hdLe : SBool := .or (.cmp .ult .W64 (.var 46) (.load 23 160 4)) (.cmp .eq .W64 (.var 46) (.load 23 160 4))

/-- The ghosts the head's edge keeps. -/
def hdKeep : List Nat := 17 :: keepG ++ [1006, 1007, 1040, 1043, 1117, 107, 50, 24, 25, 26]

/-- The head's first two checks: the row's chunk not below the chunks' number, its index not below the chunk's length.
-/
def hdA : SBool := .not (.cmp .ult .W64 hiS (.load 21 16 8))
def hdB : SBool := .not (.cmp .ult .W64 loS (.load 22 16 8))

/-- A leaf of the head's walk: a panic at a check (the first two never fail), or `rO` past the three checks, the
instruction's address `keyOp`. -/
def hdLeaf (l : Leaf) : Bool :=
  match l.stop with
  | .at n => (n == 2704 && l.S.reg .rsp == some (.ptr 0 8) && l.conds.contains (hdLe, true)) ||
      (l.conds.contains (hdA, true) || l.conds.contains (hdB, true)) ||
      (n == rO.i && l.conds.contains (hdLe, false) && edgeOkF 18 (kσ cW rO l.S) cW rO 24 l.S dirtyAll &&
        svKeep (kσ cW rO l.S) hdKeep && svIs (kσ cW rO l.S) [(27, keyOp), (101, .load 23 160 4), (113, .load 22 8 8)] &&
            shape.frameOkF false l.S &&
        writesWithin l.S [(0, 0, 3600)])
  | _ => false

/-- The head's walk's leaves pass `hdLeaf`. -/
def HdChk : Prop := ∃ lv, run code jt cuts cW.i cW.S = some lv ∧ lv.all hdLeaf = true

/-- Byte `o` of the row's instruction, zero-extended. -/
def opB (o : Nat) : Sym := .un (.zext .W8) .W32 (.load 24 o 1)

/-- The flag word as the code computes it, its lowest bits `x`: the flags' bytes are the instruction's `1` to `5`. -/
def flagE (x : Sym) : Sym :=
  .bin .or .W64 (.bin .or .W64 (.bin .shl .W32 (opB 5) (.lit 4)) (.bin .shl .W32 (opB 4) (.lit 3)))
    (.bin .or .W64 (.bin .shl .W32 (opB 3) (.lit 2)) (.bin .or .W64 (.bin .add .W32 (opB 2) (opB 2)) x))

/-- The place's number, half of its byte offset. -/
def placeH : Sym := .bin .shr .W32 (opB 7) (.lit 1)

/-- The flag word with no placed write, and with one. -/
def flagN : Sym := flagE (opB 1)
def flagS : Sym :=
  flagE (.bin .or .W64 (opB 1) (.bin .shl .W64 (.lit 1) (.bin .merge .W8 placeH (.bin .add .W8 (.lit 5) placeH))))

/-- The tests of the instruction's variant and of its place's tag. -/
def tagC : SBool := .not (.cmp .eq .W8 (.load 24 0 1) (.lit 5))
def placeC : SBool := .not (.cmp .eq .W8 (.load 24 6 1) (.lit 1))

/-- A leaf past the bound checks when the instruction is no `KECCAK`: a panic, or a test that fails. -/
def nkLeaf (l : Leaf) : Bool :=
  match l.stop with
  | .call _ r => l.conds.contains (onceS, true) && Nat.beq rO.ret r
  | .at n => (stops.contains n && l.S.reg .rsp == some (.ptr 0 8)) || l.conds.contains (tagC, false)
  | _ => false

/-- The table past the bound checks: RBX the row's `pc`. -/
def openT : List (Nat × Val) := [(101, .ix 0)]

/-- The code's checks of the flag word `f` (`KeccakFlags::word`'s asserts), each true where one fails. -/
def flagBad (f : Sym) : List SBool :=
  [.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 f) (.lit 10)) (.lit 2),
    .cmp .eq .W32 (.bin .and .W32 f (.lit 5)) (.lit 5), gtE f,
    .not (.cmp .eq .W32 (.bin .add .W32 (.bin .add .W32 (.un .popcnt .W64 (.bin .shr .W64 f (.lit 5)))
      (.bin .and .W32 (.bin .shr .W32 (.un .trunc .W32 f) (.lit 3)) (.lit 1)))
        (.ite (.cmp .bit .W32 f (.lit 4)) (.lit 1) (.lit 0))) (.lit 1))]
where gtE (f : Sym) : SBool := .and (.not (.cmp .ult .W64 f (.lit 8191))) (.not (.cmp .eq .W64 f (.lit 8191)))

/-- The place's byte is no even number below `16`. -/
def placeBad : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (opB 7) (.lit 18446744073709551601)) (.lit 0))

/-- What a valid `KECCAK` refutes, with no placed write and with one. -/
def badN : List (SBool × Bool) := (placeC, false) :: (tagC, true) :: (flagBad flagN).map fun c => (c, true)
def badS : List (SBool × Bool) :=
  (placeC, true) :: (tagC, true) :: (placeBad, true) :: (flagBad flagS).map fun c => (c, true)

/-- The walk past the bound checks, to lookup 0, on the leaves that say none of `bad`, the flag word `f`. -/
def openChk (f : Sym) (bad : List (SBool × Bool)) (lv : List Leaf) : Bool :=
  lkChk rO (known openT ([(f, .flag)] ++ Ph.N.res (.gw 0))) (.var 101) (hiIx (.var 101)) (.var 44) (hN 0)
    (lv.filter fun l => !bad.any fun c => l.conds.contains c)

/-- The walk past the bound checks passes, with and without a placed write. -/
def OpenChk : Prop := ∃ lv, run code jt cuts rO.i rO.S = some lv ∧
  (lv.all nkLeaf && openChk flagN badN lv && openChk flagS badS lv) = true

/-- A cut of lookup `i` at `ph`: its walk passes `lkChk` to lookup `i + 1`. -/
def HeadChk (A : Cut2) (i : Nat) (ph : Ph) : Prop :=
  ∃ lv, run code jt cuts A.i A.S = some lv ∧
    lkChk A (known (if ph = .G then headG i else headT i) ([] ++ ph.res (.gw i))) (ixE (i + 1)) (hiE (i + 1))
      (if ph = .G then .var 100 else .var 44) (hN (i + 1)) lv = true

/-- A cut of lookup `i`'s two loads: its walk calls `clmul` and returns to the cut past it. -/
def CmChk (A B : Cut2) (T : List (Nat × Val)) : Prop :=
  ∃ lv, run code jt cuts A.i A.S = some lv ∧ cmChk A B T lv = true

end

end ProverAsm.Layout.FillJob.Keccak
