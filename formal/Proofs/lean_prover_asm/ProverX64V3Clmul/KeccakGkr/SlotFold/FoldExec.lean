module

public import ProverX64V3Clmul.Field.Powers.Exec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSumcheckClosure0
public meta import ProverX64V3Clmul.Field.Powers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSumcheckClosure0
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `slot_sumcheck`'s `fold`: walks (x86-64)

`SlotSumcheckClosure0.code`, `fold(out, table, len, &c)` (RDI, RSI, RDX, RCX): `Vec::from_iter` of
the `FlatMap` iterator that `next` (`Closure0Closure0Next`) steps. Six pushes and `344` bytes of
locals (a frame of `400` bytes with the callees' return slot; offsets below are the frame's, `8`
above RSP's):

- the iterator built at `48` (front none, back none, the slice `[table, table + 3072 P)`, `&c` at
  `160`), its first entry by `next` into `168` (cut `f1C`, directive `21`);
- the lower size hint (the front's range, the back's), the capacity `max(4, hint + 1)` (`64`) and
  `malloc(24 cap)` (`mC`, `63`; `handle_error` when it fails, `capacity_overflow` past `isize`);
- the block (`bC`, `77`, region 3): the first entry stored, the `Vec` `(cap, ptr, 1)` at `16`,
  `out` kept at `40`, the iterator copied to `232`;
- the loop: `next` into `200` (`lC`, `114`): `None` writes the `Vec` to `out` and returns; a full
  `Vec` grows by `do_reserve_and_handle(&vec, len, hint + 1)` (`rC`, `143`); the entry is stored at
  `ptr + 24 len` (`sC`, `101`, region 3 the slot).

Ghosts: `0` to `17` fixed; `18` `malloc`'s GOT slot; `19` the block's pointer; `20` its capacity;
`21` RBP (`len + 1`); `22` R12 (`24 (len - 1)`); `23` the length; `24` the slot.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.SlotSumcheckClosure0

set_option Elab.async false

@[expose] public section

/-- The code's jump table (`jumpTable code`), as a literal. -/
def jt : List (Nat × Nat) :=
  [(22, 50), (24, 69), (30, 39), (48, 55), (54, 156), (60, 74), (65, 77), (72, 31), (73, 39),
    (99, 109), (115, 150), (118, 101), (120, 145), (126, 135), (138, 140), (144, 101), (148, 127),
    (149, 135), (168, 171)]

def labs : List (Label × Nat) := gotLabs ["malloc"]

def labWords : List Write := gotWords 1 ["malloc"]

/-- The entry: the frame, `out` (24 bytes), `malloc`'s GOT slot. -/
def entryC : Cut2 := Cut2.entry 400 [(Reg64.rdi.idx, 24)] labs labWords 21 [2]

def baseRs : List (Nat × Nat) := [(17, 408), (5, 24), (18, 8)]

/-- The return address and the pushed registers. -/
def frameWords : List Write :=
  [⟨0, 400, 8, .var 16⟩, ⟨0, 352, 8, .var 1⟩, ⟨0, 360, 8, .var 12⟩, ⟨0, 368, 8, .var 13⟩,
    ⟨0, 376, 8, .var 14⟩, ⟨0, 384, 8, .var 15⟩, ⟨0, 392, 8, .var 7⟩]

def labels : List (Label × Nat) := [(gotLabel "malloc", 2)]

/-- `out` kept at `40`. -/
def outWord : Write := ⟨0, 40, 8, .ptr 1 0⟩

/-- The first entry's limbs at `176` (ghosts `30` to `32`). -/
def e1Words : List Write := [⟨0, 176, 8, .var 30⟩, ⟨0, 184, 8, .var 31⟩, ⟨0, 192, 8, .var 32⟩]

/-- The iterator at `48` after the first entry: the front (`25`), `c` (`33` to `35`), the range
(`26`, `28`), the back (`29`), the slice (`36`, `37`), `&c` (`38`). -/
def it1Words : List Write :=
  [⟨0, 48, 8, .var 25⟩, ⟨0, 56, 8, .var 33⟩, ⟨0, 64, 8, .var 34⟩, ⟨0, 72, 8, .var 35⟩,
    ⟨0, 80, 8, .var 26⟩, ⟨0, 88, 8, .var 28⟩, ⟨0, 96, 8, .var 29⟩, ⟨0, 144, 8, .var 36⟩,
    ⟨0, 152, 8, .var 37⟩, ⟨0, 160, 8, .var 38⟩]

/-- The first `next`'s results: the tag (`27`), the entry, the iterator. -/
def res1 : List (Nat × Nat × Nat) :=
  [(0, 168, 27), (0, 176, 30), (0, 184, 31), (0, 192, 32), (0, 48, 25), (0, 56, 33), (0, 64, 34),
    (0, 72, 35), (0, 80, 26), (0, 88, 28), (0, 96, 29), (0, 144, 36), (0, 152, 37), (0, 160, 38)]

/-- After the first `next`: R14 `out`. -/
def f1C : Cut2 where
  i := 21
  ret := 63
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
  words := ⟨0, 168, 8, .var 27⟩ :: e1Words ++ it1Words ++ frameWords ++ labWords
  dirty := [(0, 0, 400)]
  labels := labels
  ro := [2]

/-- The iterator at `48` after the first entry, its range `[1, 64)` and its back none as
literals. -/
def it1Lits : List Write :=
  [⟨0, 48, 8, .var 25⟩, ⟨0, 56, 8, .var 33⟩, ⟨0, 64, 8, .var 34⟩, ⟨0, 72, 8, .var 35⟩,
    ⟨0, 80, 8, .lit 1⟩, ⟨0, 88, 8, .lit 64⟩, ⟨0, 96, 8, .lit 0⟩, ⟨0, 144, 8, .var 36⟩,
    ⟨0, 152, 8, .var 37⟩, ⟨0, 160, 8, .var 38⟩]

/-- `f1C` with the facts the walk branches on as literals: `Some`, the iterator's. -/
def f1R : Cut2 :=
  { f1C with words := ⟨0, 168, 8, .lit 1⟩ :: e1Words ++ it1Lits ++ frameWords ++ labWords }

/-- After `malloc`: RAX the block (ghost 19), RBX the capacity (20). -/
def mC : Cut2 where
  i := 63
  ret := 69
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.rbx, .var 20)]
  words := outWord :: e1Words ++ it1Lits ++ frameWords ++ labWords
  dirty := [(0, 0, 400)]
  labels := labels
  ro := [2]

/-- The block (region 3, `64` entries): R13 its pointer, RBX the capacity. -/
def bC : Cut2 where
  i := 77
  ret := 114
  rs := baseRs ++ [(19, 1536)]
  born := [3]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 19), (.rbx, .var 20)]
  words := outWord :: e1Words ++ it1Lits ++ frameWords ++ labWords
  aliases := [(.var 19, 3, 0)]
  dirty := [(0, 0, 400)]
  labels := labels
  ro := [2]

/-- The `Vec`: capacity, pointer, length. -/
def vecWords : List Write := [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .var 19⟩, ⟨0, 32, 8, .var 23⟩]

/-- The loop's registers: RBP `len + 1` (ghost 21), R12 `24 (len - 1)` (22), the result's entry,
the result and the iterator in the frame. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 21), (.r12, .var 22), (.rbx, .ptr 0 208), (.r14, .ptr 0 200),
    (.r15, .ptr 0 232)]

def loopWords : List Write := vecWords ++ outWord :: frameWords ++ labWords

/-- The loop's head, before `next`: R13 the block. -/
def hC : Cut2 where
  i := 109
  ret := 114
  rs := baseRs
  regs := loopRegs ++ [(.r13, .var 19)]
  words := loopWords
  dirty := [(0, 0, 400)]
  labels := labels
  ro := [2]

/-- The entry's limbs at `208`. -/
def eWords : List Write := [⟨0, 208, 8, .var 30⟩, ⟨0, 216, 8, .var 31⟩, ⟨0, 224, 8, .var 32⟩]

/-- The loop's `next`'s results: the tag (`27`), the entry, the front (`25`), its range (`26`,
`28`), the back (`29`). -/
def resL : List (Nat × Nat × Nat) :=
  [(0, 200, 27), (0, 208, 30), (0, 216, 31), (0, 224, 32), (0, 232, 25), (0, 264, 26),
    (0, 272, 28), (0, 280, 29)]

/-- After the loop's `next`. -/
def lC : Cut2 where
  i := 114
  ret := 143
  rs := baseRs
  regs := loopRegs ++ [(.r13, .var 19)]
  words := ⟨0, 200, 8, .var 27⟩ :: eWords ++
    [⟨0, 232, 8, .var 25⟩, ⟨0, 264, 8, .var 26⟩, ⟨0, 272, 8, .var 28⟩, ⟨0, 280, 8, .var 29⟩] ++
    loopWords
  dirty := [(0, 0, 400)]
  labels := labels
  ro := [2]

/-- `lC` after a `Some`: the tag, the front's end and the back none as literals. -/
def lS : Cut2 :=
  { lC with words := ⟨0, 200, 8, .lit 1⟩ :: eWords ++
    [⟨0, 232, 8, .var 25⟩, ⟨0, 264, 8, .var 26⟩, ⟨0, 272, 8, .lit 64⟩, ⟨0, 280, 8, .lit 0⟩] ++
    loopWords }

/-- `lC` after a `None`: the tag `0`. -/
def lN : Cut2 := { lC with words := ⟨0, 200, 8, .lit 0⟩ :: loopWords }

/-- After `do_reserve_and_handle`: the capacity and the pointer its results. -/
def rC : Cut2 where
  i := 143
  ret := 114
  rs := baseRs
  regs := loopRegs
  words := eWords ++ loopWords
  dirty := [(0, 0, 400)]
  labels := labels
  ro := [2]

/-- The store of entry `len` (region 3, the slot `ptr + 24 len`, ghost 24). -/
def sC : Cut2 where
  i := 101
  ret := 114
  rs := baseRs ++ [(24, 24)]
  born := [3]
  regs := loopRegs ++ [(.r13, .var 19)]
  words := eWords ++ loopWords
  aliases := [(.bin .add .W64 (.var 22) (.var 19), 3, -24)]
  dirty := [(0, 0, 400)]
  labels := labels
  ro := [2]

end

sym_walk wEntry := run code jt [] entryC.i entryC.S
sym_walk wF := run code jt [] f1R.i f1R.S
sym_walk wM := run code jt [77] mC.i mC.S
sym_walk wB := run code jt [109] bC.i bC.S
sym_walk wH := run code jt [] hC.i hC.S
sym_walk wL := run code jt [101] lS.i lS.S
sym_walk wN := run code jt [] lN.i lN.S
sym_walk wR := run code jt [101] rC.i rC.S
sym_walk wS := run code jt [109] sC.i sC.S

@[expose] public section

/-- The frame, the writes' range. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, 400)]

/-- A register of a leaf state, `0` if unknown. -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The first `next`'s ranges: the result and the iterator. -/
def clim1 : List (Nat × Nat × Nat) := [(0, 168, 200), (0, 48, 168)]

/-- The loop's `next`'s ranges. -/
def climL : List (Nat × Nat × Nat) := [(0, 200, 232), (0, 232, 352)]

/-- `do_reserve_and_handle`'s range: the `RawVecInner`. -/
def climR : List (Nat × Nat × Nat) := [(0, 16, 32)]

/-- `do_reserve_and_handle`'s results: the capacity and the pointer. -/
def resR : List (Nat × Nat × Nat) := [(0, 16, 20), (0, 24, 19)]

/-- The capacity, at `malloc`'s call. -/
def σM : List (Nat × Sym) := [(20, regOf wF.S1 .rbx)]

/-- Into the loop: one entry stored. -/
def σB : List (Nat × Sym) := [(21, .lit 2), (22, .lit 0), (23, .lit 1)]

/-- The slot: `ptr + 24 (len - 1) + 24`. -/
def σS : List (Nat × Sym) := [(24, .bin .add .W64 (.bin .add .W64 (.var 22) (.var 19)) (.lit 24))]

/-- Back to the head: one more entry. -/
def σH : List (Nat × Sym) :=
  [(21, .bin .add .W64 (.var 21) (.lit 1)), (22, .bin .add .W64 (.lit 24) (.var 22)), (23, .var 21)]

/-- `T + 3072 (len / 128)`: the table's end, as the entry walk computes it. -/
def lastS : Sym :=
  .bin .add .W64 (.var 4) (.bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 (.var 3) (.lit 7))
    (.bin .mul .W64 (.bin .shr .W64 (.var 3) (.lit 7)) (.lit 2))) (.lit 10))

/-- The hint plus one, at the loop's reserve. -/
def hintS : Sym :=
  .ite (.not (.cmp .ult .W64 (.lit 64) (.var 26)))
    (.bin .add .W64 (.bin .sub .W64 (.lit 64) (.var 26)) (.lit 1)) (.bin .add .W64 (.lit 0) (.lit 1))

end

public section

theorem ok_entry : callOk2 [] [] res1 entryC f1C 3 wEntry.S0 lim0 clim1 [] = true ∧
    (entryC.dirty ++ lim0 ++ clim1).all (covered [] (exOf [] res1) entryC f1C) = true ∧
    wEntry.S0.reg .rdi = some (.ptr 0 168) ∧ wEntry.S0.reg .rsi = some (.ptr 0 48) ∧
    wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wEntry.S0 lim0 = true ∧
    wEntry.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 160, 8, .var 2⟩, ⟨0, 152, 8, lastS⟩,
      ⟨0, 144, 8, .var 4⟩, ⟨0, 96, 8, .lit 0⟩, ⟨0, 48, 8, .lit 0⟩, ⟨0, 352, 8, .var 1⟩,
      ⟨0, 360, 8, .var 12⟩, ⟨0, 368, 8, .var 13⟩, ⟨0, 376, 8, .var 14⟩, ⟨0, 384, 8, .var 15⟩,
      ⟨0, 392, 8, .var 7⟩] := by
  heavy_decide


theorem ok_f : callOk2 σM [(.rax, 19)] [] f1R mC 3 wF.S1 lim0 [] [] = true ∧
    (f1R.dirty ++ lim0 ++ []).all (covered σM (exOf [(.rax, 19)] []) f1R mC) = true ∧
    wF.S1.reg .rsp = some (.ptr 0 0) ∧ wF.S1.reg .rdi = some (.lit 1536) ∧
    wF.S1.reg .rbx = some (.lit 64) ∧ writesWithin wF.S1 lim0 = true := by
  heavy_decide

theorem ok_m : edgeOkF 18 [] mC bC 3 wM.S0 [] = true ∧
    (mC.dirty ++ []).all (covered [] [] mC bC) = true ∧ wM.S0.mem = [] := by
  heavy_decide

/-- `handle_error`'s argument after a refused allocation: the alignment. -/
theorem ok_m_rdi : wM.S1.reg .rdi = some (.lit 8) := by heavy_decide

theorem ok_b : edgeOkF 18 σB bC hC 3 wB.S0 (lim0 ++ [(3, 0, 24)]) = true ∧
    bC.dirty.all (covered σB [] bC hC) = true ∧
    lim0.all (covered σB [] bC hC) = true ∧
    wB.S0.mem = [⟨0, 256, 8, .var 35⟩, ⟨0, 248, 8, .var 34⟩, ⟨0, 240, 8, .var 33⟩,
      ⟨0, 232, 8, .var 25⟩, ⟨0, 288, 8, .load 0 104 8⟩, ⟨0, 280, 8, .lit 0⟩,
      ⟨0, 272, 8, .lit 64⟩, ⟨0, 264, 8, .lit 1⟩, ⟨0, 320, 8, .load 0 136 8⟩,
      ⟨0, 312, 8, .load 0 128 8⟩, ⟨0, 304, 8, .load 0 120 8⟩, ⟨0, 296, 8, .load 0 112 8⟩,
      ⟨0, 344, 8, .var 38⟩, ⟨0, 336, 8, .var 37⟩, ⟨0, 328, 8, .var 36⟩, ⟨0, 32, 8, .lit 1⟩,
      ⟨0, 24, 8, .var 19⟩, ⟨0, 16, 8, .var 20⟩, ⟨3, 8, 8, .var 31⟩, ⟨3, 0, 8, .var 30⟩,
      ⟨3, 16, 8, .var 32⟩] := by
  heavy_decide

theorem ok_h : callOk2 [] [] resL hC lC 3 wH.S0 lim0 climL [] = true ∧
    (hC.dirty ++ lim0 ++ climL).all (covered [] (exOf [] resL) hC lC) = true ∧
    wH.S0.reg .rdi = some (.ptr 0 200) ∧ wH.S0.reg .rsi = some (.ptr 0 232) ∧
    wH.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wH.S0 [(0, 0, 8)] = true := by
  heavy_decide




theorem ok_n : exitOk 400 lN.toCut wN.S0 (.var 16) (lim0 ++ [(1, 0, 24)]) = true ∧
    wN.S0.mem = [⟨1, 8, 8, .var 19⟩, ⟨1, 0, 8, .var 20⟩, ⟨1, 16, 8, .var 23⟩] := by
  heavy_decide

theorem ok_l_s : edgeOkF 18 σS lS sC 3 wL.S0 lim0 = true ∧
    (lS.dirty ++ lim0).all (covered σS [] lS sC) = true ∧ wL.S0.mem = [] := by
  heavy_decide

/-- The loop's reserve leaves: the `RawVecInner` at `16`, the length, the hint plus one. -/
theorem ok_l_r : ∀ S' ∈ [wL.S1, wL.S2, wL.S3],
    callOk2 [] [] resR lS rC 3 S' lim0 climR [] = true ∧
    (lS.dirty ++ lim0 ++ climR).all (covered [] (exOf [] resR) lS rC) = true ∧
    S'.reg .rdi = some (.ptr 0 16) ∧ S'.reg .rsp = some (.ptr 0 0) ∧
    S'.reg .rsi = some (.bin .add .W64 (.var 21) (.lit 18446744073709551615)) ∧
    writesWithin S' [(0, 0, 8)] = true := by
  heavy_decide

theorem ok_l_rdx : wL.S1.reg .rdx = some (.lit 1) ∧ wL.S2.reg .rdx = some (.lit 18446744073709551615) ∧
    wL.S3.reg .rdx = some hintS := by
  heavy_decide

theorem ok_r : edgeOkF 18 σS rC sC 3 wR.S0 lim0 = true ∧
    (rC.dirty ++ lim0).all (covered σS [] rC sC) = true ∧ wR.S0.mem = [] := by
  heavy_decide

theorem ok_s : edgeOkF 18 σH sC hC 3 wS.S0 (lim0 ++ [(3, 0, 24)]) = true ∧
    sC.dirty.all (covered σH [] sC hC) = true ∧ lim0.all (covered σH [] sC hC) = true ∧
    wS.S0.mem = [⟨0, 32, 8, .var 21⟩, ⟨3, 8, 8, .var 31⟩, ⟨3, 0, 8, .var 30⟩,
      ⟨3, 16, 8, .var 32⟩] ∧ writesWithin wS.S0 [(0, 32, 40), (3, 0, 24)] = true := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
