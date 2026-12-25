module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): the values' loop's walks

`WitnessStack`'s values' loop (`WitnessStack.LoopCode`) at its copy in `WitnessHeap`, the head at
671: the same code as `WitnessStack`'s at 950, its walks and their leaves' checks for `cutsAt 671`
(`loopCode`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Cuts Walks WalkOf flagT offT idxT σPg)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg limAb)
open WitnessStack (headAt ensAt pgSlotAt cellAt storedAt gretAt growAt evSlotAt linkedAt
  afterSpreadAt exitAt cutsAt LoopCode HdLeaf XLeaf rg σHE limHF usedT xCond dirtyRs)

@[expose] public section

/-- `WitnessHeap`'s loop, its head at 671. -/
abbrev head : Cut2 := headAt 671
abbrev ens : Cut2 := ensAt 671
abbrev pgSlot : Cut2 := pgSlotAt 671
abbrev cell : Cut2 := cellAt 671
abbrev stored : Cut2 := storedAt 671
abbrev gret : Cut2 := gretAt 671
abbrev grow : Cut2 := growAt 671
abbrev evSlot : Cut2 := evSlotAt 671
abbrev linked : Cut2 := linkedAt 671
abbrev afterSpread : Cut2 := afterSpreadAt 671
abbrev exit : Cut2 := exitAt 671

end

set_option Elab.async false

sym_walk wH := run code jt [ens.i] head.i head.S
sym_walk wN := run code jt [pgSlot.i, 9665] ens.i ens.S
sym_walk wP := run code jt [cell.i] pgSlot.i pgSlot.S
sym_walk wC := run code jt [stored.i, exit.i] cell.i cell.S
sym_walk wT := run code jt [grow.i, linked.i] stored.i stored.S
sym_walk wR := run code jt [grow.i] gret.i gret.S
sym_walk wG := run code jt [evSlot.i] grow.i grow.S
sym_walk wV := run code jt [linked.i] evSlot.i evSlot.S
sym_walk wL := run code jt [exit.i] linked.i linked.S
sym_walk wS := run code jt [exit.i] afterSpread.i afterSpread.S
sym_walk wX := run code jt [head.i, 250] exit.i exit.S

public section

/-! ## The leaves' checks -/

/-- To the page's slot: its address, the not-own flag, the cell's offset, the page's index. -/
def σN (S : SState) : List (Nat × Sym) := σPg (rg S .rbp) (rg S .rax) (rg S .rcx)

theorem ok_N_regs : rg wN.S0 .rbp = flagT (.reg .rbp) ∧ rg wN.S2 .rbp = flagT (.reg .rbp) ∧
    rg wN.S2 .rax = offT ∧ rg wN.S2 .rcx = idxT ∧
    rg wN.S4 .rbp = .lit 0 ∧ rg wN.S4 .rax = offT ∧ rg wN.S4 .rcx = idxT := by decide +kernel

theorem ok_NO (S : SState) (hS : S = wN.S0) :
    callOk2 [(34, flagT (.reg .rbp))] [(.rax, 22)] [] ens cell 2 S limCall climSeg [] = true ∧
    writesWithin S limCall = true ∧
    (ens.dirty ++ limCall ++ climSeg).all
      (covered [(34, flagT (.reg .rbp))] (exOf [(.rax, 22)] []) ens cell) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 1 0) ∧
    S.reg .rsi = some (.un .trunc .W32 (.var 33)) := by
  subst hS; decide +kernel

theorem ok_NP (S : SState) (hS : S = wN.S2 ∨ S = wN.S4) :
    edgeOk2 (σN S) ens pgSlot 2 S [] = true ∧ ens.dirty.all (covered (σN S) [] ens pgSlot) = true := by
  rcases hS with rfl | rfl <;> decide +kernel

theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_PC : edgeOk2 [(22, rg wP.S0 .rax)] pgSlot cell 2 wP.S0 [] = true ∧
    pgSlot.dirty.all (covered [(22, rg wP.S0 .rax)] [] pgSlot cell) = true ∧
    rg wP.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

/-- The store: its edge, the old state, the word's lanes, the state `written`, the count kept. -/
theorem ok_CT : edgeOk2 [(48, .un (.zext .W8) .W32 (.load 2 28 1))] cell stored 2 wC.S0
      [(2, 0, 32)] = true ∧
    dirtyRs.all (covered [(48, .un (.zext .W8) .W32 (.load 2 28 1))] [] cell stored) = true ∧
    (∀ i < 8, findWrite 2 (0 + i) wC.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S0.mem = some (.var 32, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (24 + i) wC.S0.mem = none) := by decide +kernel

theorem ok_CX (S : SState) (hS : S = wC.S1 ∨ S = wC.S2 ∨ S = wC.S4) :
    edgeOk2 [] cell exit 2 S limAb = true ∧ (∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i)) := by
  rcases hS with rfl | rfl | rfl <;> decide +kernel

theorem ok_CS : edgeOk2 [] cell exit 2 wC.S3 [] = true := by decide +kernel

theorem ok_TL : edgeOk2 [] stored linked 2 wT.S0 [] = true ∧
    stored.dirty.all (covered [] [] stored linked) = true := by decide +kernel

theorem ok_TG : edgeOk2 [(38, .load 1 16 8)] stored grow 2 wT.S1 [] = true ∧
    stored.dirty.all (covered [(38, .load 1 16 8)] [] stored grow) = true := by decide +kernel

theorem ok_TGc : callOk2 [(38, .load 1 16 8)] [] [] stored gret 2 wT.S2 limCall climSeg [] = true ∧
    writesWithin wT.S2 limCall = true ∧
    (stored.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] stored gret) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_RG : edgeOk2 [] gret grow 2 wR.S0 [] = true ∧
    gret.dirty.all (covered [] [] gret grow) = true := by decide +kernel

theorem ok_GV :
    edgeOk2 [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]
      grow evSlot 2 wG.S0 [] = true ∧
    grow.dirty.all (covered [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))),
      (39, .load 1 8 8)] [] grow evSlot) = true := by decide +kernel

theorem ok_VL : edgeOk2 [] evSlot linked 2 wV.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] evSlot linked) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wV.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wV.S0.mem = some (.un .trunc .W32 (.var 33), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wV.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wV.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wV.S0.mem = some (.var 32, i)) := by decide +kernel

theorem ok_LS : callOk2 [] [] [] linked afterSpread 2 wL.S0 limCall climSeg [] = true ∧
    writesWithin wL.S0 limCall = true ∧
    (linked.dirty ++ limCall ++ climSeg).all (covered [] [] linked afterSpread) = true ∧
    wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.ptr 1 0) ∧
    wL.S0.reg .rsi = some (.un .trunc .W32 (.var 33)) ∧ wL.S0.reg .rdx = some (.ptr 0 200) := by
  decide +kernel

theorem ok_LX : edgeOk2 [] linked exit 2 wL.S1 [] = true ∧
    linked.dirty.all (covered [] [] linked exit) = true := by decide +kernel

theorem ok_SX : edgeOk2 [] afterSpread exit 2 wS.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exit) = true := by decide +kernel

/-! ## The walks -/

/-- **The loop's walks**, each leaf of its kind. -/
theorem walks : Walks (cutsAt 671) jt where
  n := .of wN
    ⟨.inl ⟨rfl, by decide +kernel, _, _, rfl, (ok_NO _ rfl).1, (ok_NO _ rfl).2.1,
        (ok_NO _ rfl).2.2.1, (ok_NO _ rfl).2.2.2.1, (ok_NO _ rfl).2.2.2.2.1, (ok_NO _ rfl).2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, (ok_NP _ (.inl rfl)).1, (ok_NP _ (.inl rfl)).2⟩),
      .inl ⟨rfl, by decide +kernel, _, _, rfl, (ok_NO _ rfl).1, (ok_NO _ rfl).2.1,
        (ok_NO _ rfl).2.2.1, (ok_NO _ rfl).2.2.2.1, (ok_NO _ rfl).2.2.2.2.1, (ok_NO _ rfl).2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, (ok_NP _ (.inl rfl)).1, (ok_NP _ (.inl rfl)).2⟩),
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inr ⟨by decide +kernel, ok_N_regs.2.2.2.2.1⟩,
        ok_N_regs.2.2.2.2.2.1, ok_N_regs.2.2.2.2.2.2, (ok_NP _ (.inr rfl)).1,
        (ok_NP _ (.inr rfl)).2⟩), trivial⟩
  p := .of wP ⟨⟨rfl, _, ok_PC.2.2, ok_PC.1, ok_PC.2.1⟩, trivial⟩
  c := .of wC
    ⟨.inl ⟨rfl, by decide +kernel, _, rfl, ok_CT.1, ok_CT.2.1, ok_CT.2.2.1, ok_CT.2.2.2.1,
        ok_CT.2.2.2.2.1, ok_CT.2.2.2.2.2.1, ok_CT.2.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inl rfl)).1, (ok_CX _ (.inl rfl)).2⟩),
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inr (.inl rfl))).1,
        (ok_CX _ (.inr (.inl rfl))).2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, ok_CS⟩),
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inr (.inr rfl))).1,
        (ok_CX _ (.inr (.inr rfl))).2⟩), trivial⟩
  t := .of wT
    ⟨.inl ⟨rfl, by decide +kernel, ok_TL.1, ok_TL.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, _, rfl, ok_TG.1, ok_TG.2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, _, rfl, ok_TGc.1, ok_TGc.2.1, ok_TGc.2.2.1,
        ok_TGc.2.2.2.1, ok_TGc.2.2.2.2⟩), trivial⟩
  r := .inr (.of wR ⟨⟨rfl, ok_RG.1, ok_RG.2⟩, trivial⟩)
  g := .of wG ⟨⟨rfl, _, _, rfl, rfl, ok_GV.1, ok_GV.2⟩, trivial⟩
  v := .of wV ⟨⟨rfl, ok_VL.1, ok_VL.2.1, ok_VL.2.2⟩, trivial⟩
  l := .of wL
    ⟨.inl ⟨rfl, by decide +kernel, ok_LS.1, ok_LS.2.1, ok_LS.2.2.1, ok_LS.2.2.2.1,
        ok_LS.2.2.2.2.1, ok_LS.2.2.2.2.2.1, ok_LS.2.2.2.2.2.2⟩,
      .inr ⟨rfl, by decide +kernel, ok_LX.1, ok_LX.2⟩, trivial⟩
  a := .of wS ⟨⟨rfl, ok_SX.1, ok_SX.2⟩, trivial⟩

/-! ## The loop's head and its end -/

theorem ok_HE : edgeOk2 (σHE wH.S0) head ens 2 wH.S0 (limHF ++ [(1, 248, 256)]) = true ∧
    (head.dirty ++ (limHF ++ [(1, 248, 256)])).all (covered (σHE wH.S0) [] head ens) = true := by
  decide +kernel

theorem ok_HE_used : σHE wH.S0 = [(47, usedT)] := by decide +kernel

/-- `exit`'s walk writes nothing; RSP, R13 `24 (j + 1)`, RBX the next cell, R15. -/
theorem ok_X : writesWithin wX.S0 [] = true ∧ wX.S0.reg .rsp = some (.ptr 0 8) ∧
    wX.S0.reg .r13 = some (.bin .add .W64 (.lit 24) (.var 50)) ∧
    wX.S0.reg .rbx = some (.bin .add .W32 (.var 33) (.lit 1)) ∧
    wX.S0.reg .r15 = some (.var 15) := by decide +kernel

/-- **`WitnessHeap`'s loop.** -/
@[expose] def loopCode : LoopCode where
  i := 671
  jt := jt
  walks := walks
  hd := .of wH ⟨⟨rfl, ok_HE.1, ok_HE.2, ok_HE_used⟩, trivial⟩
  ex := .of wX ⟨⟨ok_X.1, ok_X.2.1, ok_X.2.2.1, ok_X.2.2.2.1, ok_X.2.2.2.2, .inl ⟨rfl,
      List.mem_cons_self⟩⟩, ⟨ok_X.1, ok_X.2.1, ok_X.2.2.1, ok_X.2.2.2.1, ok_X.2.2.2.2,
      .inr ⟨rfl, List.mem_cons_self⟩⟩, trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
