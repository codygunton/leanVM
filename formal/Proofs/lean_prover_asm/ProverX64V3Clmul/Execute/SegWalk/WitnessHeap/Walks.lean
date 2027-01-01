module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [599] entry.i entry.S
sym_walk wAfterErr0 := run code jt [599, 10079] afterErr0.i afterErr0.S
sym_walk wHbCall := run code jt [] hbCall.i hbCall.S
sym_walk wHbRet := run code jt [608] hbRet.i hbRet.S
sym_walk wAfterErrHb := run code jt [9580] afterErrHb.i afterErrHb.S
sym_walk wHbOk := run code jt [626] hbOk.i hbOk.S
sym_walk wAfterErrRun := run code jt [626, 9593] afterErrRun.i afterErrRun.S
sym_walk wChk := run code jt [10667] popAt.chk.i popAt.chk.S
sym_walk wChkC := run code jt [10667, 635] popAt.chk.i popAt.chk.S
sym_walk wCall := run code jt [] 635 wChkC.S1
sym_walk wPopRet := run code jt [250, 671] popAt.popRet.i popAt.popRet.S

@[expose] public section

/-- `heap_base`'s call: its result's 72 bytes at `2672(%rsp)` and the segment; its result's first
8 bytes the result (ghost 48). -/
def climHb : List (Nat × Nat × Nat) := [(0, 2680, 2752), (1, 0, 272)]
def resHb : List (Nat × Nat × Nat) := [(0, 2680, 48)]

/-- `heap_base`'s result's tag test: not `-1` (an `Err`). -/
def hbTagC : SBool :=
  .not (.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 48)) (.lit 18446744073709551615))

/-- The run's test `hb + lo + len ≤ MAX_CELLS` (`< MAX_CELLS + 1`). -/
def runC : SBool :=
  .cmp .ult .W64 (.bin .add .W64 hbLoSym (.un (.bytes 0 4) .W64 (.var 36))) (.lit 268435457)

/-- The cell's test `a < MAX_CELLS`. -/
def cellC : SBool := .cmp .ult .W64 aSym (.lit 268435456)

/-- `ExecError::new`'s niche test: not `-1`. -/
def nicheC : SBool := .not (.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))

end

public section

/-- The entry's leaves: the cell within `MAX_CELLS` (to `hbCall`), `ExecError::new`. -/
theorem ok_entryHb : edgeOk2 [] entry hbCall 3 wEntry.S0 [] = true ∧
    entry.dirty.all (covered [] [] entry hbCall) = true := by decide +kernel

theorem ok_entryErr :
    callOk2 [] [] errRes entry afterErr0 3 wEntry.S1 WitnessStack.limErr errClim [] = true ∧
    writesWithin wEntry.S1 WitnessStack.limErr = true ∧
    (entry.dirty ++ WitnessStack.limErr ++ errClim).all
      (covered [] (exOf [] errRes) entry afterErr0) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧
    wEntry.S1.reg .rdi = some (.ptr 0 200) ∧ wEntry.S1.reg .rcx = some (.ptr 0 536) ∧
    wEntry.S1.reg .rsi = some (.var 37) ∧
    (∀ i < 4, findWrite 0 (536 + i) wEntry.S1.mem = some (.lit 6, i)) := by decide +kernel

theorem ok_oomExit : edgeOk2 [] afterErr0 exitOom 3 wAfterErr0.S0 [] = true ∧
    afterErr0.dirty.all (covered [] [] afterErr0 exitOom) = true := by decide +kernel

/-- `heap_base`'s call: RDI the result at `2672(%rsp)`, RSI the segment, EDX the cell. -/
theorem ok_hbCall : callOk2 [] [] resHb hbCall hbRet 3 wHbCall.S0 WitnessStack.limRet climHb [] =
      true ∧ writesWithin wHbCall.S0 WitnessStack.limRet = true ∧
    (hbCall.dirty ++ WitnessStack.limRet ++ climHb).all
      (covered [] (exOf [] resHb) hbCall hbRet) = true ∧
    wHbCall.S0.reg .rsp = some (.ptr 0 0) ∧ wHbCall.S0.reg .rdi = some (.ptr 0 2680) ∧
    wHbCall.S0.reg .rsi = some (.ptr 1 0) ∧ wHbCall.S0.reg .rdx = some aSym := by decide +kernel

theorem ok_hbErr :
    callOk2 [] [] errRes hbRet afterErrHb 3 wHbRet.S0 WitnessStack.limRet errClim [] = true ∧
    writesWithin wHbRet.S0 WitnessStack.limRet = true ∧
    (hbRet.dirty ++ WitnessStack.limRet ++ errClim).all
      (covered [] (exOf [] errRes) hbRet afterErrHb) = true ∧
    wHbRet.S0.reg .rsp = some (.ptr 0 0) ∧ wHbRet.S0.reg .rdi = some (.ptr 0 200) ∧
    wHbRet.S0.reg .rcx = some (.ptr 0 ((2672 + 8 : Nat) : Int)) ∧
    wHbRet.S0.reg .rsi = some (.var 37) := by decide +kernel

theorem ok_hbOk : edgeOk2 [] hbRet hbOk 3 wHbRet.S1 [] = true ∧
    hbRet.dirty.all (covered [] [] hbRet hbOk) = true := by decide +kernel

theorem ok_hbExit : edgeOk2 [] afterErrHb exitHb 3 wAfterErrHb.S0 [] = true ∧
    afterErrHb.dirty.all (covered [] [] afterErrHb exitHb) = true := by decide +kernel

/-- `hbOk`'s leaves: the run within `MAX_CELLS` (to the pop's `chk`, the run's base ghost 47),
`ExecError::new`. -/
theorem ok_hbChk : edgeOk2 [(47, hbLoSym)] hbOk popAt.chk 3 wHbOk.S0 [] = true ∧
    hbOk.dirty.all (covered [(47, hbLoSym)] [] hbOk popAt.chk) = true := by decide +kernel

theorem ok_runErr :
    callOk2 [] [] errRes hbOk afterErrRun 3 wHbOk.S1 WitnessStack.limErr errClim [] = true ∧
    writesWithin wHbOk.S1 WitnessStack.limErr = true ∧
    (hbOk.dirty ++ WitnessStack.limErr ++ errClim).all
      (covered [] (exOf [] errRes) hbOk afterErrRun) = true ∧
    wHbOk.S1.reg .rsp = some (.ptr 0 0) ∧
    wHbOk.S1.reg .rdi = some (.ptr 0 200) ∧ wHbOk.S1.reg .rcx = some (.ptr 0 536) ∧
    wHbOk.S1.reg .rsi = some (.var 37) ∧
    (∀ i < 4, findWrite 0 (536 + i) wHbOk.S1.mem = some (.lit 6, i)) := by decide +kernel

theorem ok_runExit : edgeOk2 [] afterErrRun exitRun 3 wAfterErrRun.S0 [] = true ∧
    afterErrRun.dirty.all (covered [] [] afterErrRun exitRun) = true := by decide +kernel

/-! ## The pop -/

theorem ok_pop : WitnessStack.ChkPop popAt wChk.S1 := by
  unfold WitnessStack.ChkPop; decide +kernel

theorem ok_popErr : WitnessStack.PopErr popAt wPopRet.S0 := by
  unfold WitnessStack.PopErr; decide +kernel

theorem ok_popEmpty : WitnessStack.PopEmpty wPopRet.S1 := by
  unfold WitnessStack.PopEmpty; decide +kernel

theorem ok_popHead : WitnessStack.PopHead wPopRet.S2 := by
  unfold WitnessStack.PopHead; decide +kernel

/-- **`WitnessHeap`'s pop.** -/
@[expose] def popCode : WitnessStack.PopCode where
  toPopAt := popAt
  jt := jt
  chkW := .of wChk ⟨.inl ⟨rfl, by decide +kernel⟩, .inr ⟨rfl, by decide +kernel, ok_pop⟩, trivial⟩
  popW := .of wPopRet ⟨.inl ⟨rfl, by decide +kernel, ok_popErr⟩,
    .inr (.inl ⟨rfl, by decide +kernel, by decide +kernel, ok_popEmpty⟩),
    .inr (.inr ⟨rfl, by decide +kernel, by decide +kernel, ok_popHead⟩), trivial⟩
  roOk := by decide

/-- **`WitnessHeap`'s pop, cut at its call** (635). -/
theorem popCode_cut : WitnessStack.CallCut popCode 635 :=
  ⟨wChkC.S1, .of wChkC ⟨.inl ⟨rfl, by decide +kernel⟩, .inr ⟨rfl, rfl⟩, trivial⟩, by unfold WitnessStack.CallS; decide +kernel, _, _, wCall,
    by unfold WitnessStack.ChkPop; decide +kernel⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
