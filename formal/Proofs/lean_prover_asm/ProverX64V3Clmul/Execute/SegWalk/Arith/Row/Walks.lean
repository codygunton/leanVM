module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: `bump`'s walks and their checks

The walks from `bump(c)`'s cuts, and the checks `RowKit.Bump`'s edges take (`EdgeChk`, the calls'
`callOk2`), with the leaves' writes. `bump`'s last leaves test the op's tag (ghost 32) and go to
`MUL`'s or `XOR`'s drain; each check holds for both tables.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (EdgeChk σPageOf σCellOf highBorn σPend σPendS
  limCell limOver climOverGrow limPendS usedS cntS countsS nbumpW)

set_option Elab.async false

sym_walk wEntry := run code jt [pageCut.i, overRet.i, 9665] entry.i entry.S

sym_walk wPage := run code jt [cellCut.i] pageCut.i pageCut.S

sym_walk wCell := run code jt [mulT.tag, xorT.tag] cellCut.i cellCut.S

sym_walk wOver := run code jt [pendCut.i] overRet.i overRet.S

sym_walk wPend := run code jt [pendStore.i] pendCut.i pendCut.S

sym_walk wPendS := run code jt [mulT.tag, xorT.tag] pendStore.i pendStore.S

@[expose] public section

/-- The over call's leaves' checks: `Segment::over(self, c)`, the overlay cell in RAX. -/
def overLeafOk (S : SState) : Bool :=
  callOk2 [] [(.rax, 23)] [] entry overRet 3 S [(0, 0, 8), (1, 248, 256)] [(1, 0, 272)] [] &&
    writesWithin S [(0, 0, 8), (1, 248, 256)] &&
    (RowKit.low (entry.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
      (covered [] (exOf [(.rax, 23)] []) entry overRet) &&
    highBorn entry (entry.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)]) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 1 0) && S.reg .rsi == some acS

/-- The writes of `used`'s word, `usedS`. -/
def UsedW (S : SState) : Prop := ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)

/-! ## The entry's leaves -/

theorem ok_entryPage : EdgeChk (σPageOf pageIdx) entry pageCut 3 wEntry.S2 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok_entryOver : overLeafOk wEntry.S0 = true ∧ overLeafOk wEntry.S1 = true := by
  decide +kernel

theorem used_entry : UsedW wEntry.S0 ∧ UsedW wEntry.S1 ∧ UsedW wEntry.S2 := by
  unfold UsedW; decide +kernel

/-- RSP at the cuts the walks start from and at the bounds panic. -/
theorem rsp_bump : entry.S.reg .rsp = some (.ptr 0 8) ∧ pageCut.S.reg .rsp = some (.ptr 0 8) ∧
    cellCut.S.reg .rsp = some (.ptr 0 8) ∧ overRet.S.reg .rsp = some (.ptr 0 8) ∧
    pendCut.S.reg .rsp = some (.ptr 0 8) ∧ pendStore.S.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S2.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- `bump(c)`'s end: RSP and R15, its words. -/
theorem tagC_ok : ∀ T ∈ [mulT, xorT], (tagC T).S.reg .rsp = some (.ptr 0 8) ∧
    (tagC T).S.reg .r15 = some (.var 15) := by decide +kernel

/-! ## An own cell -/

theorem ok_pageCell : EdgeChk (σCellOf cellOffS) pageCut cellCut 3 wPage.S0 [] = true := by
  decide +kernel

theorem ok_cellTag : ∀ T ∈ [mulT, xorT],
    EdgeChk RowKit.σCnt cellCut (tagC T) 3 wCell.S0 limCell = true := by
  decide +kernel

theorem mem_cell : (∀ i < 4, findWrite 3 (24 + i) wCell.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 1 (260 + i) wCell.S0.mem = some (.un .trunc .W32 countsS, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wCell.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

/-! ## Another cell -/

theorem ok_overPend : EdgeChk σPend overRet pendCut 3 wOver.S0 limOver = true := by
  decide +kernel

theorem ok_overGrow : callOk2 σPend [] [] overRet pendCut 3 wOver.S1 ((0, 0, 8) :: limOver)
      climOverGrow [] = true ∧
    writesWithin wOver.S1 ((0, 0, 8) :: limOver) = true ∧
    (RowKit.low (overRet.dirty ++ (0, 0, 8) :: limOver ++ climOverGrow)).all
      (covered σPend [] overRet pendCut) = true ∧
    highBorn overRet (overRet.dirty ++ (0, 0, 8) :: limOver ++ climOverGrow) = true ∧
    wOver.S1.reg .rdi = some (.ptr 1 48) ∧ wOver.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem mem_over : (∀ i < 4, findWrite 3 (24 + i) wOver.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 3 (24 + i) wOver.S1.mem = some (cntS, i)) := by
  decide +kernel

theorem ok_pendStore : EdgeChk σPendS pendCut pendStore 3 wPend.S0 [] = true := by
  decide +kernel

theorem ok_pendTag : ∀ T ∈ [mulT, xorT],
    EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] pendStore (tagC T) 3 wPendS.S0 limPendS =
      true := by
  decide +kernel

theorem mem_pendS :
    (∀ i < 8, findWrite 1 (64 + i) wPendS.S0.mem = some (.bin .add .W64 (.var 36) (.lit 1), i)) ∧
    (∀ i < 1, findWrite 3 (0 + i) wPendS.S0.mem =
      some (.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37)), i)) ∧
    (∀ i < 4, findWrite 3 (4 + i) wPendS.S0.mem = some (.un .trunc .W32 (.var 30), i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wPendS.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
