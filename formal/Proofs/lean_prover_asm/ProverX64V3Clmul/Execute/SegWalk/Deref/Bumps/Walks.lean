module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `bumps`: the bumps' walks and their checks

The walks from `bump(a2)`'s and `bump(a3)`'s cuts, and the checks `RowKit.Bump`'s edges take
(`EdgeChk`, the calls' `callOk2`), with the leaves' writes. `bump(a2)` spills its count to
`64(%rsp)` (`limCellAt 72`, `limOverAt 72`) and its own tests and pending count read the word at
`32(%rsp)` (ghost 34); `bump(a3)` is the kit's default case.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (EdgeChk σPageOf σCellOf highBorn)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (σPend σPendS limCell limOver limCellAt limOverAt
  climOverGrow limPendS usedS cntS countsS nbumpW)

set_option Elab.async false

sym_walk wEntry := run code jt [pageCut.i, overRet.i, 9665] entry.i entry.S

sym_walk wPage := run code jt [cellCut.i] pageCut.i pageCut.S

sym_walk wCell := run code jt [tag.i] cellCut.i cellCut.S

sym_walk wOver := run code jt [pendCut.i] overRet.i overRet.S

sym_walk wPend := run code jt [pendStore.i] pendCut.i pendCut.S

sym_walk wPendS := run code jt [tag.i] pendStore.i pendStore.S

sym_walk wEntry2 := run code jt [pageCut2.i, overRet2.i, 9665] entry2.i entry2.S

sym_walk wPage2 := run code jt [cellCut2.i] pageCut2.i pageCut2.S

sym_walk wCell2 := run code jt [derefT.tag] cellCut2.i cellCut2.S

sym_walk wOver2 := run code jt [pendCut2.i] overRet2.i overRet2.S

sym_walk wPend2 := run code jt [pendStore2.i] pendCut2.i pendCut2.S

sym_walk wPendS2 := run code jt [derefT.tag] pendStore2.i pendStore2.S

@[expose] public section

/-- The over call's leaves' checks: `Segment::over(self, c)` from the entry `A` (ESI `x`), the
overlay cell in RAX at `B`. -/
def overLeafOk (A B : Cut2) (x : Sym) (S : SState) : Bool :=
  callOk2 [] [(.rax, 23)] [] A B 3 S [(0, 0, 8), (1, 248, 256)] [(1, 0, 272)] [] &&
    writesWithin S [(0, 0, 8), (1, 248, 256)] &&
    (RowKit.low (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
      (covered [] (exOf [(.rax, 23)] []) A B) &&
    highBorn A (A.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)]) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 1 0) && S.reg .rsi == some x

/-- The writes of `used`'s word, `usedS`. -/
def UsedW (S : SState) : Prop := ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)

/-! ## `bump(a2)` -/

theorem ok_entryPage :
    EdgeChk (σPageOf pageIdx) entry pageCut 3 wEntry.S2 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok_entryOver :
    overLeafOk entry overRet a2wS wEntry.S0 = true ∧
      overLeafOk entry overRet a2wS wEntry.S1 = true := by
  decide +kernel

theorem used_entry : UsedW wEntry.S0 ∧ UsedW wEntry.S1 ∧ UsedW wEntry.S2 := by
  unfold UsedW; decide +kernel

/-- RSP at the cuts the walks start from and at the bounds panic. -/
theorem rsp_bump : entry.S.reg .rsp = some (.ptr 0 8) ∧ pageCut.S.reg .rsp = some (.ptr 0 8) ∧
    cellCut.S.reg .rsp = some (.ptr 0 8) ∧ overRet.S.reg .rsp = some (.ptr 0 8) ∧
    pendCut.S.reg .rsp = some (.ptr 0 8) ∧ pendStore.S.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S2.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- `bump(a2)`'s end: RSP, RDI the segment, R8 `a3`, R15. -/
theorem regs_tag : tag.S.reg .rsp = some (.ptr 0 8) ∧ tag.S.reg .rdi = some (.ptr 1 0) ∧
    tag.S.reg .r8 = some a3S ∧ tag.S.reg .r15 = some (.var 15) := by decide +kernel

theorem ok_pageCell : EdgeChk (σCellOf cellOffS) pageCut cellCut 3 wPage.S0 [] = true := by
  decide +kernel

theorem ok_cellTag :
    EdgeChk RowKit.σCnt cellCut tag 3 wCell.S0 (limCellAt 72) = true := by
  decide +kernel

theorem mem_cell : (∀ i < 4, findWrite 3 (24 + i) wCell.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 1 (260 + i) wCell.S0.mem = some (.un .trunc .W32 countsS, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wCell.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

theorem ok_overPend : EdgeChk σPend overRet pendCut 3 wOver.S0 (limOverAt 72) = true := by
  decide +kernel

theorem ok_overGrow : callOk2 σPend [] [] overRet pendCut 3 wOver.S1 ((0, 0, 8) :: limOverAt 72)
      climOverGrow [] = true ∧
    writesWithin wOver.S1 ((0, 0, 8) :: limOverAt 72) = true ∧
    (RowKit.low (overRet.dirty ++ (0, 0, 8) :: limOverAt 72 ++ climOverGrow)).all
      (covered σPend [] overRet pendCut) = true ∧
    highBorn overRet (overRet.dirty ++ (0, 0, 8) :: limOverAt 72 ++ climOverGrow) = true ∧
    wOver.S1.reg .rdi = some (.ptr 1 48) ∧ wOver.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem mem_over : (∀ i < 4, findWrite 3 (24 + i) wOver.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 3 (24 + i) wOver.S1.mem = some (cntS, i)) := by
  decide +kernel

theorem ok_pendStore : EdgeChk σPendS pendCut pendStore 3 wPend.S0 [] = true := by
  decide +kernel

theorem ok_pendTag :
    EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] pendStore tag 3 wPendS.S0 limPendS =
      true := by
  decide +kernel

theorem mem_pendS :
    (∀ i < 8, findWrite 1 (64 + i) wPendS.S0.mem = some (.bin .add .W64 (.var 36) (.lit 1), i)) ∧
    (∀ i < 1, findWrite 3 (0 + i) wPendS.S0.mem =
      some (.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37)), i)) ∧
    (∀ i < 4, findWrite 3 (4 + i) wPendS.S0.mem = some (.un .trunc .W32 a2wS, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wPendS.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

/-! ## `bump(a3)` -/

theorem ok2_entryPage :
    EdgeChk (σPageOf pageIdx) entry2 pageCut2 3 wEntry2.S2 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok2_entryOver :
    overLeafOk entry2 overRet2 acS wEntry2.S0 = true ∧
      overLeafOk entry2 overRet2 acS wEntry2.S1 = true := by
  decide +kernel

theorem used2_entry : UsedW wEntry2.S0 ∧ UsedW wEntry2.S1 ∧ UsedW wEntry2.S2 := by
  unfold UsedW; decide +kernel

/-- `bump(a3)`: RSP at the cuts the walks start from and at the bounds panic. -/
theorem rsp2_bump : entry2.S.reg .rsp = some (.ptr 0 8) ∧ pageCut2.S.reg .rsp = some (.ptr 0 8) ∧
    cellCut2.S.reg .rsp = some (.ptr 0 8) ∧ overRet2.S.reg .rsp = some (.ptr 0 8) ∧
    pendCut2.S.reg .rsp = some (.ptr 0 8) ∧ pendStore2.S.reg .rsp = some (.ptr 0 8) ∧
    wEntry2.S2.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- `bump(a3)`'s end: its registers. -/
theorem regs_tag2 : tag2.S.reg .rsp = some (.ptr 0 8) ∧ tag2.S.reg .r15 = some (.var 15) ∧
    tag2.S.reg .rdx = some (.ptr 1 0) ∧ tag2.S.reg .r14 = some (.var 40) := by decide +kernel

theorem ok2_pageCell : EdgeChk (σCellOf cellOffS) pageCut2 cellCut2 3 wPage2.S0 [] = true := by
  decide +kernel

theorem ok2_cellTag :
    EdgeChk RowKit.σCnt cellCut2 tag2 3 wCell2.S0 limCell = true := by
  decide +kernel

theorem mem2_cell : (∀ i < 4, findWrite 3 (24 + i) wCell2.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 1 (260 + i) wCell2.S0.mem = some (.un .trunc .W32 countsS, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wCell2.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

theorem ok2_overPend : EdgeChk σPend overRet2 pendCut2 3 wOver2.S0 limOver = true := by
  decide +kernel

theorem ok2_overGrow : callOk2 σPend [] [] overRet2 pendCut2 3 wOver2.S1 ((0, 0, 8) :: limOver)
      climOverGrow [] = true ∧
    writesWithin wOver2.S1 ((0, 0, 8) :: limOver) = true ∧
    (RowKit.low (overRet2.dirty ++ (0, 0, 8) :: limOver ++ climOverGrow)).all
      (covered σPend [] overRet2 pendCut2) = true ∧
    highBorn overRet2 (overRet2.dirty ++ (0, 0, 8) :: limOver ++ climOverGrow) = true ∧
    wOver2.S1.reg .rdi = some (.ptr 1 48) ∧ wOver2.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem mem2_over : (∀ i < 4, findWrite 3 (24 + i) wOver2.S0.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 3 (24 + i) wOver2.S1.mem = some (cntS, i)) := by
  decide +kernel

theorem ok2_pendStore : EdgeChk σPendS pendCut2 pendStore2 3 wPend2.S0 [] = true := by
  decide +kernel

theorem ok2_pendTag :
    EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] pendStore2 tag2 3 wPendS2.S0
      limPendS = true := by
  decide +kernel

theorem mem2_pendS :
    (∀ i < 8, findWrite 1 (64 + i) wPendS2.S0.mem = some (.bin .add .W64 (.var 36) (.lit 1), i)) ∧
    (∀ i < 1, findWrite 3 (0 + i) wPendS2.S0.mem =
      some (.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37)), i)) ∧
    (∀ i < 4, findWrite 3 (4 + i) wPendS2.S0.mem = some (.un .trunc .W32 acS, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wPendS2.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps
