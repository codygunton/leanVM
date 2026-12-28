module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: `bump`'s and the tag's walks

The walks from `bump(c)`'s cuts (`Unplaced.Cuts`), and the checks `RowKit.Bump`'s edges take
(`EdgeChk`, the calls' `callOk2`), with the leaves' writes. The entry's walk has ten leaves: the
call of `Segment::over` for a cell outside both own ranges (four), an own cell's page (three), and
the page table's bound (three, `.LBB520_1682`, dead: the own cells lie in the pages). Both an own
cell and any other end at `tagCut` (7330).

The tag walk (`tagCut`, 7330), RBP the literal `j` (`tagJ`): the old count to `2180 + 4 j`, `j + 1`, R13 plus `16`; `j + 1 = written` on
through `.LBB520_1225` (`2080` to `2112` zeroed) to the row (8143), else to the head (7336).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit (EdgeChk σPageOf σCellOf highBorn)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (σPend σPendS limCellAt limOverAt climOverGrow
  limPendS usedS nbumpW)

set_option Elab.async false

sym_walk wB := run code jt [pageCut.i, overRet.i, 10575] bump.i bump.S

sym_walk wPg := run code jt [cellCut.i] pageCut.i pageCut.S

sym_walk wCe := run code jt [tagCut.i] cellCut.i cellCut.S

sym_walk wO := run code jt [pendCut.i, pendCut2.i] overRet.i overRet.S

sym_walk wPd := run code jt [pendStore.i] pendCut.i pendCut.S

sym_walk wPd2 := run code jt [pendStore.i] pendCut2.i pendCut2.S

sym_walk wPs := run code jt [tagCut.i] pendStore.i pendStore.S

@[expose] public section

/-- The over call's leaves' checks: `Segment::over(self, c)` (ESI the cell's `u32`), the overlay
cell in RAX. -/
def overLeafOk (S : SState) : Bool :=
  callOk2 [] [(.rax, 23)] [] bump overRet 3 S [(0, 0, 8), (1, 248, 256)] [(1, 0, 272)] [] &&
    writesWithin S [(0, 0, 8), (1, 248, 256)] &&
    (RowKit.low (bump.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
      (covered [] (exOf [(.rax, 23)] []) bump overRet) &&
    highBorn bump (bump.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)]) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 1 0) &&
    S.reg .rsi == some (.un .trunc .W32 (.var 30))

/-- The writes of `used`'s word, `usedS`. -/
def UsedW (S : SState) : Prop := ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)

/-- The count as the code writes it, `count + 1` truncated (`leal 1(%r14)`). -/
def cntK : Sym := .un .trunc .W32 (.bin .add .W64 (.load 3 24 4) (.lit 1))

/-- `counts = max(counts, count + 1)` as the code writes it (`cmoval`). -/
def countsK : Sym :=
  .un .trunc .W32 (.ite (.and (.not (.cmp .ult .W32 cntK (.load 1 260 4)))
    (.not (.cmp .eq .W32 cntK (.load 1 260 4)))) cntK (.load 1 260 4))

/-- The pending count's `nbump` byte as the code stores it from `48(%rsp)`. -/
def nbK : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 nbS))

/-- The overlay cell's count spilled at `48(%rsp)` (region 0's `56`). -/
abbrev oSp : Nat := 56

/-- The next iteration's R13, as the tag walk forms it. -/
def r13N : Sym := .bin .add .W64 (.lit 16) r13S

/-- The tag walk's writes: `2080` to `2112` zeroed (to the row only), the old count at
`2180 + 4 j`. -/
def limG : List (Nat × Nat × Nat) := [(0, 2088, 2120), (0, 2188, 2240)]

/-- The tag walk's writes for the cell `j`. -/
def limJ (j : Nat) : List (Nat × Nat × Nat) := [(0, 2088, 2120), (0, 2188 + 4 * j, 2192 + 4 * j)]

/-- `tagCut`'s state with RBP the literal `j`. -/
def tagJ (j : Nat) : SState := tagCut.S.setReg .rbp (some (.lit j))

/-- A tag walk's leaf: its writes, the count stored, the next iteration's registers. -/
def TagLeafOk (j : Nat) (S : SState) : Bool :=
  writesWithin S (limJ j) && S.reg .rcx == some (.var 51) && S.reg .r13 == some r13N &&
    S.reg .rbp == some (.lit (j + 1)) && S.reg .rbx == some (.ptr 1 0) &&
    S.reg .rsp == some (.ptr 0 8) && S.reg .r15 == some (.var 15) &&
    (List.range 4).all fun b ↦
      findWrite 0 (2188 + 4 * j + b) S.mem == some (.un .trunc .W32 (.var 90), b)

/-- The row's placed fills zeroed (`2080` to `2112`). -/
def ZeroOk (S : SState) : Bool :=
  (List.range 4).all fun i ↦ (List.range 8).all fun b ↦
    findWrite 0 (2088 + 8 * i + b) S.mem == some (.lit 0, b)

/-- The tag walk's test, `written = j + 1`. -/
def lastB (j : Nat) : SBool := .cmp .eq .W64 (.var 52) (.lit (j + 1))

/-- **The tag walk's leaves**: `written = j + 1` to the row (8143), else to the head (7336). -/
def tagChk (j : Nat) : Option (List Leaf) → Bool
  | some [l0, l1] =>
    decide (l0.conds = [(lastB j, true)]) && decide (l0.stop = .at 8143) && TagLeafOk j l0.S &&
      ZeroOk l0.S && decide (l1.conds = [(lastB j, false)]) && decide (l1.stop = .at 7336) &&
      TagLeafOk j l1.S
  | _ => false

end

public section

/-! ## The entry's leaves -/

theorem ok_entryPage : EdgeChk (σPageOf pageIdx) bump pageCut 3 wB.S2 [(1, 248, 256)] = true := by
  decide +kernel

theorem ok_entryOver : overLeafOk wB.S0 = true ∧ overLeafOk wB.S1 = true := by
  decide +kernel

theorem used_entry : UsedW wB.S0 ∧ UsedW wB.S1 ∧ UsedW wB.S2 := by
  unfold UsedW; decide +kernel

/-- RSP at the cuts the walks start from. -/
theorem rsp_bump : bump.S.reg .rsp = some (.ptr 0 8) ∧ pageCut.S.reg .rsp = some (.ptr 0 8) ∧
    cellCut.S.reg .rsp = some (.ptr 0 8) ∧ overRet.S.reg .rsp = some (.ptr 0 8) ∧
    pendCut.S.reg .rsp = some (.ptr 0 8) ∧ pendCut2.S.reg .rsp = some (.ptr 0 8) ∧
    pendStore.S.reg .rsp = some (.ptr 0 8) ∧ tagCut.S.reg .rsp = some (.ptr 0 8) ∧
    tagCut.S.reg .r15 = some (.var 15) := by decide +kernel

/-! ## An own cell -/

theorem ok_pageCell : EdgeChk (σCellOf cellOffS) pageCut cellCut 3 wPg.S0 [] = true := by
  decide +kernel

theorem ok_cellTag :
    EdgeChk RowKit.σCnt cellCut tagCut 3 wCe.S0 (limCellAt oSp) = true := by
  decide +kernel

theorem mem_cell : (∀ i < 4, findWrite 3 (24 + i) wCe.S0.mem = some (cntK, i)) ∧
    (∀ i < 4, findWrite 1 (260 + i) wCe.S0.mem = some (countsK, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wCe.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

/-! ## Another cell -/

theorem ok_overPend : EdgeChk σPend overRet pendCut 3 wO.S0 (limOverAt oSp) = true := by
  decide +kernel

theorem ok_overGrow : callOk2 σPend [] [] overRet pendCut2 3 wO.S1 ((0, 0, 8) :: limOverAt oSp)
      climOverGrow [] = true ∧
    writesWithin wO.S1 ((0, 0, 8) :: limOverAt oSp) = true ∧
    (RowKit.low (overRet.dirty ++ (0, 0, 8) :: limOverAt oSp ++ climOverGrow)).all
      (covered σPend [] overRet pendCut2) = true ∧
    highBorn overRet (overRet.dirty ++ (0, 0, 8) :: limOverAt oSp ++ climOverGrow) = true ∧
    wO.S1.reg .rdi = some (.ptr 1 48) ∧ wO.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem mem_over : (∀ i < 4, findWrite 3 (24 + i) wO.S0.mem = some (cntK, i)) ∧
    (∀ i < 4, findWrite 3 (24 + i) wO.S1.mem = some (cntK, i)) := by
  decide +kernel

theorem ok_pendStore : EdgeChk σPendS pendCut pendStore 3 wPd.S0 [] = true ∧
    EdgeChk σPendS pendCut2 pendStore 3 wPd2.S0 [] = true := by
  decide +kernel

theorem ok_pendTag :
    EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] pendStore tagCut 3 wPs.S0 limPendS =
      true := by
  decide +kernel

theorem mem_pendS :
    (∀ i < 8, findWrite 1 (64 + i) wPs.S0.mem = some (.bin .add .W64 (.var 36) (.lit 1), i)) ∧
    (∀ i < 1, findWrite 3 (0 + i) wPs.S0.mem = some (nbK, i)) ∧
    (∀ i < 4, findWrite 3 (4 + i) wPs.S0.mem = some (.un .trunc .W32 (.var 30), i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wPs.S0.mem = some (nbumpW.v, i)) := by
  decide +kernel

/-! ## The tag walk -/

/-- **Each cell's tag walk** passes `tagChk`. -/
theorem ok_G : (List.range 13).all
    (fun j ↦ tagChk j (run code jt [head.i, 8143] tagCut.i (tagJ j))) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
