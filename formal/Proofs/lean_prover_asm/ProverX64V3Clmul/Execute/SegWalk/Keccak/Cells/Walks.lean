module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: the walks from the cuts

`wEnt` from the entry to the loop's head at cell `0` (`ent_leaves`, `ent_chk`); `wL<j>` from the
head at cell `j` (`loop_leaves`, `loop_chk`): the cell in range on to `nextCut j`, the second `at`
past `MAX_CELLS` (4771), the first (4756). The leaves' checks are decided here
(`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (cellLt)

@[expose] public section

/-- **Cell `j`'s walk's three leaves**: in range (both tests true) at `nextCut j`, the second test
false at 4771, the first false at 4756. -/
def LoopLeaves (j : Nat) (S0 S1 S2 : SState) : Prop :=
  run code jt cutsL 4747 (loopCut j).S = some
    [⟨[(cellLt (cellB j), true), (cellLt (cellA j), true)], S0, .at (nextCut j).i⟩,
      ⟨[(cellLt (cellB j), false), (cellLt (cellA j), true)], S1, .at 4771⟩,
      ⟨[(cellLt (cellA j), false)], S2, .at 4756⟩]

end

set_option Elab.async false

sym_walk wEnt := run code jt [4747] 4689 entryCut.S
sym_walk wL0 := run code jt cutsL 4747 (loopCut 0).S
sym_walk wL1 := run code jt cutsL 4747 (loopCut 1).S
sym_walk wL2 := run code jt cutsL 4747 (loopCut 2).S
sym_walk wL3 := run code jt cutsL 4747 (loopCut 3).S
sym_walk wL4 := run code jt cutsL 4747 (loopCut 4).S
sym_walk wL5 := run code jt cutsL 4747 (loopCut 5).S
sym_walk wL6 := run code jt cutsL 4747 (loopCut 6).S
sym_walk wL7 := run code jt cutsL 4747 (loopCut 7).S
sym_walk wL8 := run code jt cutsL 4747 (loopCut 8).S
sym_walk wL9 := run code jt cutsL 4747 (loopCut 9).S
sym_walk wL10 := run code jt cutsL 4747 (loopCut 10).S
sym_walk wL11 := run code jt cutsL 4747 (loopCut 11).S
sym_walk wL12 := run code jt cutsL 4747 (loopCut 12).S
sym_walk wL13 := run code jt cutsL 4747 (loopCut 13).S
sym_walk wL14 := run code jt cutsL 4747 (loopCut 14).S
sym_walk wL15 := run code jt cutsL 4747 (loopCut 15).S
sym_walk wL16 := run code jt cutsL 4747 (loopCut 16).S

public section

theorem ent_leaves : run code jt [4747] 4689 entryCut.S = some [⟨[], wEnt.S0, .at 4747⟩] := wEnt

theorem ent_chk : edgeChk σE entryCut (loopCut 0) wEnt.S0 limE = true := by decide +kernel

theorem leaves0 : LoopLeaves 0 wL0.S0 wL0.S1 wL0.S2 := wL0
theorem chk0 : loopChk 0 wL0.S0 wL0.S1 wL0.S2 = true := by decide +kernel
theorem leaves1 : LoopLeaves 1 wL1.S0 wL1.S1 wL1.S2 := wL1
theorem chk1 : loopChk 1 wL1.S0 wL1.S1 wL1.S2 = true := by decide +kernel
theorem leaves2 : LoopLeaves 2 wL2.S0 wL2.S1 wL2.S2 := wL2
theorem chk2 : loopChk 2 wL2.S0 wL2.S1 wL2.S2 = true := by decide +kernel
theorem leaves3 : LoopLeaves 3 wL3.S0 wL3.S1 wL3.S2 := wL3
theorem chk3 : loopChk 3 wL3.S0 wL3.S1 wL3.S2 = true := by decide +kernel
theorem leaves4 : LoopLeaves 4 wL4.S0 wL4.S1 wL4.S2 := wL4
theorem chk4 : loopChk 4 wL4.S0 wL4.S1 wL4.S2 = true := by decide +kernel
theorem leaves5 : LoopLeaves 5 wL5.S0 wL5.S1 wL5.S2 := wL5
theorem chk5 : loopChk 5 wL5.S0 wL5.S1 wL5.S2 = true := by decide +kernel
theorem leaves6 : LoopLeaves 6 wL6.S0 wL6.S1 wL6.S2 := wL6
theorem chk6 : loopChk 6 wL6.S0 wL6.S1 wL6.S2 = true := by decide +kernel
theorem leaves7 : LoopLeaves 7 wL7.S0 wL7.S1 wL7.S2 := wL7
theorem chk7 : loopChk 7 wL7.S0 wL7.S1 wL7.S2 = true := by decide +kernel
theorem leaves8 : LoopLeaves 8 wL8.S0 wL8.S1 wL8.S2 := wL8
theorem chk8 : loopChk 8 wL8.S0 wL8.S1 wL8.S2 = true := by decide +kernel
theorem leaves9 : LoopLeaves 9 wL9.S0 wL9.S1 wL9.S2 := wL9
theorem chk9 : loopChk 9 wL9.S0 wL9.S1 wL9.S2 = true := by decide +kernel
theorem leaves10 : LoopLeaves 10 wL10.S0 wL10.S1 wL10.S2 := wL10
theorem chk10 : loopChk 10 wL10.S0 wL10.S1 wL10.S2 = true := by decide +kernel
theorem leaves11 : LoopLeaves 11 wL11.S0 wL11.S1 wL11.S2 := wL11
theorem chk11 : loopChk 11 wL11.S0 wL11.S1 wL11.S2 = true := by decide +kernel
theorem leaves12 : LoopLeaves 12 wL12.S0 wL12.S1 wL12.S2 := wL12
theorem chk12 : loopChk 12 wL12.S0 wL12.S1 wL12.S2 = true := by decide +kernel
theorem leaves13 : LoopLeaves 13 wL13.S0 wL13.S1 wL13.S2 := wL13
theorem chk13 : loopChk 13 wL13.S0 wL13.S1 wL13.S2 = true := by decide +kernel
theorem leaves14 : LoopLeaves 14 wL14.S0 wL14.S1 wL14.S2 := wL14
theorem chk14 : loopChk 14 wL14.S0 wL14.S1 wL14.S2 = true := by decide +kernel
theorem leaves15 : LoopLeaves 15 wL15.S0 wL15.S1 wL15.S2 := wL15
theorem chk15 : loopChk 15 wL15.S0 wL15.S1 wL15.S2 = true := by decide +kernel
theorem leaves16 : LoopLeaves 16 wL16.S0 wL16.S1 wL16.S2 := wL16
theorem chk16 : loopChk 16 wL16.S0 wL16.S1 wL16.S2 = true := by decide +kernel

/-- **Each cell's walk and its leaves' checks.** -/
theorem loop_ok : ∀ j < 17, ∃ S0 S1 S2, LoopLeaves j S0 S1 S2 ∧ loopChk j S0 S1 S2 = true := by
  intro j hj
  interval_cases j
  · exact ⟨_, _, _, leaves0, chk0⟩
  · exact ⟨_, _, _, leaves1, chk1⟩
  · exact ⟨_, _, _, leaves2, chk2⟩
  · exact ⟨_, _, _, leaves3, chk3⟩
  · exact ⟨_, _, _, leaves4, chk4⟩
  · exact ⟨_, _, _, leaves5, chk5⟩
  · exact ⟨_, _, _, leaves6, chk6⟩
  · exact ⟨_, _, _, leaves7, chk7⟩
  · exact ⟨_, _, _, leaves8, chk8⟩
  · exact ⟨_, _, _, leaves9, chk9⟩
  · exact ⟨_, _, _, leaves10, chk10⟩
  · exact ⟨_, _, _, leaves11, chk11⟩
  · exact ⟨_, _, _, leaves12, chk12⟩
  · exact ⟨_, _, _, leaves13, chk13⟩
  · exact ⟨_, _, _, leaves14, chk14⟩
  · exact ⟨_, _, _, leaves15, chk15⟩
  · exact ⟨_, _, _, leaves16, chk16⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
