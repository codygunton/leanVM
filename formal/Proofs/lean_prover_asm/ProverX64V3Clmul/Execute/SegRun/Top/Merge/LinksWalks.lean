module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts

/-!
# `merge`'s links in `segments::run` (x86-64): the walks from its cuts (`Merge.LinksCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wTake := run code jumpTargets linkCuts cTake.i cTake.S

sym_walk wIter := run code jumpTargets linkCuts (iterT 2822).i (iterT 2822).S

sym_walk wIterGroup := run code jumpTargets linkCuts cIterGroup.i cIterGroup.S

sym_walk wItem := run code jumpTargets linkCuts cItem.i cItem.S

sym_walk wMlProbe := run code jumpTargets linkCuts cMlProbe.i cMlProbe.S

sym_walk wMlCand := run code jumpTargets linkCuts cMlCand.i cMlCand.S

sym_walk wInsProbe0 := run code jumpTargets linkCuts cInsProbe0.i cInsProbe0.S

sym_walk wInsProbe := run code jumpTargets linkCuts cInsProbe.i cInsProbe.S

sym_walk wInsProbeN := run code jumpTargets linkCuts cInsProbeN.i cInsProbeN.S

sym_walk wInsFirst := run code jumpTargets linkCuts cInsFirst.i cInsFirst.S

sym_walk wInsSlot := run code jumpTargets linkCuts (insSlotT 2924).i (insSlotT 2924).S

sym_walk wInsSlot2 := run code jumpTargets linkCuts (insSlotT 3009).i (insSlotT 3009).S

sym_walk wInsWrite := run code jumpTargets linkCuts cInsWrite.i cInsWrite.S

sym_walk wEntry := run code jumpTargets linkCuts (entryT 2949).i (entryT 2949).S

sym_walk wReserved := run code jumpTargets linkCuts cReserved.i cReserved.S

sym_walk wCopy := run code jumpTargets linkCuts cCopy.i cCopy.S

sym_walk wCopied := run code jumpTargets linkCuts cCopied.i cCopied.S

sym_walk wFreeV := run code jumpTargets linkCuts (iterT 2968).i (iterT 2968).S

sym_walk wFreedV := run code jumpTargets linkCuts (iterT 2974).i (iterT 2974).S

sym_walk wRehashed := run code jumpTargets linkCuts cRehashed.i cRehashed.S

@[expose] public section

/-- The bytes the take's leaves write (`takeW` in the frame, region `0` at `R - 8`; the call's return
address; output `j`'s links' header). -/
def limT : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 96, 104), (0, 528, 532), (0, 648, 656), (0, 688, 692), (0, 696, 700), (0, 736, 752),
    (0, 920, 924), (0, 1032, 1096), (13, 440, 472)]

/-- **A leaf of the take**: it writes only `limT`, over the links' header the 32 bytes of region `16`. -/
def TakeLeaf (S : SState) : Prop :=
  writesWithin S limT = true ∧
    ∀ q < 4, ∀ i < 8, findWrite 13 (440 + 8 * q + i) S.mem = some (.load 16 (8 * q) 8, i)

instance (S : SState) : Decidable (TakeLeaf S) := inferInstanceAs (Decidable (_ ∧ _))

theorem wTake_leaf : TakeLeaf wTake.S0 ∧ TakeLeaf wTake.S1 ∧ TakeLeaf wTake.S2 ∧ TakeLeaf wTake.S3 ∧
    TakeLeaf wTake.S4 ∧ TakeLeaf wTake.S5 ∧ TakeLeaf wTake.S6 ∧ TakeLeaf wTake.S7 ∧ TakeLeaf wTake.S8 ∧
    TakeLeaf wTake.S9 := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
