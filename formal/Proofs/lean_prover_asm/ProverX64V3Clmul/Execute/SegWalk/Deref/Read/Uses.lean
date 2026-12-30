module

public import ProverX64V3Clmul.Execute.SegWalk.Room
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Model

/-!
# A read's copy adds nothing to the segment's lists

`Room.same`: a step that adds nothing keeps the room. `copyM_uses`: a read's machine after the copy, before the bump.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open ProverAsm.Runtime
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegWalk.Deref.Read (copyM)

public section

/-- **A step that adds nothing keeps the room.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Room.same [Kraken.Labels] {T : Type} {E : RunCfg} {s t : SegMem T} {n r : Nat} (h : Room E s n r)
    (hu : Uses 0 0 s t) : Room E t n r := h.uses (k := 0) (j := 0) hu

variable {T : Type} (s : SegMem T)

/-- **The read's machine after the copy.** -/
theorem copyM_uses {c : Nat} (hc : c < maxCells) : Uses 0 0 s (copyM s c) := by
  have h := (Uses.ensure s hc).trans (Uses.slot _ c)
  unfold copyM
  split
  · exact h.trans (.abandon _)
  · exact h

end

end ProverX64V3Clmul.Execute.SegWalk.Deref

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.copyM_uses
