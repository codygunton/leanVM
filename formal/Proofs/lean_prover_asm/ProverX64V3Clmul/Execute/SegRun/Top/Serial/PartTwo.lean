module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Faces
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadTwo

/-!
# `segments::run`'s serial part (x86-64): the first part at the join's facts

`part_two`: `head_two` from `Face44` (44) to `Face373` (373).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)

public section

/-- **From the loop's head to the return of the walk to iteration 2.** -/
theorem part_two [Host] {c : Ctx} {s : WalkState GPow} {st : MachineState} (G : Lib c) (hz : ProverAsm.Model.Segments.SizesBy s) (hd : Dispatches c s) (h : Face44 c s st) :
    Reach (Face373 c s) st := by
  obtain ⟨y, p, n, v, hw, hp⟩ := hd
  obtain ⟨es', bl, σ, tb, h⟩ := h
  exact (head_two G hz h hw hp).mono fun _ h ↦ h.imp_left fun h ↦ ⟨es', h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.part_two
