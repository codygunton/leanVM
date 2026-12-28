module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Faces
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoPred

/-!
# `segments::run`'s serial part (x86-64): the second part at the join's facts

`part_steps`: `two_pred` from `Face373` (373) to `Face704` (704).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

public section

/-- **From the return of the walk to iteration 2 to `predict`'s loop.** `hres` is `reserveAbort_of`. -/
theorem part_steps [Host] {c : Ctx} {s : WalkState GPow} {st : MachineState} (G : Lib c) (hres : ReserveAbort c.rt (c.S + walkFrame))
    (hd : Dispatches c s) (h : Face373 c s st) : Reach (Face704 c s) st := by
  obtain ⟨y, p, n, v, hw, hp⟩ := hd
  obtain ⟨es', h⟩ := h
  exact (two_pred G hres hw hp h).mono fun _ h ↦ h.imp_left fun ⟨X, σ, g, h1, _, h2⟩ ↦ ⟨X, σ, g, h1, h2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.part_steps
