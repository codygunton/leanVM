module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Faces
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ReadyFor
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PrepDet

/-!
# `segments::run`'s serial part (x86-64): the four parts joined

`serial_ready`: when the model's pass from `s` dispatches with `p`, `n`, `v`, the code goes from the loop's head (44) to `Ready` (1873) for these, or the
process ends at a failed allocation.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SizesBy Prediction Arg Walk prep reach execDriver execInterp)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **The four parts**, each at every `s` whose pass dispatches; those with a walk take `SizesBy s`, the run's lists within its steps. -/
structure Parts [Host] (c : Ctx) : Prop where
  two : ∀ {s st}, SizesBy s → Dispatches c s → Face44 c s st → Reach (Face373 c s) st
  steps : ∀ {s st}, Dispatches c s → Face373 c s st → Reach (Face704 c s) st
  predict : ∀ {s st}, Dispatches c s → Face704 c s st → Reach (Face1123 c s 3) st
  counts : ∀ {s st}, SizesBy s → Dispatches c s → Face1123 c s 3 st → Reach (Face1873 c s) st

end

public section

variable [Host] {c : Ctx} {s t v : WalkState GPow} {p : Prediction Arg} {n : Nat} {st : MachineState} {Q Q' : MachineState → Prop}

theorem Reach.bind (h : Reach Q st) (f : ∀ st', Q st' → Reach Q' st') : Reach Q' st :=
  Eventually.bind h fun st' h ↦ h.elim (f st') fun h ↦ .done _ (.inr h)

/-- **The pass from the loop's head** (44 to 1873), for the model's own `t`, `p`, `n`, `v`. -/
theorem serial_ready (P : Parts c) (hz : SizesBy s) (hw : Walk (execDriver c.plan).toInterp .first s (.ok (true, t)))
    (hp : prep (execDriver c.plan) c.threads t (.ready p n v)) (h : Face44 c s st) : Reach (ReadyFor c s t v p n) st := by
  have hd : Dispatches c s := ⟨t, p, n, v, hw, hp⟩
  refine (P.two hz hd h).bind fun _ h ↦ (P.steps hd h).bind fun _ h ↦ (P.predict hd h).bind fun _ h ↦ Eventually.mono (P.counts hz hd h) fun st' h ↦
    h.imp_left ?_
  rintro ⟨t', yp, p', n', es', bl, own, σ, tb, hR, hP⟩
  obtain ⟨v', hv, rfl⟩ := hR.pass
  cases ProverAsm.Model.Segments.Walk.det hw hv.walk
  cases prep_det hp hv.prep
  exact ⟨es', bl, own, σ, tb, hR, hP⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.serial_ready
