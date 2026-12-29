module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Faces
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Predict
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PrepDet

/-!
# `segments::run`'s serial part (x86-64): the join's third part

`predict_face`: in a pass that dispatches, from the head of `predict`'s loop (`Face704`) to iteration 3's check (`Face1123` at `3`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

public section

/-- **`predict` and the qualification, in a pass that dispatches** (704 to 1123). -/
theorem predict_face [Host] {c : Ctx} {s : WalkState GPow} {st : MachineState} (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hgrow : GrowOneAbortFor argGrowOneSym 48 8 c.rt (c.S + walkFrame))
    (hinv : Spec (Kraken.Labels.label! invSym) Field.Inv.InvPre Field.Inv.InvPost) (hd : Dispatches c s) (h : Face704 c s st) :
    Reach (Face1123 c s 3) st := by
  obtain ⟨X, σ, g, rfl, h⟩ := h
  have hx : ¬ ProverAsm.Model.Segments.prep (ProverAsm.Model.Segments.execDriver (T := GPow) c.plan) c.threads X.y (.exit (.cont X.u)) := fun h' ↦ by
    obtain ⟨y, p, n, v, hw, hr⟩ := hd
    cases h.model.walk.det hw
    cases prep_det hr h'
  exact (predict_step hp hpre hL hfree hgrow hinv h).mono fun _ h ↦
    h.imp (fun ⟨p, own, σ', h⟩ ↦ ⟨X.y, X.u, p, X.n, X.es', X.bl, own, σ', X.tb, h⟩) fun h ↦ h.resolve_left fun h ↦ hx h.1

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.predict_face
