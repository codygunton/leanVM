module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Face
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Start

/-!
# `segments::run`'s serial part (x86-64): the third part at the join's facts

`part_predict`: `predict_face` from `Face704` (704) to `Face1123` at iteration `3` (1123), with the library that the first part takes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (argGrowOneSym invSym predict_face)

public section

/-- **`predict` and the qualification.** `hgrow` is `args_grow_one`, `hinv` is `inv_callee`. -/
theorem part_predict [Host] {c : Ctx} {s : WalkState GPow} {st : MachineState} (G : Lib c)
    (hgrow : GrowOneAbortFor argGrowOneSym 48 8 c.rt (c.S + walkFrame)) (hinv : Spec (Kraken.Labels.label! invSym) Field.Inv.InvPre Field.Inv.InvPost)
    (hd : Dispatches c s) (h : Face704 c s st) : Reach (Face1123 c s 3) st :=
  predict_face G.placed G.pre G.layout G.free hgrow hinv hd h

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.part_predict
