module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.ReadyFor

/-!
# `segments::run`'s serial part (x86-64): where a pass ends and the dispatch starts

- `Face1873`: the machine at the dispatch (1873), with the pool's state.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk prep execDriver execInterp)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

variable [Host] (c : Ctx) (s : WalkState GPow)

/-- **1873**: the dispatch next, with the pool's state. -/
def Face1873 (st : MachineState) : Prop :=
  ∃ (t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr), Ready c s t yp p n es' bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
