module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadCut

/-!
# `segments::run`'s serial part (x86-64): where it starts and ends

- `Face44`: the loop's head, where each pass starts;
- `ReadyFor`: where the serial part ends (1873) and the dispatch's preparation starts, for the pass that the model gives.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg reach execDriver)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **44**: the loop's head. -/
def Face44 [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState) (tb : Option GPowHdr), Head c s es' bl σ tb st

/-- **`Ready` for the model's pass**: the dispatch of `p` from `t`, the objects at `D.prepare v (reach p n)`, and the pool's state. -/
def ReadyFor [Host] (c : Ctx) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr),
    Ready c s t ((execDriver c.plan).prepare v (reach p n)) p n es' bl own σ tb st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
