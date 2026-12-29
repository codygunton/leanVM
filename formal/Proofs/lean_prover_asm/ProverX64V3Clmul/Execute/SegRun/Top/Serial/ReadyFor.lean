module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadCut

/-!
# `segments::run`'s serial part (x86-64): where it starts

`Face44`: the loop's head, where each pass starts.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **44**: the loop's head. -/
def Face44 [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState) (tb : Option GPowHdr), Head c s es' bl σ tb st

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
