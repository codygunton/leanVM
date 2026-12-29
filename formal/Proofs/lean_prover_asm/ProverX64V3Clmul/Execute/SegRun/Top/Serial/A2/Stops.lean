module

public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `segments::run`'s part a2 (x86-64): its callees' contracts, their only stop a failed allocation

`OwnAbort`: `OwnSpec` with the narrow stop: `Prediction::own` returns, or the process ends at a failed allocation (`AllocAbort`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Execute.SegRun.Args
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)

@[expose] public section

/-- **`Prediction::own`** (`OwnSpec`), stopping at a failed allocation only. -/
def OwnAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (p : Prediction Arg) hc hd, SpecOrAbort (Kraken.label! PredictionOwn.entryLabel) (OwnPre rt S σ p hc hd)
      (OwnPost rt S σ p)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
