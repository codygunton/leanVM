module

public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# The preparation's callees with the narrow stop (x86-64)

`OwnSpecA`, `GPowNewSpecA`: `OwnSpec` and `GPowNewAllocSpec`, whose only stops are failed allocations that `AllocAbort` names.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open ProverX64V3Clmul.Hints (GPowNewPre GPowNewPost gpowNewLabel)
open ProverX64V3Clmul.Execute.SegRun (OwnPre OwnPost)

@[expose] public section

/-- **`Prediction::own`**: `OwnSpec` with the narrow stop. -/
def OwnSpecA [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (σ : RtState) (p : ProverAsm.Model.Segments.Prediction ProverAsm.Model.Segments.Arg) hc hd,
    SpecOrAbort (Kraken.label! PredictionOwn.entryLabel) (OwnPre rt S σ p hc hd) (OwnPost rt S σ p)

/-- **`GPow::new(out, upto)`** with `upto < MAX_INDEX`: `GPowNewAllocSpec` with the narrow stop. -/
def GPowNewSpecA [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrAbort (Kraken.label! gpowNewLabel) (fun m ↦ GPowNewPre rt S σ m ∧ (reg m .rsi).toNat < ProverAsm.Model.Execute.maxIndex)
    (GPowNewPost rt S σ)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
