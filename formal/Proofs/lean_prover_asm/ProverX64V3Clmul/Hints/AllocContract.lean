module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Contract

/-!
# `RawVec<F64>::grow_one` that stops only on a failed allocation

`F64GrowAllocSpec`: what `GPow::extend` below `MAX_INDEX` (`ExtendAbort`) takes of `grow_one`.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints
open ProverX64V3Clmul.Runtime (SpecOrAbort)

@[expose] public section

/-- **`RawVec<F64>::grow_one` below `2 ^ 58` elements stops only on a failed allocation**: the doubled block
passes `Layout::array`'s test. Producer: `GrowOneAlloc.f64_alloc`. -/
def F64GrowAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAbort (Kraken.label! growOneLabel)
    (fun m ↦ GrowOnePreFor 8 rt S σ h m ∧ h.cap.toNat < 2 ^ 58) (GrowOnePostFor 8 8 rt S σ h)

end

end ProverX64V3Clmul.Hints
