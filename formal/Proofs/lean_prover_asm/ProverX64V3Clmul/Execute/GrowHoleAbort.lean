module

public import ProverX64V3Clmul.Execute.GrowContract

/-!
# `Mem::grow` that leaves the hole alone, with its stop (x86-64)

`GrowHoleAbortSpec`: `GrowHoleSpec` with a failed allocation as the only stop, as `GrowSpec` has it.
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.MemGrow

@[expose] public section

/-- **The contract of `Mem::grow` with the hole left alone**: its only stop is a failed allocation (`AllocAbort`). -/
def GrowHoleAbortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h len, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! entryLabel) (GrowPre rt S σ h len) (GrowHolePost rt S σ h len)

end

end ProverX64V3Clmul.Execute.Grow
