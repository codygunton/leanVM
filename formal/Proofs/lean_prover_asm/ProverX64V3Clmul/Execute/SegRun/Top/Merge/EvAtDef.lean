module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldModelPart

/-!
# Part of `EvAt` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt`:
`NextOut`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Execute.SegRun (slot)

@[expose] public section

/-- The next output's address is at the frame's word `936` (`OutDone.next`). -/
def NextOut [Kraken.Labels] (c : Ctx) (j : Nat) (d : DataMem) : Prop :=
  ∀ ob : BitVec 64, WordAt d (c.R + 24#64) 8 ob.toNat → WordAt d (c.R + 936#64) 8 (slot ob (j + 1)).toNat

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
