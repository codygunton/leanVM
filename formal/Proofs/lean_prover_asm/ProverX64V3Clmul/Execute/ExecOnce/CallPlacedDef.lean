module

public import ProverX64V3Clmul.Execute.ExecOnce.Image
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges

/-!
# Part of `CallPlaced` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.CallPlaced`:
`LinksStatic`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- The links' table at `ma`, where empty, points at the static group. -/
def LinksStatic [Kraken.Labels] (d : DataMem) (ma : BitVec 64) : Prop :=
  ∀ ctrl : BitVec 64, WordAt d (ma + 696#64) 8 ctrl.toNat → WordAt d (ma + 704#64) 8 0 →
    ctrl = addrOf SegRun.Args.emptyGroupLabel

end

end ProverX64V3Clmul.Execute.ExecOnce
