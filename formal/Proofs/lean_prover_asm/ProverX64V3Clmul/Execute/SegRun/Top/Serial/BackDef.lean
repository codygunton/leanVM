module

public import ProverX64V3Clmul.Execute.ExecOnce.ContractTailDef
public import ProverX64V3Clmul.Execute.SegRun.Launch.KeepDef
public import ProverAsm.Model.Segments.WalkEntries

/-!
# Part of `Back` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back`:
`St`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **A static byte**: data memory the runtime does not own, off the call's stack, none the walk
writes, none `TABLE`'s. -/
def St [Host] (c : Ctx) (σ : RtState) (bl : List Region) (tb : Option GPowHdr) (d : DataMem)
    (p : BitVec 64) : Prop :=
  Good σ d p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ WalkMem.WalkW (c.virt d) bl p ∧
    ¬ TableMem tb p

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
