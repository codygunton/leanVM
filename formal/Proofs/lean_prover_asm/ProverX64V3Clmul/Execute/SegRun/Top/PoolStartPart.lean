module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteHeldDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Site
public import ProverAsm.Contract.Prove.ReadySharedDef
public import ProverAsm.Contract.Prove.ImageHere

/-!
# Part of `PoolStart` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.PoolStart`:
`ColdWr`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage

public section

variable [Host] {I : Image} {c : Ctx} {P : PoolPlace} {σ σs : RtState} {l : Nat → BitVec 64 × Nat} {d : DataMem} {q cell tb : BitVec 64} {off : Nat}
  {H : BitVec 64 → Prop} {ms : MachineData}

omit [Host] in
/-- **What a dispatch writes when there is no pool**: the setup's statics (`PoolWrites`), `IN_TASK`, the statics of a thread's start, and the dispatcher's
scratch with its line. The memory of the new pool is the runtime's. -/
@[expose] def ColdWr [Kraken.Labels] (tb : BitVec 64) (T off : Nat) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  (PoolWrites tb T q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) ∨ StartStatic q ∨ InRange (scratchCell tb off) scratchCellBytes q ∨
    InRange (lineBlock line).1 (lineBlock line).2 q

end

end ProverX64V3Clmul.Execute.SegRun.Top
