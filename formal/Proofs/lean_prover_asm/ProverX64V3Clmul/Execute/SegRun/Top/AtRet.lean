module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAtDef

/-!
# `segments::run`'s return cut with the pool's state (x86-64)

`AtRet`: at the epilogue (4843), the result written (`Ret`) and the pool's state there (`PoolAt`), which the caller's next call reads. All ways out
of the function end here: `Leave.ret_run` goes on to the caller.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **At the epilogue** (4843) with the pool's state. -/
def AtRet [Host] (c : Ctx) (st : MachineState) : Prop :=
  ∃ (σ : RtState) (bl eb : List Region) (tb : Option GPowHdr),
    Ret c σ bl eb tb st ∧ PoolAt c σ tb (bl ++ eb) st.data.dmem

end

end ProverX64V3Clmul.Execute.SegRun.Top
