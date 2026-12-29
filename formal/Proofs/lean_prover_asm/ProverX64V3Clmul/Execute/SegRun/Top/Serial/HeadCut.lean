module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt

/-!
# `segments::run`'s loop's head (x86-64): the cut at directive 44
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)

@[expose] public section

/-- **`Head` (44, `.LBB485_1`)**: the loop's head, the model at `s` with the steps `es0 ++ es'`:
`segments::run`'s precondition on the entry's machine with the current memory (`virt`), for `s`,
the objects' blocks `bl`, `TABLE` at `tb`, the runtime at `σ`; the frame's words; no block of the
function's own live. -/
structure Head [Host] (c : Ctx) (s : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop where
  base : Base c 44 σ bl tb st
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads s (c.es0 ++ es') bl tb
    (c.virt st.data.dmem)
  slots : ∃ it, HeadSlots c it st.data.dmem
  site : PoolAt c σ tb bl st.data.dmem
  cont : Cont c s
  contE : ContE c s es'

end

end ProverX64V3Clmul.Execute.SegRun.Top
