module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainA2

/-!
# From the wake loop's start to `drain`'s entry, memory off the parker words and the frame's stack is kept (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

omit [Host] in
/-- **From the wake loop's start (`mW`) to `drain`'s entry (`st`)**: a byte off the parker words and off the frame's stack
(`low`) is as at `mW`. -/
theorem XDrainEntry.fromWin (hF : FrameFit S C.F) (hSw : Sw ≤ S) {mW md0 : MachineData} {st : MachineState}
    (w : XWoken C Sw mW md0) (hsm : SameOutside md0.dmem st.data.dmem (InRange (C.F - 8#64) 8)) {q : BitVec 64}
    (hk : ¬ Parkers C.wp C.T mW.dmem q) (hl : ¬ low C.F S q) : st.data.dmem.get? q = mW.dmem.get? q := by
  refine (hsm q fun hc ↦ hl (low_of_frame hF (xslot8_frame hc))).trans (w.woken.2 q fun hx ↦ ?_)
  rcases hx with hx | hst
  · exact hk hx
  · exact hl (wakeSt_low hF hSw hst)

end

end

#guard_axioms XDrainEntry.fromWin

end ProverX64V3Clmul.Trace.Append.Body
