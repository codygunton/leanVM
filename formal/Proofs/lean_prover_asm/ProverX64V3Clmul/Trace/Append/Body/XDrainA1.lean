module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# A byte of the dispatch lock's word is the `Pool`'s (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

theorem xlockIn {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolDispatchLock) 4 q) :
    InRange p ProverAsm.Runtime.poolBytes q := by
  unfold InRange poolDispatchLock ProverAsm.Runtime.poolBytes at *; bv_omega

end

#guard_axioms xlockIn

end ProverX64V3Clmul.Trace.Append.Body
