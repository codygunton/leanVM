module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# A word of the `Pool` at an offset is the `Pool`'s (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

theorem xpool_off {p : BitVec 64} {o k i : Nat} (ho : o + k ≤ 640) (hi : i < k) :
    InRange p ProverAsm.Runtime.poolBytes (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange ProverAsm.Runtime.poolBytes; bv_omega

end

#guard_axioms xpool_off

end ProverX64V3Clmul.Trace.Append.Body
