module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# The frame's word at `F + 8` is apart from the guard's and below none of the futex wake's stack (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

theorem xslot8_apart {S Sw : Nat} {F q : BitVec 64} (hlo : S + 8 ≤ F.toNat) (hhi : F.toNat + 176 ≤ 2 ^ 64) (hSw : Sw ≤ S)
    (h : InRange (slot F 8) 8 q) :
    ¬ InRange (slot F 24) 8 q ∧ ¬ ProverX64V3Clmul.Runtime.WakeLoop.wakeSt F Sw q := by
  unfold slot ProverX64V3Clmul.Runtime.WakeLoop.wakeSt InRange at *
  constructor <;> bv_omega

end

#guard_axioms xslot8_apart

end ProverX64V3Clmul.Trace.Append.Body
