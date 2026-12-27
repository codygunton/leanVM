module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# `drain`'s stack below the frame is `low` (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

theorem xstack_low {S n i : Nat} {F : BitVec 64} (hlo : S + 8 ≤ F.toNat) (hhi : F.toNat + 176 ≤ 2 ^ 64)
    (hn : n ≤ S) (hi : i < n + 8) : low F S (F - 8#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
  unfold low InRange; bv_omega

end

#guard_axioms xstack_low

end ProverX64V3Clmul.Trace.Append.Body
