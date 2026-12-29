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
  have e1 := ProverX64V3Clmul.Runtime.WakeLoop.wakeSt_toNat (F := F) (Sw := n) (by omega)
  have hi64 : i < 2 ^ 64 := by omega
  have e2 : (F - 8#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat = F.toNat - 8 - n + i := by
    rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
  have hS : S + 8 < 2 ^ 64 := by omega
  have e3 : (F - BitVec.ofNat 64 (S + 8)).toNat = F.toNat - (S + 8) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS]
    omega
  unfold low
  rw [Sym.inRange_iff (by rw [e3]; omega), e3, e2]
  omega

end

#guard_axioms xstack_low

end ProverX64V3Clmul.Trace.Append.Body
