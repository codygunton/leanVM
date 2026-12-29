module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.DropGlue.Contract

/-!
# Part of `Env` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Env`:
`lit_add`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

open ProverX64V3Clmul.Execute.ExecuteMemMem

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr

public section

/-- `2 ^ 64 - k` plus `x` is `x - k`. -/
theorem lit_add {k : Nat} (hk : 0 < k) (hk' : k ≤ 2 ^ 64) (x : BitVec 64) :
    BitVec.ofNat 64 (2 ^ 64 - k) + x = x - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ 64 - k < 2 ^ 64 by omega)]
  rcases Nat.lt_or_ge k (2 ^ 64) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.add_comm]
  · rw [show k = 2 ^ 64 by omega, Nat.mod_self, Nat.sub_self, Nat.sub_zero, Nat.zero_add,
      Nat.add_comm, Nat.add_mod_right]

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
