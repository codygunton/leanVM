module

public import Elf.X64.Sym.WalkIn
import ProverAsm.Heavy

/-!
# Part of `Run` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.Ghost.Run`:
`inRange_at`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

theorem inRange_at (a : BitVec 64) {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by generalize BitVec.ofNat 64 i = x; bv_omega, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

end

end ProverAsm.Runtime
