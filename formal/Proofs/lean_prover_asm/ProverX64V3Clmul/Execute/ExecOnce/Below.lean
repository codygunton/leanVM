module

public import ProverX64V3Clmul.Execute.SegRun.Frame
import ProverAsm.Heavy

/-!
# The bytes around an address (x86-64)

`below_nw`, `below_iff`: `n` bytes below `a` and `k` above it do not wrap around, and an address is one of them by its
number.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable {a q : BitVec 64} {n k : Nat}

theorem below_toNat (h : n ≤ a.toNat) : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem below_nw (h1 : n ≤ a.toNat) (h2 : a.toNat + k ≤ 2 ^ 64) : NoWrap (a - BitVec.ofNat 64 n) (n + k) := by
  unfold NoWrap
  rw [below_toNat h1]
  omega

/-- The bytes from `n` below `a` to `k` above it. -/
theorem below_iff (h1 : n ≤ a.toNat) (h2 : a.toNat + k ≤ 2 ^ 64) :
    InRange (a - BitVec.ofNat 64 n) (n + k) q ↔ a.toNat - n ≤ q.toNat ∧ q.toNat < a.toNat + k := by
  rw [Sym.inRange_iff (below_nw h1 h2), below_toNat h1]
  omega

/-- A byte below `a - o` is one of the first `n - o`. -/
theorem below_part {o m : Nat} (h1 : m + o ≤ a.toNat) (h3 : a.toNat - (m + o) ≤ q.toNat) (h4 : q.toNat < a.toNat - o) :
    InRange (a - BitVec.ofNat 64 (m + o)) m q := by
  have h := below_toNat h1
  rw [Sym.inRange_iff (by rw [h]; omega), h]
  omega

end

end ProverX64V3Clmul.Execute.ExecOnce
