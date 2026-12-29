module

public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# Part of `Addr` (x86-64)

Declarations of `ProverX64V3Clmul.Hints.Addr`:
`not_both`.
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime

public section

/-- A byte in two ranges apart is in neither. -/
theorem not_both {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hpa : InRange a n p) (hpb : InRange b m p) : False := by
  unfold Apart at hap; unfold NoWrap at ha hb
  rw [inRange_num rfl ha] at hpa
  rw [inRange_num rfl hb] at hpb
  omega

end

end ProverX64V3Clmul.Hints.FindProof
