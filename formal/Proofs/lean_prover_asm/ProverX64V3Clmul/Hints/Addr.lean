module

public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# Bytes of regions apart

- `not_both`: no byte is in two regions apart; `add_sub_toNat`: a byte of a region as an offset from its base.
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

/-- The byte `p` of a region from `b`, as an offset from `b`. -/
theorem add_sub_toNat (b p : BitVec 64) : b + BitVec.ofNat 64 (p - b).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

end

end ProverX64V3Clmul.Hints.FindProof
