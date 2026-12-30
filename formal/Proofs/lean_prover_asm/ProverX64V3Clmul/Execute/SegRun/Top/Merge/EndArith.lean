module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB

/-!
# The streams' cursors at the merge's end in `segments::run` (x86-64): arithmetic

What the code computes of the cursors' number, the low two bits and the largest multiple of four, and the cursors'
addresses.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Start)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply mul_apply)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem (memBytes)
open ProverX64V3Clmul.Execute.SegRun (runBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.Ends (cT_eval)
open ProverX64V3Clmul.Trace (ofNat_toNat')

public section

/-- The low two bits of a number, at 32 bits. -/
theorem low2_eval {v : Nat} (hv : v < 2 ^ 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 v)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (v % 4) := by
  rw [and3_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem lt_two_cases {x : Nat} (h : x < 2) : x = 0 ∨ x = 1 := by omega

theorem two_cases {x y : Nat} (hx : x < 2) (hy : y < 2) (h : x ≠ y) : x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 := by omega

/-- The bits `2` to `59` of a number below `2 ^ 60` are the largest multiple of four at most it. -/
theorem land60 {v : Nat} (hv : v < 2 ^ 60) : v &&& 1152921504606846972 = 4 * (v / 4) := by
  have e : (1152921504606846972 : Nat) = 2 ^ 2 * (2 ^ 58 - 1) := by norm_num
  have e4 : 4 * (v / 4) = 2 ^ 2 * (v / 2 ^ 2) := rfl
  rw [e, e4]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h2 : 2 ≤ i
  · rw [Nat.sub_add_cancel h2]
    by_cases h60 : i < 60
    · have h58 : i - 2 < 58 := by omega
      simp [h2, h58]
    · have h0 : v.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h60)))
      simp [h0]
  · simp [h2]

/-- The largest multiple of four at most `v`. -/
theorem and60_eval {v : Nat} (hv : v < 2 ^ 60) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 1152921504606846972) = BitVec.ofNat 64 (4 * (v / 4)) := by
  have h64 : v < 2 ^ 64 := Nat.lt_trans hv (by norm_num)
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
    Nat.mod_eq_of_lt (show 1152921504606846972 < 2 ^ 64 by norm_num), land60 hv,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_div_le v 4) h64)]

theorem nextAt_eq (h : VecHdr) (i : Nat) : nextAt h i = h.ptr + BitVec.ofNat 64 (40 * i + 32) := by
  rw [nextAt, BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]

theorem nextAt_add (h : VecHdr) (k j : Nat) : nextAt h k + BitVec.ofNat 64 (40 * j) = nextAt h (k + j) := by
  rw [nextAt_eq, nextAt_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
