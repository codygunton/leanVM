module

public import ProverAsm.Whir.Rec.Zero.States
public import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Heavy

/-!
# The numbers of the recursive prover's entry (x86-64)

The values of the code's expressions on the sizes of the call: `μ` at most 30, at most 64 lanes, a rate of at most 4, fewer than `2 ^ 56` threads.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (add_nat sub_nat ult_nat eq_nat clz_toNat ones_shr npo_log)

public section

theorem sizes_mu : ∀ μ < 31, 16 ≤ μ →
    BinOp.apply .sub .W64 (BitVec.ofNat 64 μ) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (μ - 6) ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (μ - 6)) = BitVec.ofNat 64 (2 ^ (μ - 6)) ∧
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 (μ - 6))) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (μ - 6) ∧
    BinOp.apply .and .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 (μ - 6)) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (μ - 6 - 10) ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (μ - 6 - 10)) = BitVec.ofNat 64 (2 ^ (μ - 6 - 10)) := by decide +kernel

theorem sizes_rate : ∀ μ < 31, 16 ≤ μ → ∀ ρ < 5,
    BinOp.apply .and .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 (μ - 6)) (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 ρ))) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (μ - 6 + ρ) ∧
    UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 (μ - 6 + ρ))) = BitVec.ofNat 64 (μ - 6 + ρ) := by decide +kernel

theorem sizes_len : ∀ μ < 31, 16 ≤ μ → ∀ n < 65,
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (n * 2 ^ (μ - 6))) (BitVec.ofNat 64 (μ - 6)) = BitVec.ofNat 64 n ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 (μ - 6)) = BitVec.ofNat 64 (n * 2 ^ (μ - 6)) ∧
    BinOp.apply .and .W64 (BitVec.ofNat 64 (n * 2 ^ (μ - 6))) (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ (μ - 6))) (BitVec.ofNat 64 18446744073709551615)) = BitVec.ofNat 64 0 ∧
    BinOp.apply .and .W64 (BitVec.ofNat 64 (n * 2 ^ (μ - 6))) (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ (μ - 6))) (BitVec.ofNat 64 1152921504606846976)) (BitVec.ofNat 64 1)) =
      BitVec.ofNat 64 0 := by decide +kernel

/-- The number of lanes, less one. -/
theorem lanes_pred : ∀ n < 65, 1 ≤ n → BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (n - 1) := by decide +kernel

theorem mul_nat (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  show ((BitVec.ofNat 64 a).setWidth 64 * (BitVec.ofNat 64 b).setWidth 64).setWidth 64 = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ofNat_mul]

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  show (x.setWidth 64 &&& x.setWidth 64).setWidth 64 = x
  rw [BitVec.setWidth_eq, BitVec.and_self, BitVec.setWidth_eq]

/-- A byte that is 0, tested. -/
theorem byte_zero (x : BitVec 64) : BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0)) = BitVec.ofNat 64 0 := by
  have h : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0)) = 0#8 := ProverAsm.Commit.X64.Keep.low8_merge x _
  show ext .W8 (low .W8 _ &&& low .W8 _) = _
  rw [h]
  rfl

/-- The number of the terms: the claims, and 192 for the one ring. -/
theorem terms_num (r : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 r) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 1) (BinOp.apply .mul .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) =
    BitVec.ofNat 64 (r + 192) := by
  rw [show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 1) (BinOp.apply .mul .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6) = BitVec.ofNat 64 192 by decide +kernel, add_nat]

theorem shl3 {x : Nat} (h : x < 2 ^ 60) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x) := by
  have h3 : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h3]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, nat64 (n := x) (by omega), nat64 (n := 8 * x) (by omega), Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

/-- Two numbers of which the code knows that their high halves are 0. -/
theorem halves {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 32) = 0) : a < 2 ^ 32 ∧ b < 2 ^ 32 := by
  have h1 : ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) >>> 32) = 0#64 := by
    have : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 32) = (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) >>> 32 := by
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rfl
    exact this.symm.trans h
  have h2 : ∀ x y : BitVec 64, (x ||| y) >>> 32 = 0#64 → x.toNat < 2 ^ 32 ∧ y.toNat < 2 ^ 32 := fun x y hx ↦ by
    have h3 := congrArg BitVec.toNat hx
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow, show (0#64 : BitVec 64).toNat = 0 from rfl] at h3
    have h4 : x.toNat ||| y.toNat < 2 ^ 32 := (Nat.div_eq_zero_iff_lt (by decide)).mp h3
    exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h4, Nat.lt_of_le_of_lt Nat.right_le_or h4⟩
  have := h2 _ _ h1
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- A 32-bit division of such numbers. -/
theorem udiv_any {w : Width} (hw : w = .W64 ∨ w = .W32) {a b : Nat} (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits) :
    udivW w (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) ∧ umodW w (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  have lo : ∀ x, x < 2 ^ w.bits → (low w (BitVec.ofNat 64 x)).toNat = x := fun x hx ↦ by
    rcases hw with rfl | rfl <;> simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at hx ⊢ <;> omega
  unfold udivW umodW
  rw [lo _ ha, lo _ hb]
  exact ⟨rfl, rfl⟩

theorem trunc32 {x : Nat} (h : x < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x)))).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **The quotient rounded up.** -/
theorem ceil_num {q r : Nat} (hq : q + 1 < 2 ^ 64) (hr : r < 2 ^ 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 (q + if r = 0 then 0 else 1) := by
  have h1 : BinOp.apply .sub .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (q + 1) := by
    show ((BitVec.ofNat 64 q).setWidth 64 - (BitVec.ofNat 64 18446744073709551615).setWidth 64).setWidth 64 = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [h1, ult_nat hr (by decide)]
  by_cases h : r = 0
  · subst h
    rw [show decide (0 < 1) = true from rfl, ite_eq_left rfl, sub_nat (by omega) hq]
    simp
  · rw [show decide (r < 1) = false from decide_eq_false (by omega), ite_eq_right (by decide), sub_nat (by omega) hq, ite_eq_right h]
    simp

/-- The quotient rounded up, as the model writes it. -/
theorem ceil_eq {a b : Nat} (hb : 0 < b) : (a / b + if a % b = 0 then 0 else 1) = (a + b - 1) / b := by
  have h := Nat.div_add_mod a b
  have hm := Nat.mod_lt a hb
  symm
  split
  · refine Nat.div_eq_of_lt_le ?_ ?_ <;> rw [Nat.mul_comm] <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  · refine Nat.div_eq_of_lt_le ?_ ?_ <;> rw [Nat.mul_comm] <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega

/-- **The next power of two**, as the code computes it. -/
theorem npo_num {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 60) :
    (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2)) = true then
      BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (UnOp.apply .clz .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615)))) (BitVec.ofNat 64 1)
      else BitVec.ofNat 64 1) = BitVec.ofNat 64 n.nextPowerOfTwo := by
  rw [ult_nat (by omega) (by decide)]
  by_cases h2 : n < 2
  · obtain rfl : n = 1 := by omega
    rw [Nat.nextPowerOfTwo_eq_self Nat.isPowerOfTwo_one]
    rfl
  · rw [decide_eq_false h2, ite_eq_left (by decide)]
    have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (n - 1) := by
      rw [add_nat]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    have hne : BitVec.ofNat 64 (n - 1) ≠ 0#64 := fun h ↦ by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    have hc := clz_toNat hne
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    have hl : Nat.log2 (n - 1) < 60 := (Nat.log2_lt (by omega)).mpr (by omega)
    have hcl : UnOp.apply .clz .W64 (BitVec.ofNat 64 (n - 1)) = BitVec.ofNat 64 (63 - Nat.log2 (n - 1)) := by
      show ((BitVec.ofNat 64 (n - 1)).setWidth 64).clz.setWidth 64 = _
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hs := ProverAsm.Commit.X64.Absorb.shr_apply_toNat (BitVec.ofNat 64 18446744073709551615) (c := 63 - Nat.log2 (n - 1)) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (18446744073709551615 : Nat) < 2 ^ 64), ones_shr (by omega)] at hs
    have hp : 2 ^ (Nat.log2 (n - 1) + 1) - 1 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [e1, hcl, npo_log (by omega), show BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 (63 - Nat.log2 (n - 1))) = BitVec.ofNat 64 (2 ^ (Nat.log2 (n - 1) + 1) - 1) from
      BitVec.eq_of_toNat_eq (by rw [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]), add_nat, Nat.sub_add_cancel (Nat.two_pow_pos _)]

/-- That power is one of these. -/
theorem npo_pow {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 60) : ∃ e < 61, n.nextPowerOfTwo = 2 ^ e := by
  by_cases h2 : n < 2
  · obtain rfl : n = 1 := by omega
    exact ⟨0, by decide, Nat.nextPowerOfTwo_eq_self Nat.isPowerOfTwo_one⟩
  · have hl : Nat.log2 (n - 1) < 60 := (Nat.log2_lt (by omega)).mpr (by omega)
    exact ⟨_, by omega, npo_log (by omega)⟩

/-- The blocks that a task takes, for the quotient's power `2 ^ e` and `2 ^ j` blocks of a lane. -/
@[expose] def perE (e j : Nat) : Nat := max (2 ^ j / 2 ^ e) (min 32 (2 ^ j))

/-- The code's terms of it, and of the number of a lane's tasks: variable 18 is the power, 19 the number of the blocks, 20 its logarithm. -/
@[expose] def minS : Sym := .ite (.cmp .ult .W64 (.var 19) (.lit 32)) (.var 19) (.lit 32)
@[expose] def shS : Sym := .bin .shr .W64 (.var 19) (.un .ctz .W64 (.var 18))
@[expose] def perS : Sym := .ite (.or (.cmp .ult .W64 minS shS) (.cmp .eq .W64 minS shS)) shS minS
@[expose] def partsS : Sym := .bin .add .W64 (.bin .shr .W64 (.var 19) (.un .ctz .W64 perS)) (.ite (.cmp .bit .W64 (.bin .sub .W64 perS (.lit 1)) (.var 20)) (.lit 1) (.lit 0))

/-- The same as functions of the three values. -/
def perB (p b : BitVec 64) : BitVec 64 :=
  let m := if CmpOp.apply .ult .W64 b (BitVec.ofNat 64 32) then b else BitVec.ofNat 64 32
  let s := BinOp.apply .shr .W64 b (UnOp.apply .ctz .W64 p)
  if CmpOp.apply .ult .W64 m s || CmpOp.apply .eq .W64 m s then s else m
def partsB (p b j : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BinOp.apply .shr .W64 b (UnOp.apply .ctz .W64 (perB p b))) (if CmpOp.apply .bit .W64 (BinOp.apply .sub .W64 (perB p b) (BitVec.ofNat 64 1)) j then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)

theorem tasks_num : ∀ e < 61, ∀ j < 15, perB (BitVec.ofNat 64 (2 ^ e)) (BitVec.ofNat 64 (2 ^ j)) = BitVec.ofNat 64 (perE e j) ∧
    partsB (BitVec.ofNat 64 (2 ^ e)) (BitVec.ofNat 64 (2 ^ j)) (BitVec.ofNat 64 j) = BitVec.ofNat 64 (partsOf (perE e j) (2 ^ j)) ∧ perE e j ≤ 2 ^ j ∧ 0 < perE e j ∧ partsOf (perE e j) (2 ^ j) ≤ 2 ^ j ∧
      0 < partsOf (perE e j) (2 ^ j) := by decide +kernel

theorem tasks_eval [Kraken.Labels] {env : Env} {e j : Nat} (he : e < 61) (hj : j < 15) (h1 : env.vars 18 = BitVec.ofNat 64 (2 ^ e)) (h2 : env.vars 19 = BitVec.ofNat 64 (2 ^ j)) (h3 : env.vars 20 = BitVec.ofNat 64 j) :
    perS.eval env = BitVec.ofNat 64 (perE e j) ∧ partsS.eval env = BitVec.ofNat 64 (partsOf (perE e j) (2 ^ j)) := by
  have h := tasks_num e he j hj
  rw [← h1, ← h2, ← h3] at h
  exact ⟨h.1, h.2.1⟩

end

#guard_axioms halves
#guard_axioms npo_num
#guard_axioms tasks_eval
#guard_axioms udiv_any

end ProverAsm.Whir.Rec.Zero
