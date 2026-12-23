module

public import Elf.X64.Sym.LinSound

/-!
# `DigitDecomposeExp`'s digit arithmetic (x86-64)

A digit of the logarithm `n < 2^128` in two words, the same in `walk::<Mem>`'s and
`walk::<Segment>`'s `DigitDecomposeExp` handlers: `n >>> fr`'s low word for `fr < 128` (`shr128_lo` with `shrd`, `shr128_hi` with
`shr`), and the digit `n >>> fr &&& (2^db - 1)` for `db ≤ 64`, the mask `-1 << db` (`0` at
`db = 64`) inverted.
-/

namespace ProverX64V3Clmul.Execute.DigitArith

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcX64.Sym.Lin (shrd_eq)

@[expose] public section


theorem shr128_hi (n fr : Nat) (hn : n < 2 ^ 128) (h1 : 64 ≤ fr) (h2 : fr < 128) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (n / 2 ^ 64)) (BitVec.ofNat 64 fr) =
      BitVec.ofNat 64 ((n >>> fr) % 2 ^ 64) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 fr) = fr - 64 := by
    unfold shiftCount
    rw [show shiftMask .W64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hlt : n / 2 ^ fr < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
  have hh : n / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact hn
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hh, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 + (fr - 64) = fr by omega,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem shr128_lo (n fr : Nat) (h2 : fr < 64) :
    TernOp.apply .shrd .W64 (BitVec.ofNat 64 (n % 2 ^ 64)) (BitVec.ofNat 64 (n / 2 ^ 64))
      (BitVec.ofNat 64 fr) = BitVec.ofNat 64 ((n >>> fr) % 2 ^ 64) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 fr) = fr := by
    unfold shiftCount
    rw [show shiftMask .W64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rcases Nat.eq_zero_or_pos fr with h0 | h0
  · subst h0
    simp only [TernOp.apply, hc, low_W64, ext_W64]
    simp
  rw [shrd_eq _ _ _ hc h0 h2]
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_div_two_pow]
  by_cases hi : i < 64
  · by_cases hj : fr + i < 64
    · simp [hi, hj]
      intro _ h; omega
    · simp [hi, hj]
      rw [show i - (64 - fr) + 64 = fr + i by omega]
      simp [show 64 ≤ i + fr by omega, show i - (64 - fr) < 64 by omega]
  · simp [hi]
    intro _; omega

/-- **The mask's complement**: `-1 << db` (`0` for `db = 64`), inverted, is `2^db - 1`. -/
theorem notMask_apply : ∀ db : Fin 65,
    UnOp.apply .not .W64 (BitVec.ofNat 64 (if db.val = 64 then 0 else 2 ^ 64 - 2 ^ db.val)) =
      BitVec.ofNat 64 (2 ^ db.val - 1) := by
  decide +kernel

/-- **The mask** the code stores: `-1 << db`, `0` for `db = 64`. -/
theorem mask_apply : ∀ db : Fin 65,
    (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8
        (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 db.val)) (BitVec.ofNat 64 64))
        (BitVec.ofNat 64 0) then
      BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615)
        (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 db.val))
    else BitVec.ofNat 64 0) = BitVec.ofNat 64 (if db.val = 64 then 0 else 2 ^ 64 - 2 ^ db.val) := by
  decide +kernel

/-- A word is `0`. -/
theorem eq0_apply {v : Nat} (hv : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 0) = decide (v = 0) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h0 : v = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.zero_mod] at this
    exact h0 this

/-- `from`'s bit `6`, `from < 128`. -/
theorem bit6_apply {fr : Nat} (hf : fr < 128) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 fr) (BitVec.ofNat 64 64))
      (BitVec.ofNat 64 0) = decide (fr < 64) :=
  (by decide +kernel : ∀ x : Fin 128, CmpOp.apply .eq .W8 (BinOp.apply .and .W8
    (BitVec.ofNat 64 x.val) (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) = decide (x.val < 64))
    ⟨fr, hf⟩

/-- A product of words. -/
theorem mul64_apply (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod]

/-- **`from` past `127`** (`ja` after `cmpq $127`). -/
theorem big_apply {a : Nat} (ha : a < 2 ^ 64) :
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 127) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 127)) = decide (127 < a) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  by_cases h1 : a = 127
  · subst h1; decide
  · have hne : (BitVec.ofNat 64 a == BitVec.ofNat 64 127) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
      exact h1 this
    rw [hne]
    simp only [Bool.not_false, Bool.and_true]
    rcases (show a < 127 ∨ 127 < a by omega) with h2 | h2
    · have h3 : ¬ 127 < a := by omega
      simp [h2, h3]
    · have h3 : ¬ a < 127 := by omega
      simp [h2, h3]

/-- **The digit**: the low word of `n >>> fr` masked by `2^db - 1`, `db ≤ 64`. -/
theorem and_mask_apply {x db : Nat} (hx : x < 2 ^ 64) (hdb : db ≤ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 (2 ^ db - 1)) (BitVec.ofNat 64 x) =
      BitVec.ofNat 64 (x &&& (2 ^ db - 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hm : 2 ^ db - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hdb; omega
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm]
  rw [Nat.and_comm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]

end

end ProverX64V3Clmul.Execute.DigitArith
