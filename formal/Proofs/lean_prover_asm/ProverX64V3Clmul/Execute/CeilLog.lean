module

public import Elf.X64.Sym.Basic
import ProverX64V3Clmul.Hints.Find.Facts

/-!
# `log2_ceil`'s arithmetic on a `u128` in two words (x86-64)

rustc's code for `128 - (w - 1).leading_zeros()` on a `u128` `w` held in two 64-bit words, the
same in `walk::<Mem>`'s and `walk::<Segment>`'s `Log2Ceil` handlers:

- `sbbC_true_zero`, `sbbC_false_zero`, `addC_m1`: the borrow and carry flags of `w - 1` and of
  `w < 2`;
- `m1_words`: `w - 1`'s two words, the high word less the low word's borrow;
- `log2_hi`: a `u128`'s `log2` from its high word;
- `cl_apply`: `128 - clz(w - 1)` is `log2 (w - 1) + 1` for `w ≥ 2` (through the core library's
  `clz` bounds, `Hints.FindProof.clz_log2`).
-/

namespace ProverX64V3Clmul.Execute.CeilLog

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Hints.FindProof (clz_log2)

public section

/-! ## The flags of `word - 1` and of `word < 2` -/

theorem sbbC_true_zero (x : BitVec 64) :
    CmpOp.apply (.sbbC true) .W64 x (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.unsigned]
  by_cases hx : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx)
    subst this; decide
  · have hl := x.isLt
    simp
    have e : ((18446744073709551615 + (x.toNat : Int)) % 18446744073709551616) = x.toNat - 1 := by
      omega
    rw [e, decide_eq_false hx]
    simp

theorem sbbC_false_zero (x : BitVec 64) :
    CmpOp.apply (.sbbC false) .W64 x (BitVec.ofNat 64 0) = false := by
  simp [CmpOp.apply, low, Width.bits, BitVec.unsigned]

/-- `-1 + x` carries unless `x = 0`. -/
theorem addC_m1 (x : BitVec 64) :
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) x = !decide (x.toNat = 0) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.unsigned, BitVec.setWidth_eq]
  by_cases hx : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hx)
    subst this; decide
  · have hl := x.isLt
    simp
    have e : ((18446744073709551615 + (x.toNat : Int)) % 18446744073709551616) = x.toNat - 1 := by
      omega
    rw [e, decide_eq_false hx]
    simp
    omega

/-- `w - 1`'s two words, the high word less the low word's borrow. -/
theorem m1_words (w : Nat) (h1 : 1 ≤ w) (hw : w < 2 ^ 128) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w)).toNat =
      (w - 1) % 2 ^ 64 ∧
    (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
        (BitVec.ofNat 64 (w / 2 ^ 64)))
      (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat = (w - 1) / 2 ^ 64 := by
  rw [addC_m1]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  constructor
  · omega
  · by_cases h0 : w % 18446744073709551616 = 0 <;> simp [h0] <;> omega

/-- A `u128`'s `log2` from its high word. -/
theorem log2_hi (v : Nat) (hv : 2 ^ 64 ≤ v) : Nat.log2 v = 64 + Nat.log2 (v / 2 ^ 64) := by
  have hH : v / 2 ^ 64 ≠ 0 := by omega
  have a := Nat.log2_self_le hH
  have b := Nat.lt_log2_self (n := v / 2 ^ 64)
  rw [Nat.log2_eq_iff (by omega)]
  constructor
  · rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.mul_div_le v (2 ^ 64))
  · rw [show 64 + Nat.log2 (v / 2 ^ 64) + 1 = 64 + (Nat.log2 (v / 2 ^ 64) + 1) by omega, Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ v (by decide)) (Nat.mul_le_mul_left _ b)

/-- **`128 - clz(w - 1)`** of a `u128` `w ≥ 2` in two words: `log2 (w - 1) + 1`. -/
theorem cl_apply (w : Nat) (h2 : 2 ≤ w) (hw : w < 2 ^ 128) :
    BinOp.apply .sub .W32 (BitVec.ofNat 64 128)
      (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
          (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
            (BitVec.ofNat 64 (w / 2 ^ 64)))
            (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
              BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
          (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
            (BitVec.ofNat 64 (w / 2 ^ 64)))
            (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
              BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) then
        UnOp.apply .trunc .W32 (UnOp.apply .clz .W64
          (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
            (BitVec.ofNat 64 (w / 2 ^ 64)))
            (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) then
              BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      else BinOp.apply .add .W32 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w)))) =
      BitVec.ofNat 64 (Nat.log2 (w - 1) + 1) := by
  obtain ⟨hL, hH⟩ := m1_words w (by omega) hw
  generalize BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 w) = L
    at hL ⊢
  generalize BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
    (BitVec.ofNat 64 (w / 2 ^ 64))) (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615)
      (BitVec.ofNat 64 w) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = H at hH ⊢
  have hv : w - 1 < 2 ^ 128 := by omega
  by_cases hH0 : (w - 1) / 2 ^ 64 = 0
  · -- The high word of `w - 1` is `0`: `64 + clz` of the low word.
    have hHz : H = 0#64 := BitVec.eq_of_toNat_eq (by rw [hH, hH0]; rfl)
    subst hHz
    have hLn : L ≠ 0#64 := fun e ↦ by
      have := congrArg BitVec.toNat e; rw [hL] at this; simp at this; omega
    have hc := clz_log2 L hLn
    have hlog : Nat.log2 L.toNat ≤ 63 := by
      have := (Nat.log2_lt (n := L.toNat) (by omega) (k := 64)).mpr L.isLt; omega
    have hLv : L.toNat = w - 1 := by rw [hL]; omega
    rw [hLv] at hc hlog
    have hcond : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 0#64 0#64) (BitVec.ofNat 64 0)) =
        false := by decide
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
    apply BitVec.eq_of_toNat_eq
    simp [hc]
    omega
  · -- The high word's `clz`.
    have hHn : H ≠ 0#64 := fun e ↦ by
      have := congrArg BitVec.toNat e; rw [hH] at this; simp at this; omega
    have hc := clz_log2 H hHn
    have hlog : Nat.log2 H.toNat ≤ 63 := by
      have := (Nat.log2_lt (n := H.toNat) (by omega) (k := 64)).mpr H.isLt; omega
    have hlv := log2_hi (w - 1) (by omega)
    have hcond : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 H H) (BitVec.ofNat 64 0)) = true := by
      simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits, hHn]
    simp only [hcond, ↓reduceIte]
    rw [hH] at hc hlog
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at hc hlog hlv
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
    apply BitVec.eq_of_toNat_eq
    simp [hc, hlv]
    omega

end

end ProverX64V3Clmul.Execute.CeilLog
