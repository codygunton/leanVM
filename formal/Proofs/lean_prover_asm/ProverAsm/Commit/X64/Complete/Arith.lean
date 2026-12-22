module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Lemmas

/-!
# `MerkleBuilder::complete`: the machine's arithmetic

The values of the operations `complete`'s walks compute, on numbers that do not wrap: shifts by a count
below 64 (`shr_toNat`, by a count truncated to 32 bits or masked to 6, `shiftCount_trunc`, `and63`), `bsr`
(`bsr_toNat`: the base-2 logarithm of a nonzero value), the climb's height `log2 max(n / 4, 1)`
(`height_eq`), sums, differences and the shift by 5 (`shl5_toNat`).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

theorem shiftCount_lt {y : BitVec 64} (hy : y.toNat < 64) : shiftCount .W64 y = y.toNat := by
  unfold shiftCount shiftMask
  rw [toNat_low, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Width.bits]
  omega

/-- A 64-bit logical right shift by a count below 64. -/
theorem shr_toNat (x : BitVec 64) {y : BitVec 64} (hy : y.toNat < 64) :
    (BinOp.apply .shr .W64 x y).toNat = x.toNat >>> y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lt hy]
  exact BitVec.toNat_ushiftRight x _

/-- The low 32 bits of a value below `2^32`. -/
theorem trunc32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

/-- A 32-bit mask by `63` of a value below 64. -/
theorem and63 {x : BitVec 64} (hx : x.toNat < 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 63) = x := by
  rw [trunc32 (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Width.bits]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `bsr` of a nonzero value: its base-2 logarithm. -/
theorem bsr_toNat {x : BitVec 64} (hx : x ≠ 0) : (UnOp.apply .bsr .W64 x).toNat = Nat.log2 x.toNat := by
  simp only [UnOp.apply, low_W64, ext_W64]
  have hlt : x.clz.toNat < 64 := by
    have := (BitVec.clz_lt_iff_ne_zero (x := x)).mpr hx
    exact this
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
  have hl : Nat.log2 x.toNat = 63 - x.clz.toNat := by
    apply Nat.le_antisymm
    · have := (Nat.log2_lt hx0).mpr (show x.toNat < 2 ^ (64 - x.clz.toNat) from h2)
      omega
    · exact (Nat.le_log2 hx0).mpr h1
  rw [hl, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hb : (Width.W64.bits - 1) % 2 ^ 64 = 63 := rfl
  rw [hb]
  omega

/-- A sum below `2^64`. -/
theorem add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (BinOp.apply .add .W64 x y).toNat = x.toNat + y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

/-- A difference that does not wrap. -/
theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
  omega

/-- A shift left by 5 that does not wrap. -/
theorem shl5_toNat {x : BitVec 64} (h : 32 * x.toNat < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 5)).toNat = 32 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A shift left by 4 that does not wrap. -/
theorem shl4_toNat {x : BitVec 64} (h : 16 * x.toNat < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 4)).toNat = 16 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A 64-bit `<`. -/
theorem ult_toNat (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

/-- A 64-bit `==`. -/
theorem eq_toNat (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- `max(x >> 2, 1)`, by `cmp $1` and `adc $0`. -/
theorem max_eq (x : BitVec 64) :
    (BinOp.apply .add .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 2))
      (if CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1) = true
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)).toNat = max (x.toNat / 4) 1 := by
  have hs : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 2)).toNat = x.toNat / 4 := by
    rw [shr_toNat x (by decide), Nat.shiftRight_eq_div_pow]; rfl
  have hx := x.isLt
  rw [ult_toNat, hs]
  by_cases h : x.toNat / 4 < 1
  · rw [ite_eq_left (by simpa using h), add_toNat (by rw [hs]; simp; omega), hs]
    simp; omega
  · rw [ite_eq_right (by simpa using h), add_toNat (by rw [hs]; simp; omega), hs]
    simp; omega

end

end ProverAsm.Commit.X64.Complete
