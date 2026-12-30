module

public import Elf.X64.Sym.Cfg.Cut
public import ProverAsm.Bus.X64.Sort.Kit

/-!
# Symbolic addresses and counts as numbers

`nv_…`: the value of a symbolic operation on numbers is a number (`BitVec.ofNat 64 x`); `pv_add`: a base plus numbers is the base plus their sum.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Bus.X64.Sort (ev_add ev_ult ev_eq)

public section

variable [Kraken.Labels] {E : Env} {a b : Sym} {x y : Nat} {B : BitVec 64}

omit [Kraken.Labels] in
theorem num_eq {y z : Nat} (h : y = z) : BitVec.ofNat 64 y = BitVec.ofNat 64 z := by rw [h]

theorem nv_lit (n : Nat) : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl

theorem nv_add (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) :
    (Sym.bin .add .W64 a b).eval E = BitVec.ofNat 64 (x + y) := by
  rw [ev_add, ha, hb, BitVec.ofNat_add]

theorem nv_mul (ha : a.eval E = BitVec.ofNat 64 x) (n : Nat) : (Sym.bin .mul .W64 a (.lit n)).eval E = BitVec.ofNat 64 (x * n) := by
  show BinOp.apply .mul .W64 (a.eval E) (BitVec.ofNat 64 n) = _
  simp only [BinOp.apply, low_W64, ext_W64, ha, BitVec.ofNat_mul]

/-- The number first. -/
theorem nv_mul' (n : Nat) (hb : b.eval E = BitVec.ofNat 64 y) : (Sym.bin .mul .W64 (.lit n) b).eval E = BitVec.ofNat 64 (n * y) := by
  show BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64, hb, BitVec.ofNat_mul]

theorem nv_shl (ha : a.eval E = BitVec.ofNat 64 x) {n : Nat} (hn : n < 64) :
    (Sym.bin .shl .W64 a (.lit n)).eval E = BitVec.ofNat 64 (x * 2 ^ n) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 n) = _
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 n hn, ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem nv_shr (ha : a.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) {n : Nat} (hn : n < 64) :
    (Sym.bin .shr .W64 a (.lit n)).eval E = BitVec.ofNat 64 (x / 2 ^ n) := by
  show BinOp.apply .shr .W64 (a.eval E) (BitVec.ofNat 64 n) = _
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 n hn, ha]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 x) >>> n).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem nv_sub (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (h : y ≤ x) :
    (Sym.bin .sub .W64 a b).eval E = BitVec.ofNat 64 (x - y) := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64, ha, hb]
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [BitVec.ofNat_add, Nat.add_sub_cancel_left, BitVec.add_comm, BitVec.add_sub_cancel]

theorem nv_ite {c : SBool} {p : Prop} [Decidable p] (hc : c.eval E = decide p) (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) :
    (Sym.ite c a b).eval E = BitVec.ofNat 64 (if p then x else y) := by
  show (if c.eval E then a.eval E else b.eval E) = _
  rw [hc, ha, hb]
  by_cases h : p <;> simp [h]

theorem nv_lt (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .ult .W64 a b).eval E = decide (x < y) := by
  rw [ev_ult, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem nv_eq (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq, ha, hb, decide_eq_decide]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- On bytes. -/
theorem nv_eq8 (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 256) (hy : y < 256) :
    (SBool.cmp .eq .W8 a b).eval E = decide (x = y) := by
  show CmpOp.apply .eq .W8 (a.eval E) (b.eval E) = _
  have e : ∀ {z : Nat}, z < 256 → (low .W8 (BitVec.ofNat 64 z)).toNat = z := fun hz ↦ by
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [CmpOp.apply, ha, hb]
  by_cases h : x = y
  · simp [h]
  · have : low .W8 (BitVec.ofNat 64 x) ≠ low .W8 (BitVec.ofNat 64 y) := fun h' ↦ h (by rw [← e hx, ← e hy, h'])
    simp [h, this]

theorem nv_not {c : SBool} {p : Prop} [Decidable p] (hc : c.eval E = decide p) : (SBool.not c).eval E = decide (¬ p) := by
  show (!c.eval E) = _
  rw [hc, decide_not]

/-- A mask of low bits. -/
theorem nv_and {w : Width} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hw : w.bits ≤ 64) (hm : m < 2 ^ w.bits) :
    (Sym.bin .and w a (.lit m)).eval E = BitVec.ofNat 64 (x &&& m) := by
  show BinOp.apply .and w (a.eval E) (BitVec.ofNat 64 m) = _
  have hm64 : m < 2 ^ 64 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hw)
  simp only [BinOp.apply, low, ext, ha]
  apply BitVec.eq_of_toNat_eq
  have h1 : x &&& m < 2 ^ w.bits := Nat.lt_of_le_of_lt Nat.and_le_right hm
  have h2 : x &&& m < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_right hm64
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hm, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw), Nat.mod_eq_of_lt h2]
  have e : x % 2 ^ w.bits &&& m = x &&& m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < w.bits
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow (x := m) (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]
      simp
  rw [e, Nat.mod_eq_of_lt h2]

theorem nv_trunc (ha : a.eval E = BitVec.ofNat 64 x) : (Sym.un .trunc .W32 a).eval E = BitVec.ofNat 64 (x % 2 ^ 32) := by
  show UnOp.apply .trunc .W32 (a.eval E) = _
  simp only [UnOp.apply, low, ext, Width.bits, ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem pv_add (ha : a.eval E = B + BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) :
    (Sym.bin .add .W64 a b).eval E = B + BitVec.ofNat 64 (x + y) := by
  rw [ev_add, ha, hb, BitVec.ofNat_add, BitVec.add_assoc]

/-- The number first. -/
theorem pv_add' (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = B + BitVec.ofNat 64 y) :
    (Sym.bin .add .W64 a b).eval E = B + BitVec.ofNat 64 (x + y) := by
  rw [ev_add, ha, hb, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm _ B, BitVec.add_assoc]

theorem pv_zero (ha : a.eval E = B) : a.eval E = B + BitVec.ofNat 64 0 := ha.trans (BitVec.add_zero _).symm

/-- A number taken from an address, `c` added as `2 ^ 64 - c`. -/
theorem pv_neg (ha : a.eval E = B + BitVec.ofNat 64 x) {c : Nat} (hc : c ≤ x) (h64 : c ≤ 2 ^ 64) :
    (Sym.bin .add .W64 a (.lit (2 ^ 64 - c))).eval E = B + BitVec.ofNat 64 (x - c) := by
  rw [pv_add ha (nv_lit _)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
