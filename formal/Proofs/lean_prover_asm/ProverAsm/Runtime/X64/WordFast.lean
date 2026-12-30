module

public import ProverAsm.Runtime.X64.FileFast
import ProverAsm.Heavy

/-!
# Words of a file's tree in one step

`numN t o k`: the `k` bytes from `o`, as one little-endian number, from two leaves of the tree. The kernel computes it with a few operations
on large numbers, not with one look-up for each byte. `num_field`: a part of such a number is the number of that part. `read16`, `read32`,
`read64`: the parser's reads of `img t n` are these numbers.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness

@[expose] public section

/-- The `k` bytes from `o`, byte by byte. -/
def wordF (t : NatTree) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, o => byteN t o + 256 * wordF t k (o + 1)

/-- Two leaves of `n` bytes in one number. -/
def twoL (n a b : Nat) : Nat := a % 256 ^ n + 256 ^ n * b

/-- **The `k` bytes from `o`**, for `k ≤ 1024`. -/
def numN (t : NatTree) (o k : Nat) : Nat := (twoL 1024 (t.get (o / 1024)) (t.get (o / 1024 + 1)) >>> (8 * (o % 1024))) % 256 ^ k

end

public section

theorem byteN_lt (t : NatTree) (i : Nat) : byteN t i < 256 := Nat.mod_lt _ (by decide)

theorem wordF_lt (t : NatTree) : ∀ k o, wordF t k o < 256 ^ k
  | 0, _ => Nat.one_pos
  | k + 1, o => by
    have h1 := byteN_lt t o
    have h2 := wordF_lt t k (o + 1)
    rw [wordF, Nat.pow_succ]
    omega

theorem wordF_add (t : NatTree) : ∀ a b o, wordF t (a + b) o = wordF t a o + 256 ^ a * wordF t b (o + a)
  | 0, b, o => by simp [wordF]
  | a + 1, b, o => by
    rw [show a + 1 + b = (a + b) + 1 by omega, wordF, wordF, wordF_add t a b (o + 1), show o + 1 + a = o + (a + 1) by omega,
      Nat.pow_succ, Nat.mul_add, Nat.mul_comm (256 ^ a) 256, Nat.mul_assoc, Nat.add_assoc]

private theorem twoL_low {n a b j : Nat} (h : j < n) : twoL n a b / 256 ^ j % 256 = a / 256 ^ j % 256 := by
  have hp : 0 < 256 ^ j := Nat.pow_pos (by decide)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have e : 256 ^ (j + d + 1) = 256 ^ j * (256 * 256 ^ d) := by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
  unfold twoL
  rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ hp, Nat.mod_mul_right_div_self, Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.mod_mul_right_mod]

private theorem twoL_high {n a b j : Nat} : twoL n a b / 256 ^ (n + j) = b / 256 ^ j := by
  have hp : 0 < 256 ^ n := Nat.pow_pos (by decide)
  unfold twoL
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

private theorem shift_eq (x j : Nat) : x >>> (8 * j) = x / 256 ^ j := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

private theorem word_of {t : NatTree} {X : Nat} : ∀ {k s o : Nat}, (∀ i < k, X / 256 ^ (s + i) % 256 = byteN t (o + i)) →
    X / 256 ^ s % 256 ^ k = wordF t k o
  | 0, _, _, _ => by rw [Nat.pow_zero, Nat.mod_one, wordF]
  | k + 1, s, o, h => by
    have h0 := h 0 (Nat.succ_pos _)
    rw [Nat.add_zero, Nat.add_zero] at h0
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul, h0, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
      word_of (s := s + 1) (o := o + 1) fun i hi ↦ ?_, wordF]
    rw [show s + 1 + i = s + (i + 1) by omega, show o + 1 + i = o + (i + 1) by omega]
    exact h (i + 1) (Nat.succ_lt_succ hi)

/-- **`numN` has the bytes.** -/
theorem num_word (t : NatTree) (o : Nat) {k : Nat} (hk : k ≤ 1024) : numN t o k = wordF t k o := by
  unfold numN
  rw [shift_eq]
  refine word_of fun i hi ↦ ?_
  have hr : o % 1024 < 1024 := Nat.mod_lt _ (by decide)
  unfold byteN
  rw [shift_eq]
  by_cases h : o % 1024 + i < 1024
  · rw [twoL_low h, show (o + i) / 1024 = o / 1024 by omega, show (o + i) % 1024 = o % 1024 + i by omega]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [hj, twoL_high, show (o + i) / 1024 = o / 1024 + 1 by omega, show (o + i) % 1024 = j by omega]

/-- **The number of `b` bytes at the place `a` in a number of `c` bytes.** -/
theorem num_field (t : NatTree) (o : Nat) {a b c : Nat} (h : a + b ≤ c) (hc : c ≤ 1024) :
    numN t (o + a) b = numN t o c / 256 ^ a % 256 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [num_word t _ (by omega), num_word t _ hc, wordF_add, wordF_add, Nat.add_assoc, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (wordF_lt _ _ _), Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordF_lt _ _ _)]

/-! ## The parser's reads -/

variable {t : NatTree} {n o : Nat}

theorem img_size (t : NatTree) (n : Nat) : (img t n).size = n := Array.size_ofFn

theorem get_img (h : o < (img t n).size) : (img t n).get o h = imgByte t o := Array.getElem_ofFn _

theorem imgByte_toNat (t : NatTree) (o : Nat) : (imgByte t o).toNat = byteN t o := by
  unfold imgByte
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (byteN_lt t o)

theorem read8 (h : o < n) : readU8 (img t n) o = some (imgByte t o) := by
  unfold readU8
  rw [dite_eq_left (by rw [img_size]; exact h), get_img]

private theorem or_add {a b j : Nat} (h : a < 2 ^ j) : a ||| b <<< j = a + b * 2 ^ j := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.add_comm]

private theorem or16 {x y i : UInt16} {j : Nat} (hi : i.toNat % 16 = j) (ha : x.toNat < 2 ^ j) (hb : y.toNat * 2 ^ j < 2 ^ 16) :
    (x ||| y <<< i).toNat = x.toNat + y.toNat * 2 ^ j := by
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, ← Nat.shiftLeft_eq, or_add ha, Nat.shiftLeft_eq]

private theorem or32 {x y i : UInt32} {j : Nat} (hi : i.toNat % 32 = j) (ha : x.toNat < 2 ^ j) (hb : y.toNat * 2 ^ j < 2 ^ 32) :
    (x ||| y <<< i).toNat = x.toNat + y.toNat * 2 ^ j := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, ← Nat.shiftLeft_eq, or_add ha, Nat.shiftLeft_eq]

private theorem or64 {x y i : UInt64} {j : Nat} (hi : i.toNat % 64 = j) (ha : x.toNat < 2 ^ j) (hb : y.toNat * 2 ^ j < 2 ^ 64) :
    (x ||| y <<< i).toNat = x.toNat + y.toNat * 2 ^ j := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, ← Nat.shiftLeft_eq, or_add ha, Nat.shiftLeft_eq]

theorem read16 (h : o + 2 ≤ n) : ∃ v, readU16LE (img t n) o = some v ∧ v.toNat = numN t o 2 := by
  unfold readU16LE
  rw [dite_eq_left (by rw [img_size]; exact h)]
  refine ⟨_, rfl, ?_⟩
  simp only [get_img]
  have h0 := byteN_lt t o
  have h1 := byteN_lt t (o + 1)
  rw [num_word t o (by decide), or16 (j := 8) rfl] <;> simp only [UInt8.toNat_toUInt16, imgByte_toNat, wordF] <;> omega

private theorem u32 {a b c d : UInt8} : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
    a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have e1 : (a.toUInt32 ||| (b.toUInt32 <<< 8)).toNat = a.toNat + b.toNat * 2 ^ 8 := by
    rw [or32 (j := 8) rfl] <;> simp only [UInt8.toNat_toUInt32] <;> omega
  have e2 : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16)).toNat = a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 := by
    rw [or32 (j := 16) rfl, e1] <;> simp only [e1, UInt8.toNat_toUInt32] <;> omega
  rw [or32 (j := 24) rfl, e2] <;> simp only [e2, UInt8.toNat_toUInt32] <;> omega

private theorem u64 {a b c d : UInt8} : (a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24)).toNat =
    a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have e1 : (a.toUInt64 ||| (b.toUInt64 <<< 8)).toNat = a.toNat + b.toNat * 2 ^ 8 := by
    rw [or64 (j := 8) rfl] <;> simp only [UInt8.toNat_toUInt64] <;> omega
  have e2 : (a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16)).toNat = a.toNat + b.toNat * 2 ^ 8 + c.toNat * 2 ^ 16 := by
    rw [or64 (j := 16) rfl, e1] <;> simp only [e1, UInt8.toNat_toUInt64] <;> omega
  rw [or64 (j := 24) rfl, e2] <;> simp only [e2, UInt8.toNat_toUInt64] <;> omega

theorem read32 (h : o + 4 ≤ n) : ∃ v, readU32LE (img t n) o = some v ∧ v.toNat = numN t o 4 := by
  unfold readU32LE
  rw [dite_eq_left (by rw [img_size]; exact h)]
  refine ⟨_, rfl, ?_⟩
  simp only [get_img]
  rw [num_word t o (by decide), u32]
  simp only [imgByte_toNat, wordF, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem read64 (h : o + 8 ≤ n) : ∃ v, readU64LE (img t n) o = some v ∧ v.toNat = numN t o 8 := by
  unfold readU64LE
  rw [dite_eq_left (by rw [img_size]; exact h)]
  refine ⟨_, rfl, ?_⟩
  simp only [get_img]
  have hb := fun i ↦ byteN_lt t i
  have b0 := hb o
  have b1 := hb (o + 1)
  have b2 := hb (o + 2)
  have b3 := hb (o + 3)
  have b4 := hb (o + 4)
  have b5 := hb (o + 5)
  have b6 := hb (o + 6)
  have b7 := hb (o + 7)
  rw [num_word t o (by decide), or64 (j := 32) rfl, u64, u64] <;>
    simp only [u64, imgByte_toNat, wordF, Nat.add_assoc, Nat.reduceAdd] <;> omega

end

#guard_axioms num_field
#guard_axioms read16
#guard_axioms read32
#guard_axioms read64

end ProverAsm.Runtime.X64
