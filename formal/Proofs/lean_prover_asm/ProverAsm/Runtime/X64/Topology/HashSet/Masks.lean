module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseBits
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel
public import ProverX64V3Clmul.Shim.Drop.Hints.Bits
public import ProverAsm.Runtime.X64.Topology.HashSet.Model
public import ProverAsm.Runtime.X64.Topology.HashSet.Values

/-!
# The masks of the hash set's groups

`msk r` is the mask of region `r`'s 16 control bytes that are not full (`VPMOVMSKB`: their top bits), as a walk leaves
it. The rehash looks for the full ones in its complement (`Fulls`, the bits of a 64-bit value's low 16) and for the
others in the mask itself (`Specials`). `Fulls.first`, `Fulls.clear` and `Specials.first` are the steps on the lowest
bit; `exists_special`, `small_of` and `slot0_ok` say that the probe ends at a bucket that is not full.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverX64V3Clmul.Shim.Drop.Hints (nlo nlo_testBit nlo_lt not32_lo mergeXor_lo xorZero andZero ctz32_lo clr_lo
  byteV_reg)

@[expose] public section

/-- The mask of the 16 bytes at region `r` that are not full. -/
abbrev msk (r : Nat) : Sym := movmskB 16 [.load r 0 8, .load r 8 8]

/-- **The low 16 bits of `x` are the bytes of `f` that are full**, from `n` on. -/
def Fulls (f : Nat → UInt8) (n : Nat) (x : BitVec 64) : Prop :=
  ∀ j < 16, (x.toNat % 2 ^ 16).testBit j = decide ((f j).toNat < 0x80 ∧ n ≤ j)

/-- **The bits of `x` are the bytes of `f` that are not full.** -/
def Specials (f : Nat → UInt8) (x : BitVec 64) : Prop :=
  x.toNat < 2 ^ 16 ∧ ∀ j < 16, x.toNat.testBit j = decide (0x80 ≤ (f j).toNat)

/-- **Region `r`'s 16 bytes are `f`.** -/
def GrpAt (env : Env) (r : Nat) (f : Nat → UInt8) : Prop :=
  ∀ j < 16, env.mem0.get? (env.base r + BitVec.ofNat 64 j) = some (f j)

end

public section

section
variable [Kraken.Labels] {env : Env} {r : Nat} {f : Nat → UInt8} {n : Nat} {x : BitVec 64}

omit [Kraken.Labels] in
theorem testBit7 (b : UInt8) : b.toNat.testBit 7 = decide (0x80 ≤ b.toNat) := by
  have := b.toNat_lt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : 0x80 ≤ b.toNat
  · rw [show b.toNat / 2 ^ 7 = 1 by omega]
    simp [h]
  · rw [show b.toNat / 2 ^ 7 = 0 by omega]
    simp [h]

theorem msk_bit (hg : GrpAt env r f) (j : Nat) :
    ((msk r).eval env).getLsbD j = (decide (j < 16) && decide (0x80 ≤ (f j).toNat)) := by
  rw [ProverX64V3Clmul.Pool.Fixups.movmskB_getLsbD (by decide)]
  by_cases hj : j < 16
  · rw [byteV_reg r hj, hg j hj, Option.getD_some, testBit7]
  · simp only [hj, decide_false, Bool.false_and]

/-- **A group's mask**: its bytes that are not full. -/
theorem msk_specials (hg : GrpAt env r f) : Specials f ((msk r).eval env) := by
  refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [BitVec.testBit_toNat, msk_bit hg, decide_eq_false (by omega), Bool.false_and]
  · rw [BitVec.testBit_toNat, msk_bit hg, decide_eq_true hj, Bool.true_and]

/-- Its complement: the full ones. -/
theorem nlo_fulls (hg : GrpAt env r f) (hx : x.toNat % 2 ^ 16 = nlo ((msk r).eval env)) : Fulls f 0 x := fun j hj ↦ by
  rw [hx, nlo_testBit _ hj, msk_bit hg, decide_eq_true hj, Bool.true_and, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

end

section
variable {f : Nat → UInt8} {n : Nat} {x : BitVec 64}

/-- A value below `2^16` whose bits are `P`'s is zero just when `P` holds nowhere. -/
theorem zero_of_bits {X : Nat} (hX : X < 2 ^ 16) (h : ∀ j < 16, X.testBit j = false) : X = 0 :=
  Nat.eq_of_testBit_eq fun j ↦ by
    rw [Nat.zero_testBit]
    by_cases hj : j < 16
    · exact h j hj
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega)))

/-- No full byte is left. -/
theorem Fulls.none (h : Fulls f n x) (h0 : x.toNat % 2 ^ 16 = 0) : ∀ j < 16, n ≤ j → ¬ (f j).toNat < 0x80 :=
  fun j hj hn hf ↦ by
    have := h j hj
    rw [h0, Nat.zero_testBit, decide_eq_true ⟨hf, hn⟩] at this
    exact absurd this (by decide)

/-- **The next full byte**: the lowest bit. -/
theorem Fulls.first (h : Fulls f n x) (h0 : x.toNat % 2 ^ 16 ≠ 0) :
    ∃ c, (UnOp.apply .ctz .W32 x).toNat = c ∧ c < 16 ∧ (f c).toNat < 0x80 ∧ n ≤ c ∧
      ∀ j, n ≤ j → j < c → ¬ (f j).toNat < 0x80 := by
  obtain ⟨h1, h2, h3⟩ := ctz32_lo x h0
  rw [h _ h3] at h1
  refine ⟨_, rfl, h3, (of_decide_eq_true h1).1, (of_decide_eq_true h1).2, fun j hn hj hf ↦ ?_⟩
  have := h2 j hj
  rw [h j (by omega)] at this
  exact of_decide_eq_false this ⟨hf, hn⟩

/-- **The lowest bit cleared**: the full bytes after it. -/
theorem Fulls.clear (h : Fulls f n x) (h0 : x.toNat % 2 ^ 16 ≠ 0) {y : BitVec 64}
    (hy : y.toNat % 2 ^ 16 = (x.toNat % 2 ^ 16) &&& (x.toNat % 2 ^ 16 - 1)) :
    Fulls f ((UnOp.apply .ctz .W32 x).toNat + 1) y := fun j hj ↦ by
  obtain ⟨h1, h2, h3⟩ := ctz32_lo x h0
  rw [hy, ProverX64V3Clmul.Pool.Fixups.testBit_and_sub_one h1 h2, h j hj, Bool.eq_iff_iff]
  have h4 := h1
  rw [h _ h3] at h4
  have h5 := (of_decide_eq_true h4).2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h6, h7⟩, h8⟩
    refine ⟨h6, ?_⟩
    by_contra hc
    have := h2 j (by omega)
    rw [h j hj] at this
    exact of_decide_eq_false this ⟨h6, h7⟩
  · rintro ⟨h6, h7⟩
    exact ⟨⟨h6, by omega⟩, by omega⟩

/-- A group with no byte that is not full. -/
theorem Specials.none (h : Specials f x) (h0 : x.toNat = 0) : ∀ j < 16, (f j).toNat < 0x80 := fun j hj ↦ by
  have := h.2 j hj
  rw [h0, Nat.zero_testBit] at this
  exact Nat.not_le.mp (of_decide_eq_false this.symm)

/-- **The first byte that is not full.** -/
theorem Specials.first (h : Specials f x) (h0 : x.toNat ≠ 0) :
    ∃ c, (UnOp.apply .ctz .W32 x).toNat = c ∧ c < 16 ∧ 0x80 ≤ (f c).toNat ∧ ∀ j < c, (f j).toNat < 0x80 := by
  have hm : x.toNat % 2 ^ 16 = x.toNat := Nat.mod_eq_of_lt h.1
  obtain ⟨h1, h2, h3⟩ := ctz32_lo x (by rw [hm]; exact h0)
  rw [hm] at h1 h2
  rw [h.2 _ h3] at h1
  refine ⟨_, rfl, h3, of_decide_eq_true h1, fun j hj ↦ ?_⟩
  have := h2 j hj
  rw [h.2 j (by omega)] at this
  exact Nat.not_le.mp (of_decide_eq_false this)

theorem andZero32 (hx : x.toNat < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_ext, toNat_low, toNat_low]
  simp only [Width.bits, BitVec.toNat_ofNat]
  omega

end

/-! ## Groups and slots -/

section
variable {t : SetTab} {G j pos : Nat}

/-- **A full byte of the group at `16 G ≤ mask` is a bucket's.** -/
theorem full_le (hs : t.Shape) (hG : 16 * G ≤ t.mask) (hj : j < 16) (hf : t.Full (16 * G + j)) :
    16 * G + j ≤ t.mask := by
  obtain ⟨n, hn⟩ := hs.pow2
  by_contra hgt
  by_cases h16 : 16 ≤ t.mask + 1
  · have hn4 : 4 ≤ n := by
      by_contra h
      have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨k, hk⟩ : 2 ^ 4 ∣ t.mask + 1 := hn ▸ Nat.pow_dvd_pow 2 hn4
    omega
  · have hd := hs.mirror (16 * G + j - (t.mask + 1)) (by omega)
    rw [show t.mask + 1 + (16 * G + j - (t.mask + 1)) = 16 * G + j by omega] at hd
    simp only [RawTable.trail, h16, ↓reduceIte,
      show t.mask + 1 + (16 * G + j - (t.mask + 1)) < 16 by omega] at hd
    rw [RawTable.Full, hd] at hf
    exact absurd hf (by decide)

/-- **A probe from `h` meets a group with a byte that is not full.** -/
theorem exists_special (hs : t.Shape) (he : ∃ e ≤ t.mask, ¬ t.Full e) (h : Nat) :
    ∃ n < t.mask + 1, ∃ j < 16, 0x80 ≤ (t.ctrl (t.probeAt h n + j)).toNat := by
  obtain ⟨i, hi⟩ := hs.findInsertSlot_isSome he h
  unfold findInsertSlot at hi
  obtain ⟨i0, hi0, -⟩ := Option.map_eq_some_iff.1 hi
  rw [show h &&& t.mask = t.probeAt h 0 from rfl, show (0 : Nat) = 16 * 0 from rfl] at hi0
  obtain ⟨n, -, hn, j, hj, -, -⟩ := slotFrom_spec t h _ 0 _ hi0
  exact ⟨n, by omega, j, firstSpecial_some hj⟩

/-- If a group's byte `j` is not full but its bucket is, the table has fewer than 16 buckets. -/
theorem small_of (hs : t.Shape) (hp : pos ≤ t.mask) (hj : j < 16) (hsp : 0x80 ≤ (t.ctrl (pos + j)).toNat)
    (hf : t.Full ((pos + j) &&& t.mask)) : t.mask + 1 < 16 := by
  by_contra h
  rw [hs.ctrl_group (by omega) hp hj] at hsp
  exact absurd hf (Nat.not_lt.mpr hsp)

/-- **The slot of a small table**: its first byte that is not full is a bucket's. -/
theorem slot0_ok (he : ∃ e ≤ t.mask, ¬ t.Full e) {c : Nat} (hc : ∀ i < c, (t.ctrl i).toNat < 0x80)
    (hcs : 0x80 ≤ (t.ctrl c).toNat) : c ≤ t.mask ∧ ¬ t.Full c := by
  obtain ⟨e, hem, hef⟩ := he
  refine ⟨?_, Nat.not_lt.mpr hcs⟩
  by_contra h
  exact hef (hc e (by omega))

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
