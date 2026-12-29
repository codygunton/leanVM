module

public import ProverX64V3Clmul.Execute.SegRun.Worker.GroupMaskDef
public import ProverX64V3Clmul.Execute.SegRun.Worker.FactsDef

/-!
# Part of `RetainBits` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Worker.RetainBits`:
`fullBits_eq`, `fullBits_testBit`, `end_apply`, `notGrp_low16`, `mergeGrp_low16`, `step79_apply`, `CtrlAt`, `low16_eq_fullBits`, `full_le_of_group`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.HashTable (RawTable)

@[expose] public section

theorem fullBits_eq (t : RawTable Nat Cell) (G : Nat) :
    fullBits t G = sumBits (fun j ↦ 16 * G + j ≤ t.mask ∧ t.Full (16 * G + j)) 16 := rfl

/-- **`fullBits`' bits**: bit `j` is set exactly when `j < 16` and bucket `16 G + j` is full. -/
theorem fullBits_testBit (t : RawTable Nat Cell) (G j : Nat) :
    (fullBits t G).testBit j =
      (decide (j < 16) && decide (16 * G + j ≤ t.mask ∧ t.Full (16 * G + j))) := by
  rw [fullBits_eq]
  exact (sumBits_spec _ 16).2 j

/-- **A full byte of a group is a bucket's**: the group at `16 G ≤ mask` has a full byte `j` only
at a bucket (with fewer than 16 buckets, the bytes past them are `EMPTY`, `trail`). -/
theorem full_le_of_group {K V : Type} {t : RawTable K V} (hs : t.Shape) {G j : Nat}
    (hG : 16 * G ≤ t.mask) (hj : j < 16) (hf : t.Full (16 * G + j)) : 16 * G + j ≤ t.mask := by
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

/-- **A 64-bit value whose low 16 bits are the group's full bytes** has `fullBits` there. -/
theorem low16_eq_fullBits {t : RawTable Nat Cell} (hs : t.Shape) {G : Nat}
    (hG : 16 * G ≤ t.mask) {x : BitVec 64}
    (hx : ∀ j < 16, x.getLsbD j = decide (t.Full (16 * G + j))) :
    x.toNat % 2 ^ 16 = fullBits t G := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, fullBits_testBit]
  by_cases hi : i < 16
  · rw [← BitVec.getLsbD, hx i hi]
    by_cases hf : t.Full (16 * G + i)
    · simp [hi, hf, full_le_of_group hs hG hi hf]
    · simp [hi, hf]
  · simp [hi]

section
variable [Kraken.Labels] {env : Env}

/-- **The 16 bytes at region `r` are `t`'s control bytes from `p`.** -/
def CtrlAt (env : Env) (r : Nat) (t : RawTable Nat Cell) (p : Nat) : Prop :=
  ∀ j < 16, env.mem0.get? (env.base r + BitVec.ofNat 64 j) = some (t.ctrl (p + j))

/-- **The complemented mask (`group0` to `headA`/`headB`)** has `fullBits t G` in its low 16
bits. -/
theorem notGrp_low16 {r : Nat} {t : RawTable Nat Cell} {G : Nat} (hs : t.Shape)
    (hG : 16 * G ≤ t.mask) (hm : CtrlAt env r t (16 * G)) :
    ((notGrpS r).eval env).toNat % 2 ^ 16 = fullBits t G := by
  refine low16_eq_fullBits hs hG fun j hj ↦ ?_
  simp only [notGrpS, Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_not, grpMaskS_getLsbD, hm j hj, Option.getD_some, Width.bits]
  simp [hj, show j < 32 by omega, show j < 64 by omega]

/-- **The merged mask (`groupA`, `groupB`)** has `fullBits t G` in its low 16 bits. -/
theorem mergeGrp_low16 {r : Nat} {t : RawTable Nat Cell} {G : Nat} (hs : t.Shape)
    (hG : 16 * G ≤ t.mask) (hm : CtrlAt env r t (16 * G)) :
    ((mergeGrpS r).eval env).toNat % 2 ^ 16 = fullBits t G := by
  refine low16_eq_fullBits hs hG fun j hj ↦ ?_
  have hff : (18446744073709551615 : Nat).testBit j = true := by
    rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp only [mergeGrpS, Sym.eval, BinOp.apply]
  rw [getLsbD_replaceLow (by decide) _ _ (by omega)]
  simp only [hj, ↓reduceIte, ext, low, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    grpMaskS_getLsbD, hm j hj, Option.getD_some, Width.bits, BitVec.getLsbD_ofNat, hff]
  simp [show j < 64 by omega]

end

/-- **Ghost 79**: `-c + -c * 4 = -(5 c)`, for `c = tzcnt`. -/
theorem step79_apply (c : BitVec 64) :
    BinOp.apply .add .W64 (UnOp.apply .neg .W64 c)
        (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 c) (BitVec.ofNat 64 4)) =
      -(c * 5#64) := by
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  rw [show (BitVec.ofNat 64 4) = 4#64 from rfl, BitVec.neg_mul, ← BitVec.sub_eq_add_neg,
    ← BitVec.neg_add]
  congr 1
  rw [show (5#64 : BitVec 64) = 1#64 + 4#64 from rfl, BitVec.mul_add, BitVec.mul_one]

/-- **The bucket's end**: the base plus `-5 j` times 8 is `base - 40 j`. -/
theorem end_apply (base : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 base
        (BinOp.apply .mul .W64 (-(BitVec.ofNat 64 j * 5#64)) (BitVec.ofNat 64 8)) =
      base - BitVec.ofNat 64 (40 * j) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.sub_eq_add_neg, BitVec.neg_mul]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod]
  congr 1
  ring

end

end ProverX64V3Clmul.Execute.SegRun.Worker
