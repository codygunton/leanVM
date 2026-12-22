module

public import ProverX64V3Clmul.Pool.Fixups.Mask
public import ProverX64V3Clmul.Hash.Facts

/-!
# The links' `reserve_rehash`, x86v3clmul: a group's masks

The code loads a group of 16 control bytes (`vmovdqa`/`vmovdqu`, lanes `grp r`, region `r`'s first
16 bytes) and takes their top bits (`vpmovmskb`, `msk r`).

- `msk_testBit`: bit `q` of the mask is set exactly when `q < 16` and byte `q` of the region has its
  top bit set (`EMPTY` or `DELETED`, not full).
- `msk_lt`: the mask is below `2 ^ 16`.
- `eval_not16_zero`: `xorw $-1` of the mask is zero exactly when every byte's top bit is set.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool.Fixups

@[expose] public section

/-- A group's lanes: region `r`'s first 16 bytes. -/
def grp (r : Nat) : List Sym := [.load r 0 8, .load r 8 8]

/-- A group's mask of top bits. -/
def msk (r : Nat) : Sym := movmskB 16 (grp r)

end

public section

variable [Kraken.Labels] {env : Env}

/-- Byte `q < 16` of a group: region `r`'s byte `q` in the environment's memory. -/
theorem byteV_grp {r q : Nat} (hq : q < 16) :
    byteV env (grp r) q = ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt (grp r) (q / 8) = .load r (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt, grp]
  have hb := byteOf_load (env := env) (r := r) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- **A group's mask, bit by bit.** -/
theorem msk_testBit (r q : Nat) :
    ((msk r).eval env).toNat.testBit q = (decide (q < 16) &&
      (((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat.testBit 7)) := by
  rw [← BitVec.getLsbD, msk, movmskB_getLsbD (by decide)]
  by_cases hq : q < 16
  · rw [byteV_grp hq]
  · simp [hq]

theorem msk_lt (r : Nat) : ((msk r).eval env).toNat < 2 ^ 16 := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  rw [msk_testBit]
  simp [show ¬ i < 16 by omega]

/-- A byte's top bit is set exactly when it is `0x80` or more. -/
theorem testBit7_iff (b : UInt8) : b.toNat.testBit 7 = decide (0x80 ≤ b.toNat) := by
  have := b.toNat_lt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : 0x80 ≤ b.toNat
  · simp only [h, decide_true]
    rw [show b.toNat / 2 ^ 7 = 1 by omega]; rfl
  · simp only [h, decide_false]
    rw [show b.toNat / 2 ^ 7 = 0 by omega]; rfl

/-- **`xorw $-1, %bp` of the mask is zero** exactly when every byte of the group has its top bit
set. -/
theorem eval_not16_zero (r : Nat) :
    (SBool.cmp .eq .W16 (.bin .xor .W16 (msk r) (.lit 18446744073709551615)) (.lit 0)).eval env = true ↔
      ∀ q < 16, 0x80 ≤ ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hlt := msk_lt (env := env) r
  generalize hM : (msk r).eval env = M at hlt
  have hbits : ∀ q, M.toNat.testBit q = (decide (q < 16) &&
      decide (0x80 ≤ ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat)) := by
    intro q; rw [← hM, msk_testBit, testBit7_iff]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, hM]
  rw [beq_iff_eq]
  have hlow : ∀ x : BitVec 64, low .W16 x = x.setWidth 16 := fun _ => rfl
  rw [hlow, hlow, hlow]
  constructor
  · intro h q hq
    have h1 : (M.setWidth 16 ^^^ (BitVec.ofNat 64 18446744073709551615).setWidth 16) = 0#16 := by
      simpa [ext, low] using h
    have h2 : M.setWidth 16 = BitVec.ofNat 16 65535 := by
      have := congrArg (· ^^^ (BitVec.ofNat 64 18446744073709551615).setWidth 16) h1
      simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
      simpa using this
    have h3 : M.toNat = 65535 := by
      have := congrArg BitVec.toNat h2
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
    have := hbits q
    rw [h3, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one] at this
    simpa [hq] using this.symm
  · intro h
    have h3 : M.toNat = 2 ^ 16 - 1 := by
      apply Nat.eq_of_testBit_eq
      intro q
      rw [hbits, Nat.testBit_two_pow_sub_one]
      by_cases hq : q < 16
      · have := h q hq
        simp only [hq, decide_true, Bool.true_and]
        exact (decide_eq_true this).symm ▸ rfl
      · simp [hq]
    apply BitVec.eq_of_toNat_eq
    simp [ext, low, BitVec.toNat_xor, BitVec.toNat_setWidth, h3]

end

end ProverX64V3Clmul.Hash
