module

public import ProverAsm.Runtime.X64.Topology.Value
public import Elf.X64.Sym.ReplaceLow

/-!
# Values of the hash set's walks

`ult32`, `lt64`, `le64`, `not_true`, `not_false`: a branch's condition as a fact on numbers. `sum64`: a sum of two
registers. `fits`, `mul8`: the check and the value of a size of 8 bytes a word. `and_high`,
`and7`: rounding down to a multiple of a power of two, and the rest by 8.
-/

namespace ProverAsm.Runtime.Topo.HashSet

open NativeRustcX64 NativeRustcX64.Sym

public section

section
variable [Kraken.Labels] {env : Env} {a b : Sym} {c : SBool}

theorem ult32 : (SBool.cmp .ult .W32 a b).eval env =
    decide ((a.eval env).toNat % 2 ^ 32 < (b.eval env).toNat % 2 ^ 32) := by
  simp only [SBool.eval, CmpOp.apply, BitVec.ult, toNat_low]

theorem not_true (h : (SBool.not c).eval env = true) : c.eval env = false := by
  cases hc : c.eval env
  · rfl
  · rw [SBool.eval, hc] at h
    exact absurd h (by decide)

theorem not_false (h : (SBool.not c).eval env = false) : c.eval env = true := by
  cases hc : c.eval env
  · rw [SBool.eval, hc] at h
    exact absurd h (by decide)
  · rfl

theorem lt64 (h : (SBool.cmp .ult .W64 a b).eval env = true) : (a.eval env).toNat < (b.eval env).toNat :=
  of_decide_eq_true (ult64.symm.trans h)

theorem le64 (h : (SBool.cmp .ult .W64 a b).eval env = false) : (b.eval env).toNat ≤ (a.eval env).toNat :=
  Nat.not_lt.mp (of_decide_eq_false (ult64.symm.trans h))

theorem lt32 (h : (SBool.cmp .ult .W32 a b).eval env = true) :
    (a.eval env).toNat % 2 ^ 32 < (b.eval env).toNat % 2 ^ 32 := of_decide_eq_true (ult32.symm.trans h)

theorem le32 (h : (SBool.cmp .ult .W32 a b).eval env = false) :
    (b.eval env).toNat % 2 ^ 32 ≤ (a.eval env).toNat % 2 ^ 32 :=
  Nat.not_lt.mp (of_decide_eq_false (ult32.symm.trans h))

/-- A nonzero test. -/
theorem zero64 (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = true) : a.eval env = 0 :=
  and64.symm.trans (of_decide_eq_true (eq64.symm.trans h))

theorem ne64 (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = false) : a.eval env ≠ 0 :=
  fun h0 ↦ of_decide_eq_false (eq64.symm.trans h) (and64.trans h0)

/-- No carry: the sum is exact. -/
theorem addC64 (h : (SBool.cmp .addC .W64 a b).eval env = false) :
    ((Sym.bin .add .W64 a b).eval env).toNat = (a.eval env).toNat + (b.eval env).toNat := by
  rw [add64]
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.unsigned, bne_eq_false_iff_eq] at h
  exact Int.ofNat_inj.mp (h.trans (Int.natCast_add _ _).symm)

/-- A carry: the sum is `2 ^ 64` or more. -/
theorem addC_big (h : (SBool.cmp .addC .W64 a b).eval env = true) : 2 ^ 64 ≤ (a.eval env).toNat + (b.eval env).toNat := by
  refine Classical.byContradiction fun hc ↦ ?_
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.unsigned, bne_iff_ne] at h
  refine h ?_
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)]
  exact Int.natCast_add _ _

/-- The greater of two is one of them. -/
theorem max2_or : ((Sym.ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) a b).eval env).toNat = (a.eval env).toNat ∨
    ((Sym.ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) a b).eval env).toNat = (b.eval env).toNat := by
  cases h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env
  · exact .inr (by rw [Sym.eval, h]; rfl)
  · exact .inl (by rw [Sym.eval, h]; rfl)

/-- At least 4: a greater value is the argument. -/
theorem max4_big : 4 < ((Sym.ite (.not (.cmp .ult .W64 a (.lit 5))) a (.lit 4)).eval env).toNat →
    ((Sym.ite (.not (.cmp .ult .W64 a (.lit 5))) a (.lit 4)).eval env).toNat = (a.eval env).toNat := fun h1 ↦ by
  cases h : (SBool.not (.cmp .ult .W64 a (.lit 5))).eval env
  · rw [Sym.eval, h] at h1
    exact absurd h1 (by show ¬ 4 < (BitVec.ofNat 64 4).toNat; decide)
  · rw [Sym.eval, h]
    rfl

/-- **Two flags**, each in a register's low byte: the byte `x or y` is `0` just when neither holds. -/
theorem or_flags {x y : Sym} {c d : SBool} : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))
    (.bin .merge .W8 y (.ite d (.lit 1) (.lit 0)))) (.lit 0)).eval env = (!c.eval env && !d.eval env) := by
  have hm : ∀ (u : BitVec 64) (e : SBool), low .W8 (BinOp.apply .merge .W8 u ((Sym.ite e (.lit 1) (.lit 0)).eval env)) =
      if e.eval env then 1#8 else 0#8 := fun u e ↦ by
    refine (setWidth_replaceLow u _).trans ?_
    cases he : e.eval env <;> rw [Sym.eval, he] <;> rfl
  show (low .W8 (ext .W8 (low .W8 (BinOp.apply .merge .W8 (x.eval env) ((Sym.ite c (.lit 1) (.lit 0)).eval env)) |||
    low .W8 (BinOp.apply .merge .W8 (y.eval env) ((Sym.ite d (.lit 1) (.lit 0)).eval env)))) == low .W8 (BitVec.ofNat 64 0)) = _
  rw [low_ext, hm, hm]
  cases c.eval env <;> cases d.eval env <;> rfl

/-- **The size's check**: `n` words are fewer than `2^64` bytes, if the byte that says otherwise is `0`. -/
theorem fits {x y n : Sym} (h : (SBool.cmp .eq .W8 (.bin .or .W8 x (.bin .merge .W8 y
    (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 n (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)).eval env =
      true) : (n.eval env).toNat < 2 ^ 61 := by
  cases hc : (SBool.cmp .eq .W64 (.bin .shr .W64 n (.lit 61)) (.lit 0)).eval env
  · refine absurd h ?_
    have h1 : (Sym.ite (.not (.cmp .eq .W64 (.bin .shr .W64 n (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)).eval env =
        1#64 := by
      rw [Sym.eval, SBool.eval, hc]
      rfl
    show ¬ CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (x.eval env) (BinOp.apply .merge .W8 (y.eval env)
      ((Sym.ite (.not (.cmp .eq .W64 (.bin .shr .W64 n (.lit 61)) (.lit 0))) (.lit 1) (.lit 0)).eval env)))
        (BitVec.ofNat 64 0) = true
    rw [h1]
    generalize x.eval env = u
    generalize y.eval env = v
    intro h2
    simp only [CmpOp.apply, BinOp.apply, beq_iff_eq] at h2
    have h3 := congrArg (fun z : BitVec 8 ↦ z.getLsbD 0) h2
    have h4 : low .W8 (v.replaceLow (low .W8 1#64)) = low .W8 1#64 := setWidth_replaceLow v _
    rw [h4] at h3
    simp [low, ext, Width.bits] at h3
  · have h1 : (n.eval env) >>> 61 = 0#64 := by
      have h2 := of_decide_eq_true (eq64.symm.trans hc)
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h2
      exact h2
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h2
    exact (Nat.div_eq_zero_iff_lt (by decide)).mp h2

/-- Eight times a number of words. -/
theorem mul8 (h : (a.eval env).toNat < 2 ^ 61) :
    ((Sym.bin .mul .W64 a (.lit 8)).eval env).toNat = 8 * (a.eval env).toNat := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_mul, show (BitVec.ofNat 64 8).toNat = 8 from rfl, Nat.mod_eq_of_lt, Nat.mul_comm]
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide)

/-- The greater of two, as `cmova` and `cmovb` compute it. -/
theorem le_max (h : ((SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env) = false) :
    (a.eval env).toNat ≤ (b.eval env).toNat := by
  rw [SBool.eval, SBool.eval, SBool.eval, ult64, eq64] at h
  refine Classical.byContradiction fun hc ↦ ?_
  rw [decide_eq_false (by omega), decide_eq_false fun he ↦ hc (Nat.le_of_eq (congrArg BitVec.toNat he))] at h
  exact absurd h (by decide)

/-- The smaller of two values, as `cmovb` computes it, is at most the first. -/
theorem min_le : ((Sym.ite (.cmp .ult .W64 a b) a b).eval env).toNat ≤ (a.eval env).toNat := by
  cases h : (SBool.cmp .ult .W64 a b).eval env
  · rw [Sym.eval, h]
    exact le64 h
  · rw [Sym.eval, h]
    exact Nat.le_refl _

/-- `b < a`, as `cmova` after `cmp` tests it. -/
theorem max_lt (h : ((SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env) = true) :
    (b.eval env).toNat < (a.eval env).toNat := by
  rw [SBool.eval, Bool.and_eq_true] at h
  have h1 := le64 (not_true h.1)
  have h2 := of_decide_eq_false (eq64.symm.trans (not_true h.2))
  exact Nat.lt_of_le_of_ne h1 fun h3 ↦ h2 (BitVec.eq_of_toNat_eq h3.symm)

theorem ite_true (h : c.eval env = true) : (Sym.ite c a b).eval env = a.eval env := by
  rw [Sym.eval, h]
  rfl

theorem ite_false (h : c.eval env = false) : (Sym.ite c a b).eval env = b.eval env := by
  rw [Sym.eval, h]
  rfl

/-- The greater of two values. -/
theorem max2 : (a.eval env).toNat ≤ ((Sym.ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) a
      b).eval env).toNat ∧
    (b.eval env).toNat ≤ ((Sym.ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) a b).eval
      env).toNat := by
  cases h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env
  · rw [ite_false h]
    exact ⟨le_max h, Nat.le_refl _⟩
  · rw [ite_true h]
    rw [SBool.eval, Bool.and_eq_true] at h
    exact ⟨Nat.le_refl _, le64 (not_true h.1)⟩

/-- A value, or `4` if that is greater. -/
theorem max4 : (a.eval env).toNat ≤ ((Sym.ite (.not (.cmp .ult .W64 a (.lit 5))) a (.lit 4)).eval env).toNat ∧
    0 < ((Sym.ite (.not (.cmp .ult .W64 a (.lit 5))) a (.lit 4)).eval env).toNat := by
  have h5 : ((Sym.lit 5).eval env).toNat = 5 := rfl
  have h4 : ((Sym.lit 4).eval env).toNat = 4 := rfl
  cases h : (SBool.not (.cmp .ult .W64 a (.lit 5))).eval env
  · rw [ite_false h]
    have := lt64 (not_false h)
    omega
  · rw [ite_true h]
    have := le64 (not_true h)
    omega

/-- The rest by 8, on 32 bits. -/
theorem and7 : (Sym.bin .and .W32 (.un .trunc .W32 a) (.lit 7)).eval env =
    BitVec.ofNat 64 ((a.eval env).toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  have h7 : ((BitVec.ofNat 64 7).toNat) % 2 ^ Width.bits .W32 = 2 ^ 3 - 1 := by decide
  simp only [Sym.eval, BinOp.apply, UnOp.apply]
  rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low, toNat_ext, toNat_low, h7, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (a.eval env).toNat % 8) (b := 2 ^ 64)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
  simp only [Width.bits]
  omega

end

theorem sum64 (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat + y.toNat) = x + y := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- **Rounding down**: a value and the constant whose bits are those from `c` on. -/
theorem and_high {c N : Nat} (hN : ∀ i < 64, (BitVec.ofNat 64 N).getLsbD i = decide (c ≤ i)) (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 N).toNat = x.toNat / 2 ^ c * 2 ^ c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    BitVec.testBit_toNat, BitVec.getLsbD_and]
  by_cases hc : c ≤ i
  · rw [show c + (i - c) = i by omega, BitVec.testBit_toNat]
    by_cases hi : i < 64
    · rw [hN i hi]
      simp [hc]
    · rw [BitVec.getLsbD_of_ge x i (by omega)]
      simp
  · by_cases hi : i < 64
    · rw [hN i hi]
      simp [hc]
    · rw [BitVec.getLsbD_of_ge x i (by omega)]
      simp [hc]

end

end ProverAsm.Runtime.Topo.HashSet
