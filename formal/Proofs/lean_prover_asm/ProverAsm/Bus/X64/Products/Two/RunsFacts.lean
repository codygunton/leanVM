module

public import ProverAsm.Bus.X64.Products.Two.RunsCuts
public import ProverAsm.Model.Gkr.Vertical.Base
import all ProverAsm.Bus.X64.Products.Two.RunsCuts
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Children.Point
import all ProverAsm.Bus.X64.Products.Children.Point
import ProverAsm.Heavy

/-!
# A step of two levels: what the loops over the runs of ones compute

- `up`, `coarsen_append`: a run at the step's level, and the kept ones.
- `lo_eval`, `hi_eval`, `skip_eval`, `shift_eval`, `cap_eval`: the code's terms as numbers.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Begin (add64 sub64 ofNat_word eq64 ult64)
open ProverAsm.Bus.X64.Products.Round (shl_apply shr_apply sub_apply)
open ProverAsm.Bus.X64.Products.Children (and_self64)

public section

/-- **A run `n` levels up**: its first bound divided and rounded up, its second rounded down. -/
@[expose] def up (n : Nat) (r : Nat × Nat) : Nat × Nat := ((r.1 + 2 ^ n - 1) / 2 ^ n, r.2 / 2 ^ n)

/-- One run more. -/
theorem coarsen_append (xs : List (Nat × Nat)) (r : Nat × Nat) (n : Nat) : coarsen (xs ++ [r]) n = coarsen xs n ++ if (up n r).1 < (up n r).2 then [up n r] else [] := by
  unfold coarsen up
  rw [List.map_append, List.filter_append]
  congr 1
  rw [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
  simp only [decide_eq_true_eq]

theorem coarsen_length (xs : List (Nat × Nat)) (n : Nat) : (coarsen xs n).length ≤ xs.length := by
  unfold coarsen
  exact (List.length_filter_le _ _).trans (List.length_map _).le

/-- The mask of the shift `n`, as the code has it. -/
@[expose] def maskOf (n : Nat) : BitVec 64 := BitVec.ofNat 64 18446744073709551615 <<< n

variable [Kraken.Labels] {env : Env} {n : Nat}

/-- **The shift.** -/
theorem shift_eval (hn : n ≤ 62) (he : n % 2 = 0) (h : env.vars 20 = BitVec.ofNat 64 n) : shiftS.eval env = BitVec.ofNat 64 n ∧ maskS.eval env = maskOf n := by
  have e : shiftS.eval env = BitVec.ofNat 64 n := by
    show BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (env.vars 20)) (BitVec.ofNat 64 62) = _
    rw [h]
    exact (by decide +kernel : ∀ n ≤ 62, n % 2 = 0 → BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 62) = BitVec.ofNat 64 n) n hn he
  refine ⟨e, ?_⟩
  show BinOp.shl.apply .W64 (BitVec.ofNat 64 18446744073709551615) (shiftS.eval env) = _
  rw [e, shl_apply _ (by omega)]
  rfl

omit [Kraken.Labels] in
/-- The low `n` bits. -/
theorem low_bits {x : Nat} (hn : n < 64) : BinOp.and.apply .W64 (UnOp.not.apply .W64 (maskOf n)) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 2 ^ n) := by
  have e : BinOp.and.apply .W64 (UnOp.not.apply .W64 (maskOf n)) (BitVec.ofNat 64 x) = ~~~(maskOf n) &&& BitVec.ofNat 64 x := by
    show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 64 (~~~BitVec.setWidth 64 (maskOf n))) &&& BitVec.setWidth 64 (BitVec.ofNat 64 x)) = _
    simp only [BitVec.setWidth_eq]
  rw [e, maskOf, show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide]
  refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  by_cases h : i < n
  · simp [h, hi]
  · simp [h, hi, show i - n < 64 by omega]

/-- **A run's bounds at the step's level.** -/
theorem lo_eval {a : Nat} (ha : a < 2 ^ 63) (hn : n ≤ 62) (h21 : env.vars 21 = BitVec.ofNat 64 n) (h22 : env.vars 22 = maskOf n) (h23 : env.vars 23 = BitVec.ofNat 64 a) : loS.eval env = BitVec.ofNat 64 ((a + 2 ^ n - 1) / 2 ^ n) := by
  show BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (BinOp.shr.apply .W64 (env.vars 23) (env.vars 21)) (BitVec.ofNat 64 18446744073709551615))
    (if CmpOp.ult.apply .W64 (BinOp.and.apply .W64 (UnOp.not.apply .W64 (env.vars 22)) (env.vars 23)) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  have hp := Nat.two_pow_pos n
  have hp' : 2 ^ n ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hn
  have hm := Nat.mod_lt a hp
  have hq := Nat.div_add_mod a (2 ^ n)
  have hle : a / 2 ^ n ≤ a := Nat.div_le_self _ _
  have e1 : BinOp.shr.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (a / 2 ^ n) := by
    rw [shr_apply _ (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, ofNat_word (by omega), ofNat_word (by omega), Nat.shiftRight_eq_div_pow]
  have e2 : BinOp.sub.apply .W64 (BitVec.ofNat 64 (a / 2 ^ n)) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (a / 2 ^ n + 1) := by
    rw [sub_apply, show BitVec.ofNat 64 18446744073709551615 = -(1#64) by decide, BitVec.sub_neg, BitVec.ofNat_add]
  rw [h21, h22, h23, e1, e2, low_bits (by omega), ult64, ofNat_word (by omega), show (BitVec.ofNat 64 1).toNat = 1 from rfl]
  have hd : (a + 2 ^ n - 1) / 2 ^ n = a / 2 ^ n + if a % 2 ^ n < 1 then 0 else 1 := by
    split
    · refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [Nat.add_zero, Nat.mul_comm]; omega
      · rw [Nat.add_zero, Nat.succ_mul, Nat.mul_comm]; omega
    · refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [Nat.succ_mul, Nat.mul_comm]; omega
      · rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm]; omega
  rw [hd]
  by_cases h : a % 2 ^ n < 1
  · rw [ite_eq_left h, decide_eq_true h, ite_eq_left rfl, Begin.sub_ofNat (a := a / 2 ^ n + 1) (b := 1) (Nat.le_add_left _ _), Nat.add_sub_cancel, Nat.add_zero]
  · rw [ite_eq_right h, decide_eq_false h, ite_eq_right Bool.false_ne_true, Begin.sub_ofNat (a := a / 2 ^ n + 1) (b := 0) (Nat.zero_le _), Nat.sub_zero]

@[inherit_doc lo_eval] theorem hi_eval {b : Nat} (hb : b < 2 ^ 63) (hn : n ≤ 62) (h21 : env.vars 21 = BitVec.ofNat 64 n) (h24 : env.vars 24 = BitVec.ofNat 64 b) : hiS.eval env = BitVec.ofNat 64 (b / 2 ^ n) := by
  show BinOp.shr.apply .W64 (env.vars 24) (env.vars 21) = _
  have hle : b / 2 ^ n ≤ b := Nat.div_le_self _ _
  rw [h21, h24, shr_apply _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, ofNat_word (by omega), ofNat_word (by omega), Nat.shiftRight_eq_div_pow]

omit [Kraken.Labels] in
theorem up_lt {r : Nat × Nat} (h1 : r.1 < 2 ^ 62) (h2 : r.2 < 2 ^ 63) (hn : n ≤ 62) : (up n r).1 < 2 ^ 64 ∧ (up n r).2 < 2 ^ 64 := by
  have hp' : 2 ^ n ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hn
  exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩

/-- **Whether the run is empty there.** -/
theorem skip_eval {r : Nat × Nat} (h1 : r.1 < 2 ^ 62) (h2 : r.2 < 2 ^ 63) (hn : n ≤ 62) (h21 : env.vars 21 = BitVec.ofNat 64 n) (h22 : env.vars 22 = maskOf n) (h23 : env.vars 23 = BitVec.ofNat 64 r.1)
    (h24 : env.vars 24 = BitVec.ofNat 64 r.2) : skipC.eval env = !decide ((up n r).1 < (up n r).2) := by
  show (!CmpOp.ult.apply .W64 (loS.eval env) (hiS.eval env)) = _
  rw [lo_eval (by omega) hn h21 h22 h23, hi_eval h2 hn h21 h24, ult64]
  have := up_lt h1 h2 hn
  unfold up at this ⊢
  rw [ofNat_word this.1, ofNat_word this.2]

/-- Whether a word is zero. -/
theorem zero_eval {x : Sym} : (zeroC x).eval env = decide (x.eval env = 0) := by
  show CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (x.eval env) (x.eval env)) (BitVec.ofNat 64 0) = _
  rw [and_self64]
  exact eq64 rfl

/-- **The new capacity** of a full `Vec` of `c` runs, and that it is not too great. -/
theorem cap_eval {c : Nat} (h4 : 0 < c) (hc : c ≤ 2 ^ 57) (h28 : env.vars 28 = BitVec.ofNat 64 c) (h13 : env.regs .r13 = BitVec.ofNat 64 (2 ^ 59)) :
    capS.eval env = BitVec.ofNat 64 (if 2 * c < 5 then 4 else 2 * c) ∧ tooC.eval env = false := by
  have e1 : twiceS.eval env = BitVec.ofNat 64 (2 * c) := by
    show (if (zeroC (.var 28)).eval env then BitVec.ofNat 64 1 else BinOp.add.apply .W64 (env.vars 28) (env.vars 28)) = _
    rw [zero_eval, show (Sym.var 28).eval env = BitVec.ofNat 64 c from h28, decide_eq_false (fun h ↦ by have := congrArg BitVec.toNat h; rw [ofNat_word (by omega)] at this; exact absurd this (by simp; omega)), ite_eq_right Bool.false_ne_true,
      h28, add64, ← BitVec.ofNat_add, Nat.two_mul]
  have e2 : maxS.eval env = BitVec.ofNat 64 (2 ^ 59 - 1) := by
    show BinOp.add.apply .W64 (env.regs .r13) (BitVec.ofNat 64 18446744073709551615) = _
    rw [h13, add64]
    decide
  constructor
  · show (if !CmpOp.ult.apply .W64 (twiceS.eval env) (BitVec.ofNat 64 5) then twiceS.eval env else BitVec.ofNat 64 4) = _
    rw [e1, ult64, ofNat_word (by omega), show (BitVec.ofNat 64 5).toNat = 5 from rfl]
    by_cases h : 2 * c < 5
    · rw [decide_eq_true h, ite_eq_left h]; rfl
    · rw [decide_eq_false h, ite_eq_right h]; rfl
  · show (!CmpOp.ult.apply .W64 (twiceS.eval env) (maxS.eval env) && !CmpOp.eq.apply .W64 (twiceS.eval env) (maxS.eval env)) = false
    rw [e1, e2, ult64, ofNat_word (by omega), ofNat_word (by omega), decide_eq_true (by omega)]
    rfl

end

end ProverAsm.Bus.X64.Products.Two
