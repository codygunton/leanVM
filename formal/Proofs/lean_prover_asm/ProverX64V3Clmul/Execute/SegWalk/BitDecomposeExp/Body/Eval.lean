module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body.Setup
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Eval

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), the loop: the code's values

The bit `(n >> j) & 1` of the `u128` `n` in its two lanes (`bitE_eval`: `shrx` of each lane by
`j`, `testb $64` picking the high lane, `andl $1`), its word's lanes (`bitOf_lanes`). The cell
and `ensure`'s `used` are `BitDecompose.Body`'s (`cell_eval`, `usedT_eval`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body (bit_eval)
open ProverAsm.Model.Execute (wordOf)

public section

/-- **The bit's word**: its first lane the bit, the others zero. -/
theorem bitOf_lanes (n j : Nat) : (wordOf (n >>> j &&& 1 : Nat)).c0.lane.toNat = n >>> j &&& 1 ∧
    (wordOf (n >>> j &&& 1 : Nat)).c1.lane.toNat = 0 ∧ (wordOf (n >>> j &&& 1 : Nat)).c2.lane.toNat = 0 := by
  refine ⟨?_, rfl, rfl⟩
  show (UInt64.ofNat (n >>> j &&& 1)).toNat = n >>> j &&& 1
  rw [UInt64.toNat_ofNat']
  have : n >>> j &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

/-- `testb $64` of `j < 128`: `j & 64` is zero just below `64`. -/
theorem and64 : ∀ j < 128, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 j)
    (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) = decide (j < 64) := by decide +kernel

variable [Kraken.Labels] {env : Env}

/-- **Bit `j` of the `u128` `n`**, `j < 128`, from its lanes `n mod 2^64` (ghost 53) and
`n / 2^64` (ghost 54). -/
theorem bitE_eval {n j : Nat} (h50 : env.vars 50 = BitVec.ofNat 64 j)
    (h53 : env.vars 53 = BitVec.ofNat 64 n) (h54 : env.vars 54 = BitVec.ofNat 64 (n / 2 ^ 64))
    (hn : n < 2 ^ 128) (hj : j < 128) :
    (Sym.bin .and .W32
      (.ite (SBool.cmp .eq .W8 (.bin .and .W8 (.var 50) (.lit 64)) (.lit 0)).not
        (.bin .shr .W64 (.var 54) (.var 50)) (.bin .shr .W64 (.var 53) (.var 50)))
      (.lit 1)).eval env = BitVec.ofNat 64 (n >>> j &&& 1) := by
  have hhi : n / 2 ^ 64 < 2 ^ 64 := by omega
  -- `j & 64` tests `64 ≤ j`.
  have h64 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 50) (.lit 64)) (.lit 0)).eval env =
      decide (j < 64) := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 50) (BitVec.ofNat 64 64))
      (BitVec.ofNat 64 0) = _
    rw [h50]
    exact and64 j hj
  have hC : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 50) (.lit 64)) (.lit 0)).not.eval env =
      !decide (j < 64) := by
    show (!_) = _
    rw [h64]
  have hite : ∀ (A B : Sym), (Sym.bin .and .W32 (.ite (SBool.cmp .eq .W8
      (.bin .and .W8 (.var 50) (.lit 64)) (.lit 0)).not A B) (.lit 1)).eval env =
      (Sym.bin .and .W32 (if j < 64 then B else A) (.lit 1)).eval env := fun A B ↦ by
    have e : (Sym.ite (SBool.cmp .eq .W8 (.bin .and .W8 (.var 50) (.lit 64)) (.lit 0)).not
        A B).eval env = (if j < 64 then B else A).eval env := by
      rw [Sym.eval, hC]
      by_cases h : j < 64
      · simp [h]
      · simp [h]
    rw [Sym.eval, e, ← Sym.eval]
  rw [hite]
  have hlt2 : n >>> j &&& 1 = n / 2 ^ j % 2 := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  by_cases hj64 : j < 64
  · simp only [hj64, ↓reduceIte]
    rw [bit_eval h50 (show (Sym.var 53).eval env = BitVec.ofNat 64 n from h53),
      hlt2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64, Nat.shiftRight_eq_div_pow]
    congr 1
    -- Bit `j < 64` of `n mod 2^64` is bit `j` of `n`.
    rw [show (2 : Nat) ^ 64 = 2 ^ j * 2 ^ (64 - j) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero (by
        rw [Nat.pow_mod]; simp [show 64 - j ≠ 0 by omega]))]
  · simp only [hj64, ↓reduceIte]
    rw [bit_eval h50 (show (Sym.var 54).eval env = BitVec.ofNat 64 (n / 2 ^ 64) from h54),
      hlt2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 + j % 64 = j by omega]

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body
