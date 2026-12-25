module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Walks
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the code's tests

The tests `put` makes on `u32`s and their flag bytes (`SETcc`, `OR`, `TEST`):

- `ult32_eval`, `eq32_eval`: a 32-bit comparison of two `u32` ghosts;
- `u32v_eval`: a `u32` ghost as the code reads it (`bytes 0 4`);
- `flagAnd_eval`: `TEST` of two `SETcc` bytes (`setae`/`setb` then `testb %cl, %dl`);
- `flagOr_low`: the low byte of `SETcc; SETcc; OR` (`seta %bpl; orb %al, %bpl`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)

public section

variable [Kraken.Labels] {env : Env}

/-- A `u32` ghost as the code reads it, its low 4 bytes. -/
theorem u32v_eval {j x : Nat} (h : env.vars j = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.un (.bytes 0 4) .W64 (.var j)).eval env = BitVec.ofNat 64 x := by
  show Sym.bytesOf (env.vars j) 0 4 = _
  unfold Sym.bytesOf
  rw [h, toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (show x < 2 ^ (8 * 4) by omega)]

omit [Kraken.Labels] in
/-- **A 32-bit unsigned comparison** of two `u32`s. -/
theorem ult32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth,
    toNat_ofNat_lt (show x < 2 ^ 64 by omega), toNat_ofNat_lt (show y < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

omit [Kraken.Labels] in
/-- **A 32-bit equality** of two `u32`s. -/
theorem eq32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : BitVec.ofNat 32 x ≠ BitVec.ofNat 32 y := fun h ↦ hxy (by
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this)
    simp [hne, hxy]

omit [Kraken.Labels] in
/-- A `SETcc` byte's low byte. -/
theorem low8_ite (b : Bool) :
    low .W8 (if b then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = if b then 1#8 else 0#8 := by
  cases b <;> rfl

omit [Kraken.Labels] in
theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  show (BinOp.apply .merge .W8 x y).setWidth 8 = y.setWidth 8
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply, low, Width.bits, BitVec.replaceLow, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := x.drop 8) (y := y.setWidth 8) (i := i)
  simp only [hi, ite_true, BitVec.getLsbD_setWidth, decide_true, Bool.true_and] at h
  simp only [show i < 64 by omega, decide_true, Bool.true_and]
  exact h

/-- **`TEST` of two `SETcc` bytes**: zero exactly when not both are set. -/
theorem flagAnd_eval (R X : Sym) (A B : SBool) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 R (.ite A (.lit 1) (.lit 0)))
      (.bin .merge .W8 X (.ite B (.lit 1) (.lit 0)))) (.lit 0)).eval env =
      !(A.eval env && B.eval env) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8
    (BinOp.apply .merge .W8 (R.eval env) (if A.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (X.eval env) (if B.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
    (BitVec.ofNat 64 0) = _
  have hm : ∀ x y : BitVec 64, BinOp.apply .and .W8 x y = ext .W8 (low .W8 x &&& low .W8 y) :=
    fun _ _ ↦ rfl
  rw [hm, low8_merge, low8_merge, low8_ite, low8_ite]
  cases A.eval env <;> cases B.eval env <;> decide

/-- **`SETcc; SETcc; OR`'s low byte**: set exactly when either is. -/
theorem flagOr_low (R X : Sym) (A B : SBool) :
    low .W8 ((Sym.bin .merge .W8 (.bin .merge .W8 R (.ite A (.lit 1) (.lit 0)))
      (.bin .or .W8 (.bin .merge .W8 R (.ite A (.lit 1) (.lit 0)))
        (.bin .merge .W8 X (.ite B (.lit 1) (.lit 0))))).eval env) =
      if A.eval env || B.eval env then 1#8 else 0#8 := by
  show low .W8 (BinOp.apply .merge .W8 _ (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 (R.eval env) (if A.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (X.eval env) (if B.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))) = _
  have hm : ∀ x y : BitVec 64, BinOp.apply .or .W8 x y = ext .W8 (low .W8 x ||| low .W8 y) :=
    fun _ _ ↦ rfl
  rw [low8_merge, hm, low8_merge, low8_merge, low8_ite, low8_ite]
  cases A.eval env <;> cases B.eval env <;> decide

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
