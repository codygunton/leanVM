module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Arith
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# `walk::<Segment>`'s `AllocFrames` handler (x86-64): the size's arithmetic

At the copy's join the code forms `size · e + tail` in 32 bits (`movl %ebx, %eax; mull %ebp`,
`addl 24(%rsp), %r12d`) and leaves for `OutOfMemory` on the product's overflow (`seto`) or the
sum's carry (`setb`), `orb`, `jne`:

- `mul32_eval`, `mulC_eval`, `addC_eval`: the product's low word, its overflow, the sum's carry;
- `joinC_eval`: the test is `OutOfMemory`'s condition,
  `¬ (size · e < 2^32 ∧ size · e + tail < 2^32)`;
- `size_eval`: below it, R12D is `size · e + tail`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (low8_merge low8_ite u32v_eval)

@[expose] public section

/-- The product `size · e` as the code forms it (`mull`'s low word). -/
abbrev mulS : Sym := .bin .mul .W32 (.un .trunc .W32 (.var 61)) (.var 65)

/-- The size `tail + size · e` as the code forms it. -/
abbrev sizeS : Sym := .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 63)) mulS

/-- `OutOfMemory`'s test at the join: the sum's carry or the product's overflow. -/
abbrev joinC : SBool :=
  (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx)
      (.ite (SBool.cmp .addC .W32 (.un (.bytes 0 4) .W64 (.var 63)) mulS) (.lit 1) (.lit 0)))
    (.bin .merge .W8 mulS (.ite (SBool.cmp .mulC .W32 (.un .trunc .W32 (.var 61)) (.var 65))
      (.lit 1) (.lit 0)))) (.lit 0)).not

end

public section

variable [Kraken.Labels] {env : Env} {size e tail : Nat}

omit [Kraken.Labels] in
theorem low32_ofNat {x : Nat} (hx : x < 2 ^ 64) :
    (low .W32 (BitVec.ofNat 64 x)).toNat = x % 2 ^ 32 := by
  simp only [low, Width.bits, BitVec.toNat_setWidth, toNat_ofNat_lt hx]

/-- **The product's low word.** -/
theorem mul32_eval (h61 : env.vars 61 = BitVec.ofNat 64 size)
    (h65 : env.vars 65 = BitVec.ofNat 64 e)
    (hs : size < 2 ^ 32) (he : e < 2 ^ 32) :
    mulS.eval env = BitVec.ofNat 64 (size * e % 2 ^ 32) := by
  have ht := PutKit.trunc_eval (e := .var 61) (env := env) h61 hs
  show BinOp.apply .mul .W32 ((Sym.un .trunc .W32 (.var 61)).eval env) (env.vars 65) = _
  rw [ht, h65]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, BitVec.toNat_setWidth, BitVec.toNat_mul,
    low32_ofNat (show size < 2 ^ 64 by omega), low32_ofNat (show e < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt he, BitVec.toNat_ofNat, Width.bits]

/-- **The product's overflow** (`mull`'s `OF`). -/
theorem mulC_eval (h61 : env.vars 61 = BitVec.ofNat 64 size)
    (h65 : env.vars 65 = BitVec.ofNat 64 e)
    (hs : size < 2 ^ 32) (he : e < 2 ^ 32) :
    (SBool.cmp .mulC .W32 (.un .trunc .W32 (.var 61)) (.var 65)).eval env =
      decide (2 ^ 32 ≤ size * e) := by
  have ht := PutKit.trunc_eval (e := .var 61) (env := env) h61 hs
  show CmpOp.apply .mulC .W32 ((Sym.un .trunc .W32 (.var 61)).eval env) (env.vars 65) = _
  rw [ht, h65, Bool.eq_iff_iff]
  simp only [CmpOp.apply, BitVec.unsigned, BitVec.toNat_mul,
    low32_ofNat (show size < 2 ^ 64 by omega),
    low32_ofNat (show e < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt he, Width.bits,
    ← Nat.cast_mul, bne_iff_ne, ne_eq, Nat.cast_inj, decide_eq_true_eq]
  generalize size * e = p
  omega

/-- **The sum's carry** (`addl`'s `CF`), the product's low word `m`. -/
theorem addC_eval (h63 : env.vars 63 = BitVec.ofNat 64 tail) (ht : tail < 2 ^ 32) {m : Nat}
    (hm : mulS.eval env = BitVec.ofNat 64 m) (hm32 : m < 2 ^ 32) :
    (SBool.cmp .addC .W32 (.un (.bytes 0 4) .W64 (.var 63)) mulS).eval env =
      decide (2 ^ 32 ≤ tail + m) := by
  show CmpOp.apply .addC .W32 ((Sym.un (.bytes 0 4) .W64 (.var 63)).eval env) (mulS.eval env) = _
  rw [u32v_eval h63 ht, hm, Bool.eq_iff_iff]
  simp only [CmpOp.apply, BitVec.unsigned, BitVec.toNat_add,
    low32_ofNat (show tail < 2 ^ 64 by omega), low32_ofNat (show m < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hm32, Width.bits,
    ← Nat.cast_add, bne_iff_ne, ne_eq, Nat.cast_inj, decide_eq_true_eq]
  omega

/-- **`SETcc; SETcc; OR` tested against zero**: zero exactly when neither is set. -/
theorem flagOr_eval (R X : Sym) (A B : SBool) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 R (.ite A (.lit 1) (.lit 0)))
      (.bin .merge .W8 X (.ite B (.lit 1) (.lit 0)))) (.lit 0)).eval env =
      !(A.eval env || B.eval env) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 (R.eval env)
      (if A.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (X.eval env)
      (if B.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
    (BitVec.ofNat 64 0) = _
  have hm : ∀ x y : BitVec 64, BinOp.apply .or .W8 x y = ext .W8 (low .W8 x ||| low .W8 y) :=
    fun _ _ ↦ rfl
  rw [hm, low8_merge, low8_merge, low8_ite, low8_ite]
  cases A.eval env <;> cases B.eval env <;> decide

/-- **`OutOfMemory`'s test at the join**: past 32 bits, the product or the sum. -/
theorem joinC_eval (h61 : env.vars 61 = BitVec.ofNat 64 size)
    (h65 : env.vars 65 = BitVec.ofNat 64 e)
    (h63 : env.vars 63 = BitVec.ofNat 64 tail) (hs : size < 2 ^ 32) (he : e < 2 ^ 32)
    (ht : tail < 2 ^ 32) :
    joinC.eval env = !decide (size * e < 2 ^ 32 ∧ size * e + tail < 2 ^ 32) := by
  have hm := mul32_eval h61 h65 hs he
  have hC := addC_eval h63 ht hm (Nat.mod_lt _ (by decide))
  have hO := mulC_eval h61 h65 hs he
  show (!(SBool.eval _ _)) = _
  rw [flagOr_eval, hC, hO, Bool.not_not, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  generalize size * e = p
  omega

/-- **R12D at the allocation path**: `size · e + tail`, below `2^32`. -/
theorem size_eval (h61 : env.vars 61 = BitVec.ofNat 64 size)
    (h65 : env.vars 65 = BitVec.ofNat 64 e)
    (h63 : env.vars 63 = BitVec.ofNat 64 tail) (hs : size < 2 ^ 32) (he : e < 2 ^ 32)
    (ht : tail < 2 ^ 32) (h1 : size * e < 2 ^ 32) (h2 : size * e + tail < 2 ^ 32) :
    ((sizeS.eval env).setWidth 32).toNat = size * e + tail := by
  have hm := mul32_eval h61 h65 hs he
  rw [Nat.mod_eq_of_lt h1] at hm
  show ((BinOp.apply .add .W32 ((Sym.un (.bytes 0 4) .W64 (.var 63)).eval env)
    (mulS.eval env)).setWidth 32).toNat = _
  rw [u32v_eval h63 ht, hm]
  simp only [BinOp.apply, ext, BitVec.toNat_setWidth, BitVec.toNat_add,
    low32_ofNat (show tail < 2 ^ 64 by omega), low32_ofNat (show size * e < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt h1, Width.bits]
  rw [Nat.mod_eq_of_lt (show tail + size * e < 2 ^ 32 by omega)]
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.AllocFrames
