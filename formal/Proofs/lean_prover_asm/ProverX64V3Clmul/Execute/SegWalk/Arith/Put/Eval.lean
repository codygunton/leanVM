module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Arith

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the code's values

The values the walks compute from the ghosts, as numbers: `c + 1` (`add1_eval`), `ensure`'s new
`used` (`usedSym_eval`), the page's index and the cell's offset in its page (`pageIdx_eval`,
`cellOff_eval`), the page table's bound (`pageLt_eval`), and the own test's conditions
(`below_eval`, `atLeast_eval`, `inRange_eval`, `outFlag_low`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat)

@[expose] public section

/-- `c + 1` (`leaq 1(%rcx), %rbx`). -/
abbrev ac1' : Sym := .bin .add .W64 (.var 33) (.lit 1)

/-- `ensure`'s new `used`: `cmova` of `c + 1` over `used` (ghost 44). -/
def usedSym : Sym :=
  .ite ((SBool.cmp .ult .W64 ac1' (.var 44)).not.and (SBool.cmp .eq .W64 ac1' (.var 44)).not)
    ac1' (.var 44)

/-- A `u32` ghost as the code reads it. -/
abbrev u32v (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var j)

end

public section

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- **A 64-bit equality** of two numbers. -/
theorem eq64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun h ↦ hxy (by
      have := congrArg BitVec.toNat h
      rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this)
    simp [hne, hxy]

/-- **`c + 1`.** -/
theorem add1_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c + 1 < 2 ^ 64) :
    ac1'.eval env = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add, h]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide), toNat_ofNat_lt hc,
    Nat.mod_eq_of_lt hc]

/-- **`ensure`'s new `used`**: `max used (c + 1)`. -/
theorem usedSym_eval {c u : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h44 : env.vars 44 = BitVec.ofNat 64 u) (hc : c + 1 < 2 ^ 64) (hu : u < 2 ^ 64) :
    usedSym.eval env = BitVec.ofNat 64 (max u (c + 1)) := by
  show (if ((CmpOp.apply .ult .W64 (ac1'.eval env) (env.vars 44)) = false &&
      (CmpOp.apply .eq .W64 (ac1'.eval env) (env.vars 44)) = false) then ac1'.eval env
    else env.vars 44) = _
  rw [add1_eval h33 hc, h44, ult_ofNat hc hu, eq64 hc hu]
  by_cases h1 : c + 1 < u
  · simp [h1, Nat.max_eq_left (Nat.le_of_lt h1)]
  · by_cases h2 : c + 1 = u
    · simp [h2]
    · simp [h1, h2, Nat.max_eq_right (by omega : u ≤ c + 1)]

/-- **The page's index** `c >> 16` (`shrl $16, %ecx`), `c` a `u32`. -/
theorem pageIdx_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (Sym.bin .shr .W32 (.var 33) (.lit 16)).eval env = BitVec.ofNat 64 (c / 65536) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 (env.vars 33) (BitVec.ofNat 64 16)).toNat = _
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := rfl
  simp only [BinOp.apply, h16, low, ext, Width.bits, BitVec.toNat_setWidth, h]
  have hu : ∀ x : BitVec 32, (x.ushiftRight 16).toNat = x.toNat / 65536 := fun x ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hc,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The page table's bound**: `c >> 16 < n`. -/
theorem pageLt_eval {c n : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h46 : env.vars 46 = BitVec.ofNat 64 n) (hc : c < 2 ^ 32) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.var 33) (.lit 16)) (.var 46)).eval env =
      decide (c / 65536 < n) := by
  show CmpOp.apply .ult .W64 (Sym.eval env (.bin .shr .W32 (.var 33) (.lit 16))) (env.vars 46) = _
  rw [pageIdx_eval h33 hc, h46, ult_ofNat (by omega) hn]

/-- **The cell's offset in its page** `32 · (c mod 2^16)` (`movzwl`, `shll $5`). -/
theorem cellOff_eval {c : Nat} (h : env.vars 33 = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) :
    (Sym.bin .shl .W32 (.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 (.var 33))) (.lit 5)).eval env =
      BitVec.ofNat 64 (32 * (c % 65536)) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 c) 0 2 = BitVec.ofNat 64 (c % 65536) := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt hc, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have h5 : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := rfl
  have hm := Nat.mod_lt c (show 0 < 65536 by decide)
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (Sym.bytesOf (env.vars 33) 0 2))
    (BitVec.ofNat 64 5)).toNat = _
  rw [h, hb]
  simp only [BinOp.apply, UnOp.apply, h5, low, ext, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, Nat.shiftLeft_eq]
  rw [toNat_ofNat_lt (show 32 * (c % 65536) < 2 ^ 64 by omega),
    toNat_ofNat_lt (show c % 65536 < 2 ^ 64 by omega)]
  omega

/-- **`c < o`** as the code tests it: `cmpl %esi, o; ja` (`o > c`, not below and not equal). -/
theorem below_eval {c o : Nat} {j : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (hj : env.vars j = BitVec.ofNat 64 o) (hc : c < 2 ^ 32) (ho : o < 2 ^ 32) :
    ((SBool.cmp .ult .W32 (u32v j) (.var 33)).not.and (SBool.cmp .eq .W32 (u32v j) (.var 33)).not).eval
      env = decide (c < o) := by
  show (!(CmpOp.apply .ult .W32 ((u32v j).eval env) (env.vars 33)) &&
    !(CmpOp.apply .eq .W32 ((u32v j).eval env) (env.vars 33))) = _
  rw [u32v_eval hj ho, h33, ult32 ho hc, eq32 ho hc]
  by_cases h1 : o < c
  · simp [h1, show ¬ c < o by omega]
  · by_cases h2 : o = c
    · simp [h2]
    · simp [h1, h2, show c < o by omega]

/-- **`o ≤ c`** as the code tests it: `cmpl o, %esi; jae`. -/
theorem atLeast_eval {c o : Nat} {j : Nat} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (hj : env.vars j = BitVec.ofNat 64 o) (hc : c < 2 ^ 32) (ho : o < 2 ^ 32) :
    (SBool.cmp .ult .W32 (.var 33) (u32v j)).not.eval env = decide (o ≤ c) := by
  show (!(CmpOp.apply .ult .W32 (env.vars 33) ((u32v j).eval env))) = _
  rw [u32v_eval hj ho, h33, ult32 hc ho]
  by_cases h : c < o
  · simp [h, show ¬ o ≤ c by omega]
  · simp [h, show o ≤ c by omega]

/-- **`c` in `[lo, hi)`** as the code tests it (`setbe`, `setb`, `testb`): the test is zero
exactly when `c` is not. -/
theorem inRange_eval {c lo hi : Nat} (R X : Sym) (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h42 : env.vars 42 = BitVec.ofNat 64 lo) (h43 : env.vars 43 = BitVec.ofNat 64 hi)
    (hc : c < 2 ^ 32) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42)
      (.var 33)).or (SBool.cmp .eq .W32 (u32v 42) (.var 33))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 X (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)) (.lit 1) (.lit 0))))
      (.lit 0)).eval env = !(decide (lo ≤ c) && decide (c < hi)) := by
  rw [flagAnd_eval]
  show (!((CmpOp.apply .ult .W32 ((u32v 42).eval env) (env.vars 33) ||
    CmpOp.apply .eq .W32 ((u32v 42).eval env) (env.vars 33)) &&
    CmpOp.apply .ult .W32 (env.vars 33) ((u32v 43).eval env))) = _
  rw [u32v_eval h42 hlo, u32v_eval h43 hhi, h33, ult32 hlo hc, eq32 hlo hc, ult32 hc hhi]
  by_cases h1 : lo < c
  · simp [h1, show lo ≤ c by omega]
  · by_cases h2 : lo = c
    · simp [h2]
    · simp [h1, h2, show ¬ lo ≤ c by omega]

/-- **The not-own flag** `seta; orb` of the second range: set exactly when `c` is not in it. -/
theorem outFlag_low {c lo hi : Nat} (R X : Sym) (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h42 : env.vars 42 = BitVec.ofNat 64 lo) (h43 : env.vars 43 = BitVec.ofNat 64 hi)
    (hc : c < 2 ^ 32) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    low .W8 ((Sym.bin .merge .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42)
      (.var 33)).not.and (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
      (.bin .or .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
        (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
        (.bin .merge .W8 X (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)).not (.lit 1)
          (.lit 0))))).eval env) =
      if decide (lo ≤ c) && decide (c < hi) then 0#8 else 1#8 := by
  rw [flagOr_low, below_eval h33 h42 hc hlo, atLeast_eval h33 h43 hc hhi]
  by_cases h1 : lo ≤ c <;> by_cases h2 : c < hi <;>
    simp [h1, h2, show ¬ (c < lo) ↔ lo ≤ c from Nat.not_lt, Nat.not_le.2]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
