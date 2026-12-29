module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Lemmas
public import ProverAsm.Model.Execute.Machine

/-!
# `WindowsExp`'s window arithmetic (x86-64)

rustc's code for `window(v, start, width, i)` (`execute.rs`), the window's bits read one at a time
from the word's three lanes, the same in `walk::<Mem>`'s and `walk::<Segment>`'s `WindowsExp`
handlers:

- `part`, `part_succ`, `part_lt`, `window_eq_part`: the first `j` bits of a window;
- `wordBit_lt`, `bit_shl_lt`: a bit, shifted;
- the terms of the bits' loop, generic in their operands: `mul32_eval`, `idx_eval` (the bit's index),
  `lane_eval` (its lane, `idx >> 6`), `laneSel_eval` (the lane's word), `bit_eval` (the bit),
  `orShl_eval` (or'ed into the window at `j`), `more_eval` (bits left), `zero_eval` (the window
  `0`).
-/

namespace ProverX64V3Clmul.Execute.WindowArith

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (wordBit window)
open LeanVM.Parameters (E)

@[expose] public section

/-- The first `j` bits of the window from bit `b` of `v`, bit `b + i` at `i`. -/
def part (v : E) (b j : Nat) : Nat :=
  (List.range j).foldl (fun n i ↦ n ||| wordBit v (b + i) <<< i) 0

end

public section

theorem part_succ (v : E) (b j : Nat) :
    part v b (j + 1) = part v b j ||| wordBit v (b + j) <<< j := by
  simp only [part, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem wordBit_lt (v : E) (j : Nat) : wordBit v j < 2 := by
  unfold wordBit; exact Nat.mod_lt _ (by decide)

theorem bit_shl_lt {b : Nat} (j : Nat) (hb : b < 2) : b <<< j < 2 ^ (j + 1) := by
  have h2 : 0 < 2 ^ j := Nat.two_pow_pos j
  rw [Nat.shiftLeft_eq, Nat.pow_succ]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> omega

theorem part_lt (v : E) (b : Nat) : ∀ j, part v b j < 2 ^ j
  | 0 => by simp [part]
  | j + 1 => by
    rw [part_succ]
    exact Nat.or_lt_two_pow
      (Nat.lt_of_lt_of_le (part_lt v b j) (Nat.pow_le_pow_right (by decide) (by omega)))
      (bit_shl_lt j (wordBit_lt v _))

/-- The window is its bits. -/
theorem window_eq_part (v : E) (start width t : Nat) :
    window v start width t = part v (start + t * width) width := rfl

/-- A shift count's mask: `j mod 64`. -/
theorem shiftCount_W64 (j : Nat) : shiftCount .W64 (BitVec.ofNat 64 j) = j % 64 := by
  unfold shiftCount
  rw [show shiftMask .W64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A lane of the word, as a number. -/
theorem toNat_ofNat_lane (x : UInt64) : (BitVec.ofNat 64 x.toNat).toNat = x.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

/-- **Bit `j` of the word**, `j < 192`: bit `j % 64` of lane `j / 64`. -/
theorem wordBit_eq (v : E) {j : Nat} (hj : j < 192) :
    wordBit v j = ([BitVec.ofNat 64 v.c0.lane.toNat, BitVec.ofNat 64 v.c1.lane.toNat,
      BitVec.ofNat 64 v.c2.lane.toNat].getD (j / 64) 0).toNat >>> (j % 64) % 2 := by
  unfold wordBit
  rcases (show j / 64 = 0 ∨ j / 64 = 1 ∨ j / 64 = 2 by omega) with hq | hq | hq <;> rw [hq] <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
    rw [toNat_ofNat_lane]

end

/-! ## The terms -/

public section

variable [Kraken.Labels] {env : Env}

theorem mul32_eval {e1 e2 : Sym} {a b : Nat} (h1 : e1.eval env = BitVec.ofNat 64 a)
    (h2 : e2.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hab : a * b < 2 ^ 32) : (Sym.bin .mul .W32 e1 e2).eval env = BitVec.ofNat 64 (a * b) := by
  show BinOp.apply .mul .W32 (e1.eval env) (e2.eval env) = _
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := by omega
  have hb' : b < 2 ^ 64 := by omega
  have hab' : a * b < 2 ^ 64 := by omega
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hab']

/-- A 32-bit sum below `2^32`. -/
theorem add32_eval {e1 e2 : Sym} {a b : Nat} (h1 : e1.eval env = BitVec.ofNat 64 a)
    (h2 : e2.eval env = BitVec.ofNat 64 b) (hab : a + b < 2 ^ 32) :
    (Sym.bin .add .W32 e1 e2).eval env = BitVec.ofNat 64 (a + b) := by
  show BinOp.apply .add .W32 (e1.eval env) (e2.eval env) = _
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- A `u32` read of a value below `2^32`. -/
theorem u32_eval {e : Sym} {a : Nat} (h : e.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un (.bytes 0 4) .W64 e).eval env = BitVec.ofNat 64 a := by
  show Sym.bytesOf (e.eval env) 0 4 = _
  rw [h]
  unfold Sym.bytesOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, Nat.mod_eq_of_lt (show a < 2 ^ (8 * 4) by omega)]

/-- **`w = 0`** as `testl` tests it, `w` below `2^32`. -/
theorem zero32_eval {e : Sym} {w : Nat} (h : e.eval env = BitVec.ofNat 64 w) (hw : w < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .and .W32 e e) (.lit 0)).eval env = decide (w = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (e.eval env) (e.eval env))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [BinOp.apply, CmpOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_self]
  omega

/-- **The bit's index** `a + b`, below `2^32`. -/
theorem idx_eval {e1 e2 : Sym} {a b : Nat} (h1 : e1.eval env = BitVec.ofNat 64 a)
    (h2 : e2.eval env = BitVec.ofNat 64 b) (hlt : a + b < 2 ^ 32) :
    (Sym.un .trunc .W32 (.bin .add .W64 e1 e2)).eval env = BitVec.ofNat 64 (a + b) := by
  show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (e1.eval env) (e2.eval env)) = _
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The bit's lane**, `idx >> 6`. -/
theorem lane_eval {I : Sym} {x : Nat} (hidx : I.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.bin .shr .W32 I (.lit 6)).eval env = BitVec.ofNat 64 (x / 64) := by
  show BinOp.apply .shr .W32 (I.eval env) (BitVec.ofNat 64 6) = _
  rw [hidx]
  apply BitVec.eq_of_toNat_eq
  have hs : shiftCount .W32 (BitVec.ofNat 64 6) = 6 := by decide
  simp only [BinOp.apply, hs, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **The lane's word**: `A`, `B` or `C` by the lane `q < 3`. -/
theorem laneSel_eval {S A B C : Sym} {q : Nat} (hS : S.eval env = BitVec.ofNat 64 q) (hq : q < 3)
    {x0 x1 x2 : BitVec 64} (h0 : A.eval env = x0) (h1 : B.eval env = x1) (h2 : C.eval env = x2) :
    (Sym.ite (.cmp .eq .W64 S (.lit 0)) A (.ite (.cmp .eq .W64 S (.lit 1)) B C)).eval env =
      [x0, x1, x2].getD q 0 := by
  show (if CmpOp.apply .eq .W64 (S.eval env) (BitVec.ofNat 64 0) then A.eval env
    else if CmpOp.apply .eq .W64 (S.eval env) (BitVec.ofNat 64 1) then B.eval env
    else C.eval env) = _
  rw [hS, h0, h1, h2]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> simp [CmpOp.apply] <;>
    decide

/-- **Bit `x` of the lane `y`.** -/
theorem bit_eval {I L : Sym} {x : Nat} (hidx : I.eval env = BitVec.ofNat 64 x) {y : BitVec 64}
    (hy : L.eval env = y) :
    (Sym.bin .and .W32 (.bin .shr .W64 L I) (.lit 1)).eval env =
      BitVec.ofNat 64 (y.toNat >>> (x % 64) % 2) := by
  apply BitVec.eq_of_toNat_eq
  show ((((((L.eval env).setWidth 64).ushiftRight
    (shiftCount .W64 (I.eval env))).setWidth 64).setWidth 32 &&&
      (BitVec.ofNat 64 1).setWidth 32).setWidth 64).toNat = _
  rw [hy, hidx, shiftCount_W64 x]
  have hy' := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
  rw [Nat.mod_eq_of_lt hy']
  omega

/-- **The window so far with bit `b`** or'ed in at `j < 64`. -/
theorem orShl_eval {A B C : Sym} {p b j : Nat} (hA : A.eval env = BitVec.ofNat 64 p)
    (hB : B.eval env = BitVec.ofNat 64 b) (hC : C.eval env = BitVec.ofNat 64 j)
    (hp : p < 2 ^ 64) (hb2 : b < 2) (hj : j < 64) :
    (Sym.bin .or .W64 A (.bin .shl .W64 B (.un .trunc .W32 C))).eval env =
      BitVec.ofNat 64 (p ||| b <<< j) := by
  have hT : (Sym.un .trunc .W32 C).eval env = BitVec.ofNat 64 j := by
    show UnOp.apply .trunc .W32 (C.eval env) = _
    rw [hC]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  show BinOp.apply .or .W64 (A.eval env)
    (BinOp.apply .shl .W64 (B.eval env) ((Sym.un .trunc .W32 C).eval env)) = _
  rw [hA, hB, hT]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_W64, Nat.mod_eq_of_lt hj]
  have hs : b <<< j < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (bit_shl_lt j hb2) (Nat.pow_le_pow_right (by decide) (by omega))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow hp hs)]

/-- **Bits left**: `j + 1` is not `w`. -/
theorem more_eval {W J : Sym} {w j : Nat} (hW : W.eval env = BitVec.ofNat 64 w)
    (hJ : J.eval env = BitVec.ofNat 64 j) (hw : w < 2 ^ 32) (hj : j + 1 < 2 ^ 32) :
    (SBool.cmp .eq .W32 W (.bin .add .W32 J (.lit 1))).not.eval env = !decide (w = j + 1) := by
  show (!CmpOp.apply .eq .W32 (W.eval env)
    (BinOp.apply .add .W32 (J.eval env) (BitVec.ofNat 64 1))) = _
  rw [hW, hJ]
  congr 1
  have e : BinOp.apply .add .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  rw [e]
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : w = j + 1
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e'
    have := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

/-- **The window is `0`.** -/
theorem zero_eval {A : Sym} {x : Nat} (h : A.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 A A) (.lit 0)).eval env = decide (x = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (A.eval env) (A.eval env))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases h0 : x = 0
  · subst h0; rfl
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    exact h0 this

end

end ProverX64V3Clmul.Execute.WindowArith
