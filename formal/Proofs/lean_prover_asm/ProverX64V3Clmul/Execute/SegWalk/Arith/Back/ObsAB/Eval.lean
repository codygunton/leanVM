module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
public import ProverX64V3Clmul.Execute.SegRun.Repr

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the observes' values

The values and tests the observes' walks compute from the ghosts, as numbers. A cell is a `u32`:
the low half of a register ghost (R12, RBP), or a frame word's.

- `trunc32_eval`, `hiS_eval`, `offS_eval`: the cell, its page, its offset in its page;
- `pageLt_eval`: the page table's bound;
- `ult32v`, `eq32v`, `below32`, `atLeast32`: a cell against a range's end (`cmpl`);
- `low8_merge`, `low8_ite`, `blS_low`: the flag bytes (`SETcc`, `OR`);
- `stS_eval`: a cell's state's byte.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt ult_ofNat)

@[expose] public section

/-- A ghost's low `u32` is `c`. -/
def Lo32 (v : BitVec 64) (c : Nat) : Prop := (v.setWidth 32).toNat = c

theorem Lo32.lt {v : BitVec 64} {c : Nat} (h : Lo32 v c) : c < 2 ^ 32 := h ▸ (v.setWidth 32).isLt

theorem Lo32.ofNat {c : Nat} (hc : c < 2 ^ 32) : Lo32 (BitVec.ofNat 64 c) c := by
  unfold Lo32; rw [BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]; omega

/-- **A 32-bit unsigned comparison**, the left side a ghost's low `u32`. -/
theorem ult32v {v : BitVec 64} {x y : Nat} (hx : Lo32 v x) (hy : y < 2 ^ 32) :
    CmpOp.apply .ult .W32 v (BitVec.ofNat 64 y) = decide (x < y) := by
  have := hx.lt
  unfold Lo32 at hx
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, hx, BitVec.toNat_setWidth,
    toNat_ofNat_lt (show y < 2 ^ 64 by omega), Nat.mod_eq_of_lt hy]

/-- **A 32-bit unsigned comparison**, the right side a ghost's low `u32`. -/
theorem ult32v' {v : BitVec 64} {x y : Nat} (hx : Lo32 v x) (hy : y < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 y) v = decide (y < x) := by
  have := hx.lt
  unfold Lo32 at hx
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, hx, BitVec.toNat_setWidth,
    toNat_ofNat_lt (show y < 2 ^ 64 by omega), Nat.mod_eq_of_lt hy]

/-- **A 32-bit equality**, the right side a ghost's low `u32`. -/
theorem eq32v' {v : BitVec 64} {x y : Nat} (hx : Lo32 v x) (hy : y < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 y) v = decide (y = x) := by
  have := hx.lt
  unfold Lo32 at hx
  simp only [CmpOp.apply, low, Width.bits]
  have e1 : (BitVec.ofNat 64 y).setWidth 32 = BitVec.ofNat 32 y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e2 : v.setWidth 32 = BitVec.ofNat 32 x := by
    apply BitVec.eq_of_toNat_eq; rw [hx]; simp; omega
  rw [e1, e2]
  by_cases hxy : y = x
  · subst hxy; simp
  · have hne : BitVec.ofNat 32 y ≠ BitVec.ofNat 32 x := fun h ↦ hxy (by
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (by assumption)] at this)
    simp [hne, hxy]

/-- A `SETcc` byte's low byte. -/
theorem low8_ite (b : Bool) :
    low .W8 (if b then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = if b then 1#8 else 0#8 := by
  cases b <;> rfl

/-- **A byte merged into a register**: the low byte is the byte's. -/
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

variable [Kraken.Labels] {env : Env}


/-- **The cell**, the ghost's low `u32`. -/
theorem trunc32_eval {x c : Nat} (h : Lo32 (env.vars x) c) :
    (Sym.un .trunc .W32 (.var x)).eval env = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.vars x)).toNat = _
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  have := h.lt
  unfold Lo32 at h
  rw [BitVec.toNat_setWidth] at h
  rw [toNat_ofNat_lt (by omega)]
  omega

/-- **The cell's page** `c >> 16` (`shrl $16`). -/
theorem hiS_eval {x c : Nat} (h : Lo32 (env.vars x) c) :
    (hiS x).eval env = BitVec.ofNat 64 (c / 65536) := by
  have hc := h.lt
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.var x)).eval env) (BitVec.ofNat 64 16)).toNat = _
  have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := rfl
  rw [trunc32_eval h]
  simp only [BinOp.apply, h16, low, ext, Width.bits, BitVec.toNat_setWidth]
  have hu : ∀ y : BitVec 32, (y.ushiftRight 16).toNat = y.toNat / 65536 := fun y ↦ by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hu, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hc,
    toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The page table's bound**: `c >> 16 < n`. -/
theorem pageLt_eval {x c n : Nat} (h : Lo32 (env.vars x) c) {L : Sym}
    (hL : L.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (hiS x) L).eval env = decide (c / 65536 < n) := by
  show CmpOp.apply .ult .W64 ((hiS x).eval env) (L.eval env) = _
  rw [hiS_eval h, hL, ult_ofNat (by have := h.lt; omega) hn]

/-- **The cell's offset in its page** `32 · (c mod 2^16)` (`movzwl`, `shll $5`), the cell the
frame word `v`. -/
theorem offS_eval {v c : Nat} (h : env.vars v = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) :
    (offS v).eval env = BitVec.ofNat 64 (32 * (c % 65536)) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 c) 0 2 = BitVec.ofNat 64 (c % 65536) := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt hc, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have h5 : shiftCount .W32 (BitVec.ofNat 64 5) = 5 := rfl
  have hm := Nat.mod_lt c (show 0 < 65536 by decide)
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (Sym.bytesOf (env.vars v) 0 2))
    (BitVec.ofNat 64 5)).toNat = _
  rw [h, hb]
  simp only [BinOp.apply, UnOp.apply, h5, low, ext, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, Nat.shiftLeft_eq]
  rw [toNat_ofNat_lt (show 32 * (c % 65536) < 2 ^ 64 by omega),
    toNat_ofNat_lt (show c % 65536 < 2 ^ 64 by omega)]
  omega

/-- **`o > c`**, `cmpl %r, o; ja`: not below and not equal. -/
theorem above32 {x c o : Nat} (hx : Lo32 (env.vars x) c) {L : Sym}
    (hL : L.eval env = BitVec.ofNat 64 o) (ho : o < 2 ^ 32) :
    ((SBool.cmp .ult .W32 L (.var x)).not.and (SBool.cmp .eq .W32 L (.var x)).not).eval env =
      decide (c < o) := by
  show (!(CmpOp.apply .ult .W32 (L.eval env) (env.vars x)) &&
    !(CmpOp.apply .eq .W32 (L.eval env) (env.vars x))) = _
  rw [hL, ult32v' hx ho, eq32v' hx ho]
  by_cases h1 : o < c
  · simp [h1, show ¬ c < o by omega]
  · by_cases h2 : o = c
    · simp [h2]
    · simp [h1, h2, show c < o by omega]

/-- **`o ≤ c`**, `cmpl o, %r; jae`. -/
theorem atLeast32 {x c o : Nat} (hx : Lo32 (env.vars x) c) {L : Sym}
    (hL : L.eval env = BitVec.ofNat 64 o) (ho : o < 2 ^ 32) :
    (SBool.cmp .ult .W32 (.var x) L).not.eval env = decide (o ≤ c) := by
  show (!(CmpOp.apply .ult .W32 (env.vars x) (L.eval env))) = _
  rw [hL, ult32v hx ho]
  by_cases h : c < o
  · simp [h, show ¬ o ≤ c by omega]
  · simp [h, show o ≤ c by omega]

/-- **The not-own flag** `BL` of `.LBB520_827`'s tests (`seta`, `setae`, `orb`): set exactly
when the cell is outside the second own range `[lo, hi)`. -/
theorem blS_low {x c lo hi : Nat} (hx : Lo32 (env.vars x) c) (ra : Sym)
    (hlo : (Sym.load 1 232 4).eval env = BitVec.ofNat 64 lo)
    (hhi : (Sym.load 1 236 4).eval env = BitVec.ofNat 64 hi) (hlo' : lo < 2 ^ 32)
    (hhi' : hi < 2 ^ 32) :
    low .W8 ((blS x ra).eval env) = if decide (lo ≤ c) && decide (c < hi) then 0#8 else 1#8 := by
  show low .W8 (BinOp.apply .merge .W8 _ (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 (env.regs .rbx) (if (SBool.cmp .ult .W32 (.var x) (.load 1 236 4)).not.eval env
      then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (ra.eval env) (if ((SBool.cmp .ult .W32 (.load 1 232 4) (.var x)).not.and
      (SBool.cmp .eq .W32 (.load 1 232 4) (.var x)).not).eval env then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0)))) = _
  have hm : ∀ a b : BitVec 64, BinOp.apply .or .W8 a b = ext .W8 (low .W8 a ||| low .W8 b) :=
    fun _ _ ↦ rfl
  rw [low8_merge, hm, low8_merge, low8_merge, low8_ite, low8_ite, atLeast32 hx hhi hhi',
    above32 hx hlo hlo']
  by_cases h1 : lo ≤ c <;> by_cases h2 : c < hi
  · rw [decide_eq_false (show ¬ hi ≤ c by omega), decide_eq_false (show ¬ c < lo by omega),
      decide_eq_true h1, decide_eq_true h2]; decide
  · rw [decide_eq_true (show hi ≤ c by omega), decide_eq_false (show ¬ c < lo by omega),
      decide_eq_true h1, decide_eq_false h2]; decide
  · rw [decide_eq_false (show ¬ hi ≤ c by omega), decide_eq_true (show c < lo by omega),
      decide_eq_false h1, decide_eq_true h2]; decide
  · rw [decide_eq_true (show hi ≤ c by omega), decide_eq_true (show c < lo by omega),
      decide_eq_false h1, decide_eq_false h2]; decide

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
