module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Arith
public import ProverAsm.Model.Segments.SegMachine

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s own tests

`deref_cell(a2, a3)`'s prologue tests whether `a2` and `a3` are own, the first own range by
`setae`/`setb`/`testb` (`rngF`), the second by two jumps (`belowF`, `ltF`), and an own cell's page
against the page table's length (`pageF`). Each test's value from the numbers its operands hold in
their low 32 bits (`Lo32`), and `own_iff`: `own` as those numbers.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- `c` in `[a, b)` as the code tests it (`setae`/`setbe`, `setb`, `testb`): `R`, `X` the
registers whose low bytes the `SETcc`s replace. The test is zero exactly when `c` is not in it. -/
def rngF (R X a c b : Sym) : SBool :=
  SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 a c).or
    (SBool.cmp .eq .W32 a c)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 X (.ite (SBool.cmp .ult .W32 c b) (.lit 1) (.lit 0)))) (.lit 0)

/-- `c < a` as the code tests it (`cmpl`, `ja`). -/
def belowF (a c : Sym) : SBool := (SBool.cmp .ult .W32 a c).not.and (SBool.cmp .eq .W32 a c).not

/-- `c < b` (`cmpl`, `jb`). -/
def ltF (c b : Sym) : SBool := SBool.cmp .ult .W32 c b

/-- The page of `c` past the page table's length (ghost 46). -/
def pageF (c : Sym) : SBool :=
  (SBool.cmp .ult .W64 (.bin .shr .W32 c (.lit 16)) (.var 46)).not

/-- **`c` own**, as the ranges' numbers. -/
def OwnP {T : Type} (s : SegMem T) (c : Nat) : Prop :=
  (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2) ∨ (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2)

/-- A symbol holds `x` in its low 32 bits. -/
def Lo32 [Kraken.Labels] (env : Env) (e : Sym) (x : Nat) : Prop :=
  (e.eval env).setWidth 32 = BitVec.ofNat 32 x

end

public section

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem ult_ofNat32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 x).ult (BitVec.ofNat 32 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

omit [Kraken.Labels] in
theorem beq_ofNat32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 x == BitVec.ofNat 32 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.ofNat 32 x ≠ BitVec.ofNat 32 y := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this)
    simp [hne, h]

theorem ult32_lo {a c : Sym} {x y : Nat} (ha : Lo32 env a x) (hc : Lo32 env c y)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (SBool.cmp .ult .W32 a c).eval env = decide (x < y) := by
  show ((a.eval env).setWidth 32).ult ((c.eval env).setWidth 32) = _
  rw [ha, hc, ult_ofNat32 hx hy]

theorem eq32_lo {a c : Sym} {x y : Nat} (ha : Lo32 env a x) (hc : Lo32 env c y)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (SBool.cmp .eq .W32 a c).eval env = decide (x = y) := by
  show ((a.eval env).setWidth 32 == (c.eval env).setWidth 32) = _
  rw [ha, hc, beq_ofNat32 hx hy]

/-- **The range test.** -/
theorem rngF_eval (R X : Sym) {a c b : Sym} {lo t hi : Nat} (ha : Lo32 env a lo)
    (hc : Lo32 env c t) (hb : Lo32 env b hi) (hlo : lo < 2 ^ 32) (ht : t < 2 ^ 32)
    (hhi : hi < 2 ^ 32) :
    (rngF R X a c b).eval env = !(decide (lo ≤ t) && decide (t < hi)) := by
  unfold rngF
  rw [Arith.Put.flagAnd_eval]
  show (!(((SBool.cmp .ult .W32 a c).eval env || (SBool.cmp .eq .W32 a c).eval env) &&
    (SBool.cmp .ult .W32 c b).eval env)) = _
  rw [ult32_lo ha hc hlo ht, eq32_lo ha hc hlo ht, ult32_lo hc hb ht hhi]
  by_cases h1 : lo < t
  · simp [h1, show lo ≤ t by omega]
  · by_cases h2 : lo = t
    · simp [h2]
    · simp [h1, h2, show ¬ lo ≤ t by omega]

/-- **The below test.** -/
theorem belowF_eval {a c : Sym} {lo t : Nat} (ha : Lo32 env a lo) (hc : Lo32 env c t)
    (hlo : lo < 2 ^ 32) (ht : t < 2 ^ 32) : (belowF a c).eval env = decide (t < lo) := by
  show (!(SBool.cmp .ult .W32 a c).eval env && !(SBool.cmp .eq .W32 a c).eval env) = _
  rw [ult32_lo ha hc hlo ht, eq32_lo ha hc hlo ht]
  by_cases h1 : lo < t
  · simp [h1, show ¬ t < lo by omega]
  · by_cases h2 : lo = t
    · simp [h2]
    · simp [h1, h2, show t < lo by omega]

/-- **The bound test.** -/
theorem ltF_eval {c b : Sym} {t hi : Nat} (hc : Lo32 env c t) (hb : Lo32 env b hi)
    (ht : t < 2 ^ 32) (hhi : hi < 2 ^ 32) : (ltF c b).eval env = decide (t < hi) :=
  ult32_lo hc hb ht hhi

/-- **The page test.** -/
theorem pageF_eval {c : Sym} {t n : Nat} (hc : Lo32 env c t) (h46 : env.vars 46 = BitVec.ofNat 64 n)
    (ht : t < 2 ^ 32) (hn : n < 2 ^ 64) : (pageF c).eval env = decide (¬ t / 65536 < n) := by
  have hs : BinOp.apply .shr .W32 (c.eval env) (BitVec.ofNat 64 16) =
      BitVec.ofNat 64 (t / 65536) := by
    apply BitVec.eq_of_toNat_eq
    have h16 : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := rfl
    have hc' : low .W32 (c.eval env) = BitVec.ofNat 32 t := hc
    simp only [BinOp.apply, h16, ext, hc']
    rw [BitVec.toNat_setWidth, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht,
      toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  show (!(CmpOp.apply .ult .W64 (BinOp.apply .shr .W32 (c.eval env) (BitVec.ofNat 64 16))
    (env.vars 46))) = _
  rw [hs, h46, FrameAddress.ult_ofNat (by omega) hn]
  by_cases h : t / 65536 < n <;> simp [h]

omit [Kraken.Labels] in
/-- A word's low 32 bits. -/
theorem lo32_ofNat {x t : Nat} (h : x % 2 ^ 32 = t) :
    (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 t := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), h]
  have := Nat.mod_lt x (show 0 < 2 ^ 32 by decide)
  omega

/-- A ghost's low 32 bits. -/
theorem lo32_var {j x t : Nat} (h : env.vars j = BitVec.ofNat 64 x) (hx : x % 2 ^ 32 = t) :
    Lo32 env (.var j) t := by
  show (env.vars j).setWidth 32 = _
  rw [h, lo32_ofNat hx]

/-- A `u32` ghost as the code reads it. -/
theorem lo32_u32v {j x : Nat} (h : env.vars j = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    Lo32 env (.un (.bytes 0 4) .W64 (.var j)) x := by
  show (Sym.un (.bytes 0 4) .W64 (.var j) |>.eval env).setWidth 32 = _
  rw [Arith.Put.u32v_eval h hx, lo32_ofNat (Nat.mod_eq_of_lt hx)]

/-- A value's low 32 bits truncated. -/
theorem lo32_trunc {e : Sym} {t : Nat} (h : Lo32 env e t) :
    Lo32 env (.un .trunc .W32 e) t := by
  show ((e.eval env).setWidth 32 |>.setWidth 64 |>.setWidth 32) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- Any value equal to a number below `2^64`. -/
theorem lo32_of_eval {e : Sym} {x : Nat} (h : e.eval env = BitVec.ofNat 64 x) :
    Lo32 env e (x % 2 ^ 32) := by
  show (e.eval env).setWidth 32 = _
  rw [h, lo32_ofNat rfl]

omit [Kraken.Labels] in
/-- A number's `u32` truncation. -/
theorem trunc_ofNat (x : Nat) : (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x)).toNat = x % 2 ^ 32 := by
  show (((BitVec.ofNat 64 x).setWidth 32).setWidth 64).toNat = _
  rw [lo32_ofNat rfl, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt x (by decide)) (by decide))]

omit [Kraken.Labels] in
/-- **`own`** as the ranges' numbers. -/
theorem own_iff {T : Type} (s : SegMem T) (c : Nat) :
    s.own c = ((decide (s.seg.own.1.1 ≤ c) && decide (c < s.seg.own.1.2)) ||
      (decide (s.seg.own.2.1 ≤ c) && decide (c < s.seg.own.2.2))) := by
  simp only [SegMem.own, ProverAsm.Model.Segments.inRange]
  rfl

omit [Kraken.Labels] in
/-- Both cells own, as numbers. -/
theorem both_own {T : Type} {s : SegMem T} {a b : Nat} (h : OwnP s a ∧ OwnP s b) :
    (s.own a && s.own b) = true := by
  rw [own_iff, own_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact h

omit [Kraken.Labels] in
/-- Not both cells own, as numbers. -/
theorem not_both {T : Type} {s : SegMem T} {a b : Nat} (h : ¬ (OwnP s a ∧ OwnP s b)) :
    (s.own a && s.own b) = false := by
  rw [Bool.eq_false_iff]
  intro h'
  apply h
  rw [own_iff, own_iff] at h'
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h'
  exact h'

omit [Kraken.Labels] in
/-- One cell own, as numbers. -/
theorem own_of {T : Type} {s : SegMem T} {a : Nat} (h : OwnP s a) : s.own a = true := by
  rw [own_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact h

omit [Kraken.Labels] in
/-- One cell not own, as numbers. -/
theorem not_own {T : Type} {s : SegMem T} {a : Nat} (h : ¬ OwnP s a) : s.own a = false := by
  rw [Bool.eq_false_iff]
  intro h'
  apply h
  rw [own_iff] at h'
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact h'

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
