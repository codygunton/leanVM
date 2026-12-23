module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.State

/-!
# `leaf::prove_balance`: the max trees of `check_bus_shape`

`check_bus_shape` folds the blocks' coordinate counts into the widest by two kinds of node:

- a blend (`vpcmpgtq` on the sign-flipped lanes, then `vblendvpd`),
  `ite(ite(((x ^ c) + 2^63) < ((y ^ c') + 2^63), -1, 0) < 2^63, x, y)`, with the sign flips `c`, `c'` of `flipT`
  (ghosts 156 to 159, the words of `.LCPI332_1`, region 8), which hold `2^63`: then `(x ^ c) + 2^63 = x`, and the
  node is `x` unless `x < y`;
- a `cmova`, `ite(¬(x < y) ∧ x ≠ y, x, y)`.

`maxLeaves bl n s` takes a term apart at those nodes, `n` deep, at blends only when `bl`. Each leaf's value is at most
the term's (`maxLeaves_le`; at blends, given the sign flips), so a block whose count is a leaf of a lane's term is no
wider than the lane.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- Flipping the top bit adds it. -/
theorem xorTop (w : BitVec 64) : w ^^^ BitVec.ofNat 64 (2^63) = w + BitVec.ofNat 64 (2^63) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2^63 < 2^64 by decide),
    Nat.add_comm]
  have hw := w.isLt
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i 63 with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [show i < 64 by omega, show 63 ≠ i by omega]
  · rw [Nat.testBit_two_pow_add_eq]; simp
  · have h1 : w.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1, show 63 ≠ i by omega, show ¬ i < 64 by omega]

/-- The ghosts of the sign flips, `2^63` each (YMM0's lanes in the sixteen lanes' loop, YMM1's in the four's). -/
def flips : List Nat := [156, 157, 158, 159]

/-- The sign flips' terms: the ghosts, the words of `.LCPI332_1` (region 8). -/
def flipT : List Sym := flips.map .var ++ [.load 8 0 8, .load 8 8 8]

/-- A blend's condition for the branches `a` and `b`. -/
def blendC : SBool → Sym → Sym → Bool
  | .cmp .ult .W64 (.ite (.cmp .ult .W64 (.bin .add .W64 (.bin .xor .W64 x c) (.lit t1))
      (.bin .add .W64 (.bin .xor .W64 y c') (.lit t2))) (.lit m) (.lit z)) (.lit t3), a, b =>
    x == a && y == b && flipT.contains c && flipT.contains c' && t1 == 2 ^ 63 && t2 == 2 ^ 63 && t3 == 2 ^ 63 &&
      m == 2 ^ 64 - 1 && z == 0
  | _, _, _ => false

/-- A `cmova`'s condition for the branches `a` and `b`. -/
def cmovaC : SBool → Sym → Sym → Bool
  | .and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x' y')), a, b => x == a && y == b && x' == a && y' == b
  | _, _, _ => false

/-- A max tree's leaves, `n` nodes deep, through blends when `bl`. -/
def maxLeaves (bl : Bool) : Nat → Sym → List Sym
  | 0, s => [s]
  | n + 1, s => match s with
    | .ite c a b => if bl && blendC c a b || cmovaC c a b then maxLeaves bl n a ++ maxLeaves bl n b else [s]
    | _ => [s]

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem top_add_top (x : BitVec 64) : x + BitVec.ofNat 64 (2 ^ 63) + BitVec.ofNat 64 (2 ^ 63) = x := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (2 ^ 63) + BitVec.ofNat 64 (2 ^ 63) = 0#64 by decide, BitVec.add_zero]

omit [Kraken.Labels] in
/-- A blend picks the larger. -/
theorem blend_max (x y : BitVec 64) :
    x.toNat ≤ (if (if x.ult y = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64).ult (BitVec.ofNat 64 (2 ^ 63)) = true
      then x else y).toNat ∧
    y.toNat ≤ (if (if x.ult y = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64).ult (BitVec.ofNat 64 (2 ^ 63)) = true
      then x else y).toNat := by
  by_cases hxy : x.ult y = true
  · have : x.toNat < y.toNat := by simpa only [BitVec.ult, decide_eq_true_eq] using hxy
    rw [ite_eq_left hxy, ite_eq_right (by decide)]
    exact ⟨Nat.le_of_lt this, Nat.le_refl _⟩
  · have : ¬x.toNat < y.toNat := by simpa only [BitVec.ult, decide_eq_true_eq] using hxy
    rw [ite_eq_right hxy, ite_eq_left (by decide)]
    exact ⟨Nat.le_refl _, by omega⟩

omit [Kraken.Labels] in
/-- A `cmova` picks the larger. -/
theorem cmova_max (x y : BitVec 64) :
    x.toNat ≤ (if (!x.ult y && !x == y) = true then x else y).toNat ∧
      y.toNat ≤ (if (!x.ult y && !x == y) = true then x else y).toNat := by
  by_cases hxy : x.ult y = true
  · have : x.toNat < y.toNat := by simpa only [BitVec.ult, decide_eq_true_eq] using hxy
    rw [ite_eq_right (by simp [hxy])]
    exact ⟨Nat.le_of_lt this, Nat.le_refl _⟩
  · have : ¬x.toNat < y.toNat := by simpa only [BitVec.ult, decide_eq_true_eq] using hxy
    by_cases he : x = y
    · subst he; simp
    · rw [ite_eq_left (by simp [hxy, he])]
      exact ⟨Nat.le_refl _, by omega⟩

/-- **A node is at least each branch.** -/
theorem node_ge {bl : Bool} (hf : bl = true → ∀ t ∈ flipT, t.eval env = BitVec.ofNat 64 (2 ^ 63)) {c : SBool}
    {a b : Sym} (h : (bl && blendC c a b || cmovaC c a b) = true) :
    (a.eval env).toNat ≤ ((Sym.ite c a b).eval env).toNat ∧ (b.eval env).toNat ≤ ((Sym.ite c a b).eval env).toNat := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨hb, h⟩ := Bool.and_eq_true_iff.mp h
    replace hf := hf hb
    unfold blendC at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hc1⟩, hc2⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
        hf _ hc1, hf _ hc2, xorTop, top_add_top]
      exact blend_max _ _
    · cases h
  · unfold cmovaC at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      simp only [Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
      exact cmova_max _ _
    · cases h

/-- **Each leaf of a max tree is at most the tree.** -/
theorem maxLeaves_le {bl : Bool} (hf : bl = true → ∀ t ∈ flipT, t.eval env = BitVec.ofNat 64 (2 ^ 63)) :
    ∀ n s, ∀ l ∈ maxLeaves bl n s, (l.eval env).toNat ≤ (s.eval env).toNat
  | 0, s, l, hl => by
    rw [maxLeaves, List.mem_singleton] at hl
    subst hl
    exact Nat.le_refl _
  | n + 1, s, l, hl => by
    cases s
    case ite c a b =>
      simp only [maxLeaves] at hl
      split at hl
      · rename_i h
        obtain ⟨ha, hb⟩ := node_ge hf h
        rcases List.mem_append.mp hl with hl | hl
        · exact Nat.le_trans (maxLeaves_le hf n a l hl) ha
        · exact Nat.le_trans (maxLeaves_le hf n b l hl) hb
      · rw [List.mem_singleton.mp hl]; exact Nat.le_refl _
    all_goals
      simp only [maxLeaves, List.mem_singleton] at hl
      subst hl
      exact Nat.le_refl _

end

end

end ProverAsm.Bus.X64.Balance
