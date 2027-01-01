module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Split
public import ProverAsm.Model.KeccakGkr.Power.Model

/-!
# The terms of an iteration of `quad_sums` (x86-64)

One iteration of `quad_sums`' loop over a run's positions (`.LBB240_33`) handles four positions, one
per word of a vector register: `mul_split` of the four rows' `T1` entries by the weight
(`b[i]`), `quad_terms`' eight pairs, and their products added into the eight accumulators by
Karatsuba's method. Its symbolic run (`Inner`) reads, besides the frame (region 0):

- regions 1 to 3: split constant `k` of the weights, word `m` of an entry at `12800 m`;
- region 4: the constants `c`, word `k` at `12800 k`;
- regions 5 to 8: row `i`'s `T1` entries, regions 9 to 12 its `T2` entries, word `k` at `12800 k`;

each from the iteration's first position, lane `j` at `8 j`; and in the frame Barrett's third word
and the modulus' three words (broadcast, `bcS`).

Here are the terms the run's values are compared with (`XorForm.check`): the products
(`msOut`, one entry of `mulSplitLane`), the pairs (`termS`, `PowerField.quadTerms`), the
accumulators (`accOut`, from the pairs as the run stores them); and what they evaluate to:
`eval_msOut`, `eval_termS`, `eval_accOut`, and `accPoly_step`, an iteration adding its four
entries' products to an accumulator's polynomial.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## The terms -/

/-- Lane `j` of word `k` of row `i`'s `T1` entry, `T2` entry; of split constant `k`'s word `m`; of
word `k` of the constant. -/
def aS (i k j : Nat) : Sym := .load (5 + i) (12800 * k + 8 * j) 8
def yS (i k j : Nat) : Sym := .load (9 + i) (12800 * k + 8 * j) 8
def spS (k m j : Nat) : Sym := .load (1 + k) (12800 * m + 8 * j) 8
def cS (k j : Nat) : Sym := .load 4 (12800 * k + 8 * j) 8

/-- The frame offset of Barrett's third word (`4288`), the modulus' words (`4256`, `4224`, `4192`),
broadcast. -/
def b2Off : Nat := 4288
def mdOff : Nat → Nat
  | 0 => 4256
  | 1 => 4224
  | _ => 4192

/-- Lane `j` of a broadcast word at frame offset `o`, as `vpclmulqdq` picks it (the 128-bit lane's
even word). -/
def bcS (o j : Nat) : Sym := .load 0 (o + 16 * (j / 2)) 8

/-- A sum of two words. -/
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `add_split`'s sum at word offset `m` (`splitSum`) for row `i`, its low (`clmul`) or high
(`clmulhi`) word. -/
def sumS (i : Nat) (op : BinOp) (m j : Nat) : Sym :=
  xorS (xorS (.bin op .W64 (aS i 0 j) (spS 0 m j)) (.bin op .W64 (aS i 1 j) (spS 1 m j)))
    (.bin op .W64 (aS i 2 j) (spS 2 m j))

/-- Word `k` of the carried sums (`carry 3 (splitSum a sp)`). -/
def pS (i k j : Nat) : Sym :=
  xorS (if k < 3 then sumS i .clmul k j else .lit 0)
    (if 0 < k ∧ k ≤ 3 then sumS i .clmulhi (k - 1) j else .lit 0)

/-- `reduce4`'s quotient word (`quotLane`). -/
def qS (i j : Nat) : Sym := xorS (pS i 3 j) (.bin .clmulhi .W64 (pS i 3 j) (bcS b2Off j))

/-- **Word `k` of row `i`'s product `b[i]`** (`mulSplitLane`), lane `j`. -/
def msOut (i k j : Nat) : Sym :=
  xorS (xorS (if k < 3 then .bin .clmul .W64 (qS i j) (bcS (mdOff k) j) else .lit 0)
      (if 0 < k then .bin .clmulhi .W64 (qS i j) (bcS (mdOff (k - 1)) j) else .lit 0))
    (pS i k j)

/-- **`quadTerms`' pair `m`**, word `k`, lane `j`, of the products, the `T2` entries and `c`. -/
def termS (m k j : Nat) : Sym × Sym :=
  let b := fun i ↦ msOut i k j
  let y := fun i ↦ yS i k j
  let b02 := xorS (b 0) (b 2)
  let b13 := xorS (b 1) (b 3)
  let y02 := xorS (y 0) (y 2)
  let y13 := xorS (y 1) (y 3)
  match m with
  | 0 => (xorS (b 0) (cS k j), y 0)
  | 1 => (xorS (b 0) (b 1), xorS (y 0) (y 1))
  | 2 => (xorS (b 2) (cS k j), y 2)
  | 3 => (xorS (b 2) (b 3), xorS (y 2) (y 3))
  | 4 => (xorS (b 1) (cS k j), y 1)
  | 5 => (b02, y02)
  | 6 => (b13, y13)
  | _ => (xorS b02 b13, xorS y02 y13)

/-- Slot `t` of entry `e` of the pair whose left words are `lS a e` and right words `rS b e`, its
low (`clmul`) or high (`clmulhi`) word: `Σ_{a + b = t} l_a r_b`. -/
def slotS (lS rS : ℕ → ℕ → Sym) (op : BinOp) (t e : Nat) : Sym :=
  ((List.range 3).flatMap fun a ↦ (List.range 3).filterMap fun b ↦
    if a + b = t then some (Sym.bin op .W64 (lS a e) (rS b e)) else none).foldl xorS (.lit 0)

/-- **Word `w` of slot `t` of an accumulator after an iteration**: `acc` before it, plus the slot
of the 128-bit lane's two entries, low words at even `w`, high at odd. -/
def accOut (lS rS : ℕ → ℕ → Sym) (acc : Sym) (t w : Nat) : Sym :=
  let op := if w % 2 = 0 then BinOp.clmul else .clmulhi
  xorS acc (xorS (slotS lS rS op t (2 * (w / 2))) (slotS lS rS op t (2 * (w / 2) + 1)))

end

/-! ## Their values -/

public section

open ProverAsm.Model.KeccakGkr.Clmul (lo hi lo_xor hi_xor carry carry_eq)

theorem apply_clmul_lo (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = lo (BitVec.clmul x y) := by
  simp [BinOp.apply, lo, ext, Width.bits]

theorem apply_clmul_hi (x y : BitVec 64) :
    BinOp.apply .clmulhi .W64 x y = hi (BitVec.clmul x y) := by
  simp [BinOp.apply, hi, ext, Width.bits]

variable [Kraken.Labels] (env : Env)

/-- The values row `i`'s lane `j` reads: the row's words `a`, the split constants' `sp`, Barrett's
third word `b2` and the modulus' words `md`. -/
structure MsAtoms (i j : Nat) (b2 : BitVec 64) (md a : ℕ → BitVec 64) (sp : ℕ → ℕ → BitVec 64) :
    Prop where
  a : ∀ k < 3, (aS i k j).eval env = a k
  sp : ∀ k < 3, ∀ m < 3, (spS k m j).eval env = sp k m
  b2 : (bcS b2Off j).eval env = b2
  md : ∀ k < 3, (bcS (mdOff k) j).eval env = md k

variable {env} {i j : Nat} {b2 : BitVec 64} {md a : ℕ → BitVec 64} {sp : ℕ → ℕ → BitVec 64}

theorem eval_sumS_lo (h : MsAtoms env i j b2 md a sp) {m : Nat} (hm : m < 3) :
    (sumS i .clmul m j).eval env = lo (splitSum a sp m) := by
  simp only [sumS, xorS, Sym.eval, XorForm.apply_xor64, apply_clmul_lo, splitSum,
    h.a 0 (by omega), h.a 1 (by omega), h.a 2 (by omega), h.sp 0 (by omega) m hm,
    h.sp 1 (by omega) m hm, h.sp 2 (by omega) m hm]
  rw [lo_xor, lo_xor]

theorem eval_sumS_hi (h : MsAtoms env i j b2 md a sp) {m : Nat} (hm : m < 3) :
    (sumS i .clmulhi m j).eval env = hi (splitSum a sp m) := by
  simp only [sumS, xorS, Sym.eval, XorForm.apply_xor64, apply_clmul_hi, splitSum,
    h.a 0 (by omega), h.a 1 (by omega), h.a 2 (by omega), h.sp 0 (by omega) m hm,
    h.sp 1 (by omega) m hm, h.sp 2 (by omega) m hm]
  rw [hi_xor, hi_xor]

theorem eval_pS (h : MsAtoms env i j b2 md a sp) {k : Nat} (hk : k ≤ 3) :
    (pS i k j).eval env = carry 3 (splitSum a sp) k := by
  rw [carry_eq, pS, xorS, Sym.eval, XorForm.apply_xor64]
  congr 1
  · split_ifs with h1
    · exact eval_sumS_lo h h1
    · rfl
  · split_ifs with h1
    · exact eval_sumS_hi h (by omega)
    · rfl

/-- **Word `k` of the run's entry is `mulSplitLane`'s.** -/
theorem eval_msOut (h : MsAtoms env i j b2 md a sp) {k : Nat} (hk : k < 3) :
    (msOut i k j).eval env = mulSplitLane b2 md a sp k := by
  have hq : (qS i j).eval env = quotLane b2 (carry 3 (splitSum a sp) 3) := by
    simp only [qS, xorS, Sym.eval, XorForm.apply_xor64, apply_clmul_hi, eval_pS h (le_refl 3), h.b2,
      quotLane]
  rw [mulSplitLane, reduceLane, carry_eq, msOut, xorS, Sym.eval, XorForm.apply_xor64, eval_pS h (by omega)]
  congr 1
  simp only [xorS, Sym.eval, XorForm.apply_xor64, hk, ↓reduceIte, apply_clmul_lo, hq, h.md k hk]
  split_ifs with h1 h2 h2
  · simp only [Sym.eval, apply_clmul_hi, hq, h.md (k - 1) (by omega)]
  · omega
  · omega
  · rfl


open ProverAsm.Model.KeccakGkr.Power in
theorem eval_termS {j : ℕ} {b y : Fin 4 → ℕ → ℕ} {c : ℕ → ℕ}
    (hb : ∀ i : Fin 4, ∀ k < 3, ((msOut i k j).eval env).toNat = b i k)
    (hy : ∀ i : Fin 4, ∀ k < 3, ((yS i k j).eval env).toNat = y i k)
    (hc : ∀ k < 3, ((cS k j).eval env).toNat = c k) (m : Fin 8) {k : ℕ} (hk : k < 3) :
    ((termS m k j).1.eval env).toNat = (PowerField.quadTerms b y c m).1 k ∧
      ((termS m k j).2.eval env).toNat = (PowerField.quadTerms b y c m).2 k := by
  have hb' := fun i ↦ hb i k hk
  have hy' := fun i ↦ hy i k hk
  have hc' := hc k hk
  fin_cases m <;>
    simp only [termS, xorS, PowerField.quadTerms, add, Sym.eval, XorForm.apply_xor64,
      BitVec.toNat_xor, ← hb', ← hy', ← hc', Fin.isValue] <;>
    exact ⟨rfl, rfl⟩

end

/-! ## Slots and accumulators -/

open Polynomial BinaryField ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Field (toPoly_clmul)

@[expose] public section

/-- Slot `t` of the product of three words `l` and three words `r`: `Σ_{a + b = t} l_a r_b`. -/
def slot (l r : ℕ → BitVec 64) (t : ℕ) : BitVec 128 :=
  ((List.range 3).flatMap fun a ↦ (List.range 3).filterMap fun b ↦
    if a + b = t then some (BitVec.clmul (l a) (r b)) else none).foldl (· ^^^ ·) 0#128

/-- An accumulator's polynomial: its five slots' 128-bit lanes added, slot `t` at `X^(64 t)`. -/
noncomputable def accPoly (acc : ℕ → Ymm) : (ZMod 2)[X] :=
  ∑ t ∈ Finset.range 5, X ^ (64 * t) * toPoly (Ymm.sum (acc t))

end

public section

theorem slots_poly (l r : ℕ → BitVec 64) :
    ∑ t ∈ Finset.range 5, X ^ (64 * t) * toPoly (slot l r t) = wordsPoly 3 l * wordsPoly 3 r := by
  simp only [slot, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.filterMap_cons, List.filterMap_nil, List.append_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, wordsPoly]
  norm_num
  simp only [toPoly_xor', toPoly_clmul]
  ring

variable [Kraken.Labels] {env : Env} {lS rS : ℕ → ℕ → Sym}

theorem eval_slotS (op : BinOp) (ho : op = .clmul ∨ op = .clmulhi) {t e : ℕ} (ht : t < 5)
    {l r : ℕ → BitVec 64} (hl : ∀ a < 3, (lS a e).eval env = l a)
    (hr : ∀ b < 3, (rS b e).eval env = r b) :
    (slotS lS rS op t e).eval env =
      (if op = .clmul then lo (slot l r t) else hi (slot l r t)) := by
  rcases ho with rfl | rfl <;> interval_cases t <;>
  · simp only [slotS, slot, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
      List.flatMap_nil, List.filterMap_cons, List.filterMap_nil, List.append_nil]
    norm_num
    simp only [xorS, Sym.eval, XorForm.apply_xor64, apply_clmul_lo, apply_clmul_hi, hl 0 (by omega),
      hl 1 (by omega), hl 2 (by omega), hr 0 (by omega), hr 1 (by omega), hr 2 (by omega)]
    try simp only [lo_xor, hi_xor]
    simp [lo, hi]


/-- **One iteration's accumulator**: word `w` of slot `t` gets the slot of its lane's two entries. -/
theorem eval_accOut {acc : Sym} {t w : ℕ} (ht : t < 5) {l r : ℕ → ℕ → BitVec 64}
    (hl : ∀ e < 4, ∀ a < 3, (lS a e).eval env = l e a)
    (hr : ∀ e < 4, ∀ b < 3, (rS b e).eval env = r e b) (hw : w < 4) :
    (accOut lS rS acc t w).eval env = acc.eval env ^^^
      (if w % 2 = 0 then lo else hi)
        (slot (l (2 * (w / 2))) (r (2 * (w / 2))) t ^^^
          slot (l (2 * (w / 2) + 1)) (r (2 * (w / 2) + 1)) t) := by
  have h1 := fun op ho ↦ eval_slotS (env := env) op ho ht (e := 2 * (w / 2))
    (hl _ (by omega)) (hr _ (by omega))
  have h2 := fun op ho ↦ eval_slotS (env := env) op ho ht (e := 2 * (w / 2) + 1)
    (hl _ (by omega)) (hr _ (by omega))
  simp only [accOut, xorS, Sym.eval, XorForm.apply_xor64]
  congr 1
  split_ifs with hw2
  · rw [h1 _ (.inl rfl), h2 _ (.inl rfl), lo_xor]; rfl
  · rw [h1 _ (.inr rfl), h2 _ (.inr rfl), hi_xor]; rfl

omit [Kraken.Labels] in
/-- A register's two lanes added, as a polynomial. -/
theorem toPoly_ymmSum (a : Ymm) :
    toPoly (Ymm.sum a) = toPoly (a 0) + X ^ 64 * toPoly (a 1) + (toPoly (a 2) + X ^ 64 * toPoly (a 3)) := by
  rw [Ymm.sum, toPoly_xor', toPoly_append, toPoly_append]

omit [Kraken.Labels] in
/-- **An iteration adds its four entries' products to the accumulator's polynomial**: in slot `t`,
lane `0` (words `0`, `1`) gets entries `0` and `1`'s slot, lane `1` entries `2` and `3`'s. -/
theorem accPoly_step {acc acc' : ℕ → Ymm} {l r : ℕ → ℕ → BitVec 64}
    (h : ∀ t < 5, acc' t 0 = acc t 0 ^^^ lo (slot (l 0) (r 0) t ^^^ slot (l 1) (r 1) t) ∧
      acc' t 1 = acc t 1 ^^^ hi (slot (l 0) (r 0) t ^^^ slot (l 1) (r 1) t) ∧
      acc' t 2 = acc t 2 ^^^ lo (slot (l 2) (r 2) t ^^^ slot (l 3) (r 3) t) ∧
      acc' t 3 = acc t 3 ^^^ hi (slot (l 2) (r 2) t ^^^ slot (l 3) (r 3) t)) :
    accPoly acc' = accPoly acc + ∑ e ∈ Finset.range 4, wordsPoly 3 (l e) * wordsPoly 3 (r e) := by
  have hpoly : ∀ t ∈ Finset.range 5, X ^ (64 * t) * toPoly (Ymm.sum (acc' t)) =
      X ^ (64 * t) * toPoly (Ymm.sum (acc t)) +
        ∑ e ∈ Finset.range 4, X ^ (64 * t) * toPoly (slot (l e) (r e) t) := by
    intro t ht
    obtain ⟨h0, h1, h2, h3⟩ := h t (Finset.mem_range.mp ht)
    rw [toPoly_ymmSum, toPoly_ymmSum, h0, h1, h2, h3]
    simp only [toPoly_xor', Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [toPoly_lo_hi (slot (l 0) (r 0) t), toPoly_lo_hi (slot (l 1) (r 1) t),
      toPoly_lo_hi (slot (l 2) (r 2) t), toPoly_lo_hi (slot (l 3) (r 3) t)]
    simp only [lo_xor, hi_xor, toPoly_xor']
    ring
  rw [accPoly, accPoly, Finset.sum_congr rfl hpoly, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ slots_poly _ _

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
