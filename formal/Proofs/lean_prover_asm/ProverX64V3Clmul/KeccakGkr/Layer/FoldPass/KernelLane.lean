module

public import ProverAsm.Model.KeccakGkr.Power.Value
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Terms
import Mathlib.Tactic.LinearCombination

/-!
# `fold_row`'s lanes (x86-64)

`PowerField::fold_row` (`power.rs`, the x86 kernel) as the closure inlines it: the split constants
of the `N` weights (`split`, `reduce4` inlined), then for each entry `j` of the row and word `k`,
`lo[j] + reduce4(Σ_b add_split(lo[j] + row_b[j], split(eq_b)))`, the products of all `N` rows
summed in 128 bits before the carry. Here are the terms the symbolic runs' values are compared with
(`XorForm.check`), built from the atoms the runs read, and what they evaluate to:

- `splitS`: a weight's three split constants (`splitS_toNat`: `PowerField.split`'s words);
- `foldS`: word `k` of an entry of the folded row (`foldS_toNat`: `PowerField.foldRowPortable`'s
  word, the model's `add_split`s carried word by word).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym
open Polynomial BinaryField
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverAsm.Field (toPoly_clmul)

@[expose] public section

/-! ## The terms -/

/-- `add_split`'s sum at word offset `m` of `a` by the split constants `sp`, its low (`clmul`) or
high (`clmulhi`) word. -/
def prodS (a : ℕ → Sym) (sp : ℕ → ℕ → Sym) (op : BinOp) (m : ℕ) : Sym :=
  xorS (xorS (.bin op .W64 (a 0) (sp 0 m)) (.bin op .W64 (a 1) (sp 1 m))) (.bin op .W64 (a 2) (sp 2 m))

/-- The sums `s b` of the `N` rows added. -/
def rowsS (N : ℕ) (s : ℕ → BinOp → ℕ → Sym) (op : BinOp) (m : ℕ) : Sym :=
  (List.range N).foldl (fun acc b ↦ xorS acc (s b op m)) (.lit 0)

/-- Word `k` of the carried sums: the low word of sum `k` and the high word of sum `k - 1`. -/
def carryS (s : BinOp → ℕ → Sym) (k : ℕ) : Sym :=
  xorS (if k < 3 then s .clmul k else .lit 0) (if 0 < k ∧ k ≤ 3 then s .clmulhi (k - 1) else .lit 0)

/-- `reduce4`'s quotient word of the top word `h`, Barrett's third word `b2`. -/
def quotS (b2 h : Sym) : Sym := xorS h (.bin .clmulhi .W64 h b2)

/-- Word `k < 3` of `reduce4` of the four words `p`, at Barrett's third word `b2` and the modulus'
words `md`. -/
def reduceS (b2 : Sym) (md p : ℕ → Sym) : ℕ → Sym
  | 0 => xorS (xorS (.bin .clmul .W64 (quotS b2 (p 3)) (md 0)) (.lit 0)) (p 0)
  | k + 1 => xorS (xorS (.bin .clmul .W64 (quotS b2 (p 3)) (md (k + 1)))
      (.bin .clmulhi .W64 (quotS b2 (p 3)) (md k))) (p (k + 1))

/-- Three words moved up a word: `words4 0 c0 c1 c2`. -/
def shiftS (c : ℕ → Sym) : ℕ → Sym
  | 0 => .lit 0
  | 1 => c 0
  | 2 => c 1
  | _ => c 2

/-- **The split constants of the element `c`** (`PowerField::split`): `c`, `c·x^64` and
`c·x^128`, reduced. -/
def splitS (b2 : Sym) (md c : ℕ → Sym) : ℕ → ℕ → Sym
  | 0 => c
  | 1 => reduceS b2 md (shiftS c)
  | _ => reduceS b2 md (shiftS (reduceS b2 md (shiftS c)))

/-- **Word `k` of an entry of the folded row**: the entry `l` of the row `lo`, the entries `r b`
of the `N` other rows, their weights' split constants `sp b`. -/
def foldS (N : ℕ) (b2 : Sym) (md l : ℕ → Sym) (r : ℕ → ℕ → Sym) (sp : ℕ → ℕ → ℕ → Sym)
    (k : ℕ) : Sym :=
  xorS (l k) (reduceS b2 md (carryS (rowsS N fun b ↦ prodS (fun k ↦ xorS (l k) (r b k)) (sp b))) k)

/-! ## Their values -/

/-- The word a product keeps: the low word for `clmul`, the high word for `clmulhi`. -/
def half : BinOp → BitVec 128 → BitVec 64
  | .clmulhi => hi
  | _ => lo

/-- The `N` rows' sums added, in 128 bits. -/
def sumRows (N : ℕ) (S : ℕ → ℕ → BitVec 128) (m : ℕ) : BitVec 128 :=
  (List.range N).foldl (fun acc b ↦ acc ^^^ S b m) 0#128

/-- The four words moved up a word. -/
def shiftW (c : ℕ → BitVec 64) : ℕ → BitVec 64
  | 0 => 0#64
  | 1 => c 0
  | 2 => c 1
  | _ => c 2

/-- The field's constants as a run reads them: Barrett's third word `b2` and the modulus' words
`md` are `F`'s. -/
structure ConstsOk [Kraken.Labels] (env : Env) (F : PowerField) (b2 : Sym) (md : ℕ → Sym) :
    Prop where
  b2 : F.barrett 2 = (b2.eval env).toNat
  md : ∀ k < 3, F.modulus k = ((md k).eval env).toNat

end

public section

theorem half_xor (op : BinOp) (p q : BitVec 128) : half op (p ^^^ q) = half op p ^^^ half op q := by
  cases op <;> simp only [half, lo_xor, hi_xor]

theorem half_zero (op : BinOp) : half op 0#128 = 0#64 := by
  cases op <;> simp [half, lo, hi]

/-- `reduce4` reads the first four words. -/
theorem reduce4_congr (F : PowerField) {p q : ℕ → ℕ} (h : ∀ j ≤ 3, p j = q j) {k : ℕ} (hk : k < 3) :
    F.reduce4 p k = F.reduce4 q k := by
  simp only [PowerField.reduce4, hk, ite_true, h k (by omega), h 3 le_rfl]

/-- `split` reads the first three words. -/
theorem split_congr (F : PowerField) {c c' : ℕ → ℕ} (h : ∀ j < 3, c j = c' j) {k m : ℕ}
    (hm : m < 3) : F.split c k m = F.split c' k m := by
  have e : words4 0 (c 0) (c 1) (c 2) = words4 0 (c' 0) (c' 1) (c' 2) := by
    rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  rcases k with _ | _ | k
  · exact h m hm
  · show F.reduce4 (words4 0 (c 0) (c 1) (c 2)) m = F.reduce4 (words4 0 (c' 0) (c' 1) (c' 2)) m
    rw [e]
  · show F.reduce4 (words4 0 (F.reduce4 (words4 0 (c 0) (c 1) (c 2)) 0)
        (F.reduce4 (words4 0 (c 0) (c 1) (c 2)) 1) (F.reduce4 (words4 0 (c 0) (c 1) (c 2)) 2)) m =
      F.reduce4 (words4 0 (F.reduce4 (words4 0 (c' 0) (c' 1) (c' 2)) 0)
        (F.reduce4 (words4 0 (c' 0) (c' 1) (c' 2)) 1) (F.reduce4 (words4 0 (c' 0) (c' 1) (c' 2)) 2)) m
    rw [e]

/-- `add_split` reads three words of its factor and of the first three split constants. -/
theorem addSplit_congr {acc a a' : ℕ → ℕ} {sp sp' : ℕ → ℕ → ℕ} (ha : ∀ k < 3, a k = a' k)
    (hsp : ∀ k < 3, ∀ j < 3, sp k j = sp' k j) :
    PowerField.addSplit acc a sp = PowerField.addSplit acc a' sp' := by
  unfold PowerField.addSplit
  exact foldl_range_congr 3 (fun acc k hk ↦ by
    rw [ha k hk]; exact addMul_congr (fun _ _ ↦ rfl) (hsp k hk) acc) acc

theorem shiftW_toNat (c : ℕ → BitVec 64) {j : ℕ} (hj : j ≤ 3) :
    (shiftW c j).toNat = words4 0 (c 0).toNat (c 1).toNat (c 2).toNat j := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simp [shiftW, words4]
  · rfl
  · rfl
  · rfl

/-- A loop over `range n` whose steps keep `P` keeps it. -/
theorem foldl_range_induct {α : Type} (P : α → Prop) (n : ℕ) (f : α → ℕ → α)
    (hf : ∀ acc, ∀ i < n, P acc → P (f acc i)) (x : α) (hx : P x) :
    P ((List.range n).foldl f x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hf _ n (by omega) (ih fun acc i hi ↦ hf acc i (by omega))

theorem sumRows_succ (N : ℕ) (S : ℕ → ℕ → BitVec 128) (m : ℕ) :
    sumRows (N + 1) S m = sumRows N S m ^^^ S N m := by
  simp only [sumRows, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem toPoly_sumRows (N : ℕ) (S : ℕ → ℕ → BitVec 128) (m : ℕ) :
    toPoly (sumRows N S m) = ∑ b ∈ Finset.range N, toPoly (S b m) := by
  induction N with
  | zero => simp [sumRows, toPoly_zero']
  | succ N ih => rw [sumRows_succ, toPoly_xor', ih, Finset.sum_range_succ]

variable [Kraken.Labels] {env : Env}

theorem eval_xorS (a b : Sym) : (xorS a b).eval env = a.eval env ^^^ b.eval env := rfl

theorem eval_prod {op : BinOp} (hop : op = .clmul ∨ op = .clmulhi) (a b : Sym) :
    (Sym.bin op .W64 a b).eval env = half op (BitVec.clmul (a.eval env) (b.eval env)) := by
  rcases hop with rfl | rfl
  · exact apply_clmul_lo _ _
  · exact apply_clmul_hi _ _

theorem eval_prodS {op : BinOp} (hop : op = .clmul ∨ op = .clmulhi) {a : ℕ → Sym}
    {sp : ℕ → ℕ → Sym} {m : ℕ} {A : ℕ → BitVec 64} {SP : ℕ → ℕ → BitVec 64}
    (ha : ∀ k < 3, (a k).eval env = A k) (hsp : ∀ k < 3, (sp k m).eval env = SP k m) :
    (prodS a sp op m).eval env = half op (splitSum A SP m) := by
  simp only [prodS, eval_xorS, eval_prod hop, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega),
    hsp 0 (by omega), hsp 1 (by omega), hsp 2 (by omega), splitSum]
  exact ((half_xor op _ _).trans (congrArg (· ^^^ _) (half_xor op _ _))).symm

theorem eval_rowsS {op : BinOp} (N : ℕ) {s : ℕ → BinOp → ℕ → Sym} {S : ℕ → ℕ → BitVec 128}
    {m : ℕ} (hs : ∀ b < N, (s b op m).eval env = half op (S b m)) :
    (rowsS N s op m).eval env = half op (sumRows N S m) := by
  induction N with
  | zero => simp [rowsS, sumRows, half_zero, Sym.eval]
  | succ N ih =>
    have h1 : rowsS (N + 1) s op m = xorS (rowsS N s op m) (s N op m) := by
      simp only [rowsS, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h1, sumRows_succ, eval_xorS, ih (fun b hb ↦ hs b (by omega)), hs N (by omega), half_xor]

theorem eval_carryS {s : BinOp → ℕ → Sym} {P : ℕ → BitVec 128}
    (hs : ∀ op, (op = .clmul ∨ op = .clmulhi) → ∀ m < 3, (s op m).eval env = half op (P m))
    {k : ℕ} : (carryS s k).eval env = carry 3 P k := by
  rw [carry_eq, carryS, eval_xorS]
  congr 1
  · split_ifs with h
    · exact hs _ (.inl rfl) k h
    · rfl
  · split_ifs with h
    · exact hs _ (.inr rfl) (k - 1) (by omega)
    · rfl

/-- **`reduceS` is `reduceLane`.** -/
theorem eval_reduceS {b2 : Sym} {md p : ℕ → Sym} {P : ℕ → BitVec 64}
    (hp : ∀ j ≤ 3, (p j).eval env = P j) {k : ℕ} (hk : k < 3) :
    (reduceS b2 md p k).eval env = reduceLane (b2.eval env) (fun k ↦ (md k).eval env) P k := by
  have hq : (quotS b2 (p 3)).eval env = quotLane (b2.eval env) (P 3) := by
    rw [quotS, eval_xorS, eval_prod (.inr rfl), hp 3 le_rfl]; rfl
  have hlo : ∀ k, (Sym.bin .clmul .W64 (quotS b2 (p 3)) (md k)).eval env =
      lo (BitVec.clmul (quotLane (b2.eval env) (P 3)) ((md k).eval env)) := fun k ↦ by
    rw [eval_prod (.inl rfl), hq]; rfl
  rw [reduceLane, carry_eq, ite_eq_left hk]
  cases k with
  | zero =>
    rw [reduceS, eval_xorS, eval_xorS, hlo, hp 0 (by omega),
      ite_eq_right (show ¬(0 < 0 ∧ 0 ≤ 3) by omega)]
    rfl
  | succ k =>
    rw [reduceS, eval_xorS, eval_xorS, hlo, eval_prod (.inr rfl), hq, hp (k + 1) (by omega),
      ite_eq_left (show 0 < k + 1 ∧ k + 1 ≤ 3 by omega), Nat.add_sub_cancel]
    rfl

theorem eval_shiftS {c : ℕ → Sym} {C : ℕ → BitVec 64} (hc : ∀ j < 3, (c j).eval env = C j) :
    ∀ j ≤ 3, (shiftS c j).eval env = shiftW C j := by
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rfl
  · exact hc 0 (by omega)
  · exact hc 1 (by omega)
  · exact hc 2 (by omega)

section
variable {F : PowerField} {b2 : Sym} {md : ℕ → Sym}

private theorem reduceShift_toNat (hF : ConstsOk env F b2 md) {c : ℕ → Sym} {C : ℕ → BitVec 64}
    (hc : ∀ j < 3, (c j).eval env = C j) {m : ℕ} (hm : m < 3) :
    ((reduceS b2 md (shiftS c) m).eval env).toNat =
      F.reduce4 (words4 0 (C 0).toNat (C 1).toNat (C 2).toNat) m := by
  rw [eval_reduceS (eval_shiftS hc) hm, reduceLane_toNat F hF.b2 hF.md _ hm]
  exact reduce4_congr F (fun j hj ↦ shiftW_toNat C hj) hm

/-- **A weight's split constants are `PowerField.split`'s**, on the words' numbers. -/
theorem splitS_toNat' (hF : ConstsOk env F b2 md) {c : ℕ → Sym} {C : ℕ → BitVec 64}
    (hc : ∀ j < 3, (c j).eval env = C j) {k m : ℕ} (hk : k < 3) (hm : m < 3) :
    ((splitS b2 md c k m).eval env).toNat = F.split (fun j ↦ (C j).toNat) k m := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · show ((c m).eval env).toNat = (C m).toNat
    rw [hc m hm]
  · exact reduceShift_toNat hF hc hm
  · have hc1 : ∀ j < 3, (reduceS b2 md (shiftS c) j).eval env =
        reduceLane (b2.eval env) (fun k ↦ (md k).eval env) (shiftW C) j :=
      fun j hj ↦ eval_reduceS (eval_shiftS hc) hj
    have e : ∀ j < 3, (reduceLane (b2.eval env) (fun k ↦ (md k).eval env) (shiftW C) j).toNat =
        F.reduce4 (words4 0 (C 0).toNat (C 1).toNat (C 2).toNat) j := fun j hj ↦ by
      rw [← hc1 j hj]; exact reduceShift_toNat hF hc hj
    show ((reduceS b2 md (shiftS (reduceS b2 md (shiftS c))) m).eval env).toNat = _
    rw [reduceShift_toNat hF hc1 hm, e 0 (by omega), e 1 (by omega), e 2 (by omega)]
    rfl

/-- **A weight's split constants are `PowerField.split`'s** of the weight's words `E`. -/
theorem splitS_toNat (hF : ConstsOk env F b2 md) {c : ℕ → Sym} {E : ℕ → ℕ}
    (hc : ∀ j < 3, ((c j).eval env).toNat = E j) {k m : ℕ} (hk : k < 3) (hm : m < 3) :
    ((splitS b2 md c k m).eval env).toNat = F.split E k m := by
  rw [splitS_toNat' hF (C := fun j ↦ (c j).eval env) (fun j _ ↦ rfl) hk hm]
  exact split_congr F hc hm

end

end

/-! ## The folded entry's words -/

public section

/-- `add_mul` of a word by three words adds their product. -/
private theorem wordsAt_addMul1 {a : ℕ} (ha : a < 2 ^ 64) {b : ℕ → ℕ} (hb : Words 3 b)
    {acc : ℕ → ℕ} :
    wordsAt 4 (addMul 1 3 (fun _ ↦ a) b acc) x = wordsAt 4 acc x + bitsAt 64 a x * wordsAt 3 b x := by
  rw [wordsAt_addMul (by norm_num) (fun _ _ ↦ ha) hb, wordsAt_one]

/-- `add_split` adds `Σ_k a_k·sp_k`. -/
private theorem wordsAt_addSplit {a : ℕ → ℕ} {sp : ℕ → ℕ → ℕ} (ha : ∀ k < 3, a k < 2 ^ 64)
    (hsp : ∀ k < 3, Words 3 (sp k)) (acc : ℕ → ℕ) :
    wordsAt 4 (PowerField.addSplit acc a sp) x = wordsAt 4 acc x +
      (bitsAt 64 (a 0) x * wordsAt 3 (sp 0) x + bitsAt 64 (a 1) x * wordsAt 3 (sp 1) x +
        bitsAt 64 (a 2) x * wordsAt 3 (sp 2) x) := by
  simp only [PowerField.addSplit, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons,
    List.foldl_nil]
  rw [wordsAt_addMul1 (ha 2 (by omega)) (hsp 2 (by omega)),
    wordsAt_addMul1 (ha 1 (by omega)) (hsp 1 (by omega)),
    wordsAt_addMul1 (ha 0 (by omega)) (hsp 0 (by omega))]
  ring

private theorem words_addSplit {acc a : ℕ → ℕ} {sp : ℕ → ℕ → ℕ} (hacc : Words 4 acc)
    (ha : ∀ k < 3, a k < 2 ^ 64) (hsp : ∀ k < 3, Words 3 (sp k)) :
    Words 4 (PowerField.addSplit acc a sp) := by
  unfold PowerField.addSplit
  exact foldl_range_induct (Words 4) 3 _
    (fun acc k hk h ↦ words_addMul (fun _ _ ↦ ha k hk) (hsp k hk) h) acc hacc

/-- The model's sum of the rows' `add_split`s from zero. -/
private theorem prod_words {N : ℕ} {a : ℕ → ℕ → ℕ} {sp : ℕ → ℕ → ℕ → ℕ}
    (ha : ∀ b < N, ∀ k < 3, a b k < 2 ^ 64) (hsp : ∀ b < N, ∀ k < 3, Words 3 (sp b k)) :
    Words 4 ((List.range N).foldl (fun acc b ↦ PowerField.addSplit acc (a b) (sp b)) fun _ ↦ 0) ∧
      wordsAt 4 ((List.range N).foldl (fun acc b ↦ PowerField.addSplit acc (a b) (sp b))
        fun _ ↦ 0) x =
        ∑ b ∈ Finset.range N, wordsAt 4 (PowerField.addSplit (fun _ ↦ 0) (a b) (sp b)) x := by
  induction N with
  | zero => exact ⟨fun _ _ ↦ Nat.two_pow_pos _, by simp [wordsAt_zero_words]⟩
  | succ N ih =>
    obtain ⟨hw, hv⟩ := ih (fun b hb ↦ ha b (by omega)) (fun b hb ↦ hsp b (by omega))
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨words_addSplit hw (ha N (by omega)) (hsp N (by omega)), ?_⟩
    rw [wordsAt_addSplit (ha N (by omega)) (hsp N (by omega)), hv, Finset.sum_range_succ,
      wordsAt_addSplit (ha N (by omega)) (hsp N (by omega)) (fun _ ↦ 0), wordsAt_zero_words,
      zero_add]

/-- **The carried sum of the rows' products is the model's sum of their `add_split`s**, word by
word. -/
theorem carry_sumRows (N : ℕ) (A : ℕ → ℕ → BitVec 64) (SP : ℕ → ℕ → ℕ → BitVec 64) :
    ∀ j < 4, (carry 3 (sumRows N fun b ↦ splitSum (A b) (SP b)) j).toNat =
      (List.range N).foldl (fun acc b ↦ PowerField.addSplit acc (fun k ↦ (A b k).toNat)
        (fun k j ↦ (SP b k j).toNat)) (fun _ ↦ 0) j := by
  have hw := prod_words (N := N) (a := fun b k ↦ (A b k).toNat) (sp := fun b k j ↦ (SP b k j).toNat)
    (fun b _ k _ ↦ (A b k).isLt) (fun b _ k _ ↦ words_toNat 3 (SP b k))
  refine wordsAt_X_inj (words_toNat 4 _) hw.1 ?_
  rw [hw.2, ← wordsPoly_eq_wordsAt, wordsPoly_carry 3]
  simp only [toPoly_sumRows, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← wordsPoly_carry 3, wordsPoly_eq_wordsAt]
  exact wordsAt_congr (carry_splitSum (A b) (SP b)).2 x

variable [Kraken.Labels] {env : Env} {F : PowerField} {b2 : Sym} {md : ℕ → Sym}

/-- What `foldS` evaluates to. -/
theorem eval_foldS {N : ℕ} {l : ℕ → Sym} {r : ℕ → ℕ → Sym} {sp : ℕ → ℕ → ℕ → Sym}
    {A : ℕ → ℕ → BitVec 64} {SP : ℕ → ℕ → ℕ → BitVec 64}
    (hA : ∀ b k, (l k).eval env ^^^ (r b k).eval env = A b k)
    (hSP : ∀ b k m, (sp b k m).eval env = SP b k m) {k : ℕ} (hk : k < 3) :
    (foldS N b2 md l r sp k).eval env = (l k).eval env ^^^
      reduceLane (b2.eval env) (fun k ↦ (md k).eval env)
        (carry 3 (sumRows N fun b ↦ splitSum (A b) (SP b))) k := by
  have hs : ∀ b op, (op = .clmul ∨ op = .clmulhi) → ∀ m,
      (prodS (fun k ↦ xorS (l k) (r b k)) (sp b) op m).eval env = half op (splitSum (A b) (SP b) m) :=
    fun b op hop m ↦ eval_prodS hop (fun k _ ↦ (eval_xorS _ _).trans (hA b k)) (fun k _ ↦ hSP b k m)
  have hr : ∀ op, (op = .clmul ∨ op = .clmulhi) → ∀ m < 3,
      (rowsS N (fun b ↦ prodS (fun k ↦ xorS (l k) (r b k)) (sp b)) op m).eval env =
        half op (sumRows N (fun b ↦ splitSum (A b) (SP b)) m) := by
    intro op hop m _
    apply eval_rowsS
    intro b _
    exact hs b op hop m
  have hP : ∀ j ≤ 3, (carryS (rowsS N fun b ↦ prodS (fun k ↦ xorS (l k) (r b k))
      (sp b)) j).eval env = carry 3 (sumRows N fun b ↦ splitSum (A b) (SP b)) j := by
    intro j _
    apply eval_carryS
    exact hr
  rw [foldS, eval_xorS, eval_reduceS (md := md) hP hk]

omit [Kraken.Labels] in
/-- The model's carried sum of the rows' products, from words of the same numbers. -/
theorem carry_rows_model {N : ℕ} {A : ℕ → ℕ → BitVec 64} {SP : ℕ → ℕ → ℕ → BitVec 64}
    {L : ℕ → ℕ} {R E : ℕ → ℕ → ℕ} (hA : ∀ b < N, ∀ k < 3, (A b k).toNat = add L (R b) k)
    (hSP : ∀ b < N, ∀ k < 3, ∀ m < 3, (SP b k m).toNat = F.split (E b) k m) {j : ℕ} (hj : j < 4) :
    (carry 3 (sumRows N fun b ↦ splitSum (A b) (SP b)) j).toNat =
      (List.range N).foldl (fun acc b ↦ PowerField.addSplit acc (add L (R b)) (F.split (E b)))
        (fun _ ↦ 0) j := by
  rw [carry_sumRows N A SP j hj]
  exact congrFun (foldl_range_congr N (fun acc b hb ↦ addSplit_congr (hA b hb) (hSP b hb)) _) j

/-- **Word `k` of a folded entry is `PowerField.foldRowPortable`'s**: `lo[j] + reduce4` of the
rows' `add_split`s, on the words' numbers; `l` the entry of `lo`, `r b` the other rows', `sp b`
their weights' split constants, `F.split (E b)`'s words. -/
theorem foldS_toNat (hF : ConstsOk env F b2 md) {N : ℕ} {l : ℕ → Sym} {r : ℕ → ℕ → Sym}
    {sp : ℕ → ℕ → ℕ → Sym} {L : ℕ → ℕ} {R E : ℕ → ℕ → ℕ}
    (hl : ∀ k < 3, ((l k).eval env).toNat = L k)
    (hr : ∀ b < N, ∀ k < 3, ((r b k).eval env).toNat = R b k)
    (hsp : ∀ b < N, ∀ k < 3, ∀ m < 3, ((sp b k m).eval env).toNat = F.split (E b) k m)
    {k : ℕ} (hk : k < 3) :
    ((foldS N b2 md l r sp k).eval env).toNat =
      add L (F.reduce4 ((List.range N).foldl (fun acc b ↦
        PowerField.addSplit acc (add L (R b)) (F.split (E b))) fun _ ↦ 0)) k := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ → BitVec 64, ∀ b k, (l k).eval env ^^^ (r b k).eval env = A b k :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨SP, hSP⟩ : ∃ SP : ℕ → ℕ → ℕ → BitVec 64, ∀ b k m, (sp b k m).eval env = SP b k m :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hprod := fun j (hj : j ≤ 3) ↦ carry_rows_model (F := F) (N := N) (A := A) (SP := SP) (L := L)
    (R := R) (E := E) (fun b hb k hk ↦ by rw [← hA, BitVec.toNat_xor, hl k hk, hr b hb k hk]; rfl)
    (fun b hb k hk m hm ↦ by rw [← hSP]; exact hsp b hb k hk m hm) (show j < 4 by omega)
  rw [eval_foldS hA hSP hk, BitVec.toNat_xor, hl k hk, reduceLane_toNat F hF.b2 hF.md _ hk,
    reduce4_congr F hprod hk]
  rfl

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
