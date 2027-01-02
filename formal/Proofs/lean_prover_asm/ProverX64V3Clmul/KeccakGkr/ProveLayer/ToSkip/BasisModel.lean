module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Cuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunArr

/-!
# The columns of `PowerBasis::new` as an array of words

- `colF cols`: the words of the columns, six for each: the element's limbs, then the powers' (`cw`). `Arr.cols`: an array of columns from its columns;
- `init_col`: a column at the start, with the power `pw s b`;
- `pivot_of`, `mixE`: the pivot from a search, and the columns when the elimination of a row has done the first `j`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- Word `k` of a column. -/
def cw (c : Column) (k : Nat) : BitVec 64 := if k < 3 then c.1 k else c.2 (k - 3)

/-- The words of the columns. -/
def colF (cols : Nat → Column) (j : Nat) : Nat := (cw (cols (j / 6)) (j % 6)).toNat

/-- The powers of `s`, as the code makes them. -/
def pw (s : F192) : Nat → F192
  | 0 => oneF
  | n + 1 => mul (pw s n) s

/-- The columns when row `r` is eliminated from the first `j`. -/
def mixE (cols : Nat → Column) (r j b : Nat) : Column := if b < j then eliminate cols r b else cols b

end

public section

/-- **An array of columns from its columns**: each is as it was, or has its six words. -/
theorem Arr.cols {d d' : DataMem} {q : BitVec 64} {m n : Nat} {cols cols' : Nat → Column} (h : Arr 8 d q (6 * m) (colF cols))
    (hc : ∀ b < n, (b < m ∧ cols' b = cols b ∧ ∀ j < 48, d'.get? (q + BitVec.ofNat 64 (48 * b + j)) = d.get? (q + BitVec.ofNat 64 (48 * b + j))) ∨
      ∀ k < 6, WordAt d' (q + BitVec.ofNat 64 (48 * b) + BitVec.ofNat 64 (8 * k)) 8 (cw (cols' b) k).toNat) : Arr 8 d' q (6 * n) (colF cols') := fun i hi ↦ by
  have hb : i / 6 < n := by omega
  have hk : i % 6 < 6 := Nat.mod_lt _ (by decide)
  have e : 48 * (i / 6) + 8 * (i % 6) = 8 * i := by omega
  rcases hc _ hb with ⟨h1, h2, h3⟩ | h1
  · have := h i (by omega)
    unfold colF at this ⊢
    rw [h2]
    refine this.of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat, ← e, Nat.add_assoc]
    exact h3 _ (by omega)
  · have := h1 _ hk
    rwa [Prove.add_add_ofNat, e] at this

theorem cw_lo {c : Column} {k : Nat} (h : k < 3) : cw c k = c.1 k := ite_eq_left h
theorem cw_hi {c : Column} {k : Nat} (h : k < 3) : cw c (k + 3) = c.2 k := by unfold cw; rw [ite_eq_right (by omega), Nat.add_sub_cancel]

/-- **A column at the start.** -/
theorem init_col (s : F192) {b : Nat} (hb : b < 192) : initColumns s b = (toLimbs (pw s b), unitL b) := by
  have h : ∀ n, (List.range n).foldl (fun (st : (ℕ → Column) × F192) b ↦ (Function.update st.1 b (toLimbs st.2, unitL b), mul st.2 s)) (fun _ ↦ (fun _ ↦ 0#64, fun _ ↦ 0#64), oneF) =
      (fun b ↦ if b < n then (toLimbs (pw s b), unitL b) else (fun _ ↦ 0#64, fun _ ↦ 0#64), pw s n) := by
    intro n
    induction n with
    | zero => simp [pw]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      refine Prod.ext (funext fun b ↦ ?_) rfl
      simp only
      by_cases e : b = n
      · subst e; simp
      · rw [Function.update_of_ne e]
        by_cases h1 : b < n
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
  unfold initColumns
  rw [h 192]
  exact ite_eq_left hb

/-- **The pivot from a search.** -/
theorem pivot_spec {cols : Nat → Column} {r p : Nat} (h : pivot cols r = some p) : bitL (cols p).1 r = true ∧ r ≤ p ∧ p < 192 ∧ ∀ b, r ≤ b → b < p → bitL (cols b).1 r = false := by
  unfold pivot at h
  rw [List.find?_range'_eq_some] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.mem_range'_1] at h2
  exact ⟨h1, h2.1, by omega, fun b h4 h5 ↦ by simpa using h3 b h4 h5⟩

theorem mixE_zero (cols : Nat → Column) (r : Nat) : mixE cols r 0 = cols := funext fun _ ↦ ite_eq_right (Nat.not_lt_zero _)

theorem mixE_all (cols : Nat → Column) (r : Nat) {b n : Nat} (h : b < n) : mixE cols r n b = eliminate cols r b := ite_eq_left h

/-- A word of a column after the elimination. -/
theorem cw_eliminate (cols : Nat → Column) (r b k : Nat) :
    cw (eliminate cols r b) k = cw (cols b) k ^^^ (cw (cols r) k &&& (0#64 - ((((cols b).1 (r / 64)) >>> (r % 64)) &&& if b ≠ r then 1#64 else 0#64))) := by
  unfold cw
  by_cases h : k < 3 <;> simp only [h, ite_true, ite_false] <;> rfl

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Arr.cols
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.init_col
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.pivot_spec
