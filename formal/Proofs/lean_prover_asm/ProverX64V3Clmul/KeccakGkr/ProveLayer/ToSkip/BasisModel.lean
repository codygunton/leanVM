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

/-- **The steps of the elimination**, where `PowerBasis::new` succeeds. -/
theorem steps_of_some {z : F192} (h : (PowerBasis.new z).isSome) : ∃ cs : Nat → Nat → Column, cs 0 = initColumns z ∧ (∀ r < 192, ∃ p, pivot (cs r) r = some p ∧ cs (r + 1) = eliminate (swapCols (cs r) r p) r) ∧
    (List.range 192).foldl elimStep (some (initColumns z)) = some (cs 192) := by
  let f : Nat → Option (Nat → Column) := fun n ↦ (List.range n).foldl elimStep (some (initColumns z))
  have fs : ∀ n, f (n + 1) = elimStep (f n) n := fun n ↦ by
    show (List.range (n + 1)).foldl elimStep _ = _
    rw [List.range_succ, List.foldl_append]
    rfl
  have h0 : (f 192).isSome := by
    unfold PowerBasis.new at h
    rwa [Option.isSome_map] at h
  have hs : ∀ n ≤ 192, (f (192 - n)).isSome := by
    intro n
    induction n with
    | zero => exact fun _ ↦ h0
    | succ n ih =>
      intro hn
      have := ih (by omega)
      rw [show 192 - n = 192 - (n + 1) + 1 by omega, fs] at this
      cases e : f (192 - (n + 1)) with
      | none => rw [e] at this; cases this
      | some _ => rfl
  have get : ∀ n ≤ 192, f n = some ((f n).getD (initColumns z)) := fun n hn ↦ by
    have := hs (192 - n) (by omega)
    rw [show 192 - (192 - n) = n by omega] at this
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
    rw [hx]
    rfl
  refine ⟨fun n ↦ (f n).getD (initColumns z), rfl, fun r hr ↦ ?_, get 192 (Nat.le_refl _)⟩
  have h1 : f (r + 1) = (pivot ((f r).getD (initColumns z)) r).map fun p ↦ eliminate (swapCols ((f r).getD (initColumns z)) r p) r := by
    rw [fs]
    exact congrArg (elimStep · r) (get r (by omega))
  have h2 := hs (192 - (r + 1)) (by omega)
  rw [show 192 - (192 - (r + 1)) = r + 1 by omega, h1, Option.isSome_map] at h2
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h2
  refine ⟨p, hp, ?_⟩
  show (f (r + 1)).getD _ = _
  rw [h1, hp]
  rfl

/-- **A table of `to_poly`**, entry by entry as the code makes it. -/
theorem table_rec (cols : Nat → Column) (k : Nat) : table cols k 0 = (fun _ ↦ 0#64) ∧ ∀ b < 256, 0 < b → table cols k b = xorL (table cols k (b &&& (b - 1))) (cols (8 * k + ctz b)).2 := by
  let T : Nat → Nat → Limbs := fun n ↦ (List.range n).foldl (fun t m ↦ Function.update t (m + 1) (xorL (t ((m + 1) &&& (m + 1 - 1))) (cols (8 * k + ctz (m + 1))).2)) fun _ ↦ fun _ ↦ 0#64
  have hs : ∀ n, T (n + 1) = Function.update (T n) (n + 1) (xorL (T n ((n + 1) &&& (n + 1 - 1))) (cols (8 * k + ctz (n + 1))).2) := fun n ↦ by
    show (List.range (n + 1)).foldl _ _ = _
    rw [List.range_succ, List.foldl_append]
    rfl
  have h : ∀ n, T n 0 = (fun _ ↦ 0#64) ∧ ∀ b, 0 < b → b ≤ n → T n b = xorL (T n (b &&& (b - 1))) (cols (8 * k + ctz b)).2 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, fun b h1 h2 ↦ by omega⟩
    | succ n ih =>
      have hlt : ∀ b, 0 < b → b &&& (b - 1) < b := fun b hb ↦ Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
      rw [hs]
      refine ⟨(Function.update_of_ne (by omega) _ _).trans ih.1, fun b h1 h2 ↦ ?_⟩
      have h3 := hlt b h1
      rw [Function.update_of_ne (show b &&& (b - 1) ≠ n + 1 by omega)]
      by_cases e : b = n + 1
      · subst e
        rw [Function.update_self]
      · rw [Function.update_of_ne e]
        exact ih.2 b h1 (by omega)
  exact ⟨(h 255).1, fun b h1 h2 ↦ (h 255).2 b h2 (by omega)⟩

/-- The words of a table. -/
@[expose] def tbF (cols : Nat → Column) (k n : Nat) : Nat := (table cols k (n / 3) (n % 3)).toNat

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
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.steps_of_some
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.table_rec
