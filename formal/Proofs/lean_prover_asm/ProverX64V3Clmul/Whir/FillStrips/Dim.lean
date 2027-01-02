module

public import ProverX64V3Clmul.Whir.FillStrips.Contract
public import ProverAsm.Model.Whir.Induce.Sparse

/-!
# The sparse transform's largest domain

`induce_basis_auto` takes the sparse arm at a level of `2^m` columns only where `m ≥ 12` and the level has more than `8 · 2^R` queries, `R` its rate exponent. By the
query table that is level 0 alone, at the rate exponents `1` to `3`, and the domain `2^(m + R)` has at most `2^27` positions: a stack of `2^30` at `R = 3`.

- `sparse_dim`: that, of any level of any ladder. `FillData.dim_le`: the field `dim` of `FillData.Fit`, for the caller of the first pass.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open LeanVM.Parameters.Whir ProverAsm.Model.Whir.Induce

@[expose] public section

/-- `log_msg_cols` at level `i`: the variables that the folds of the levels up to `i` leave. -/
def colsAt (μ : Nat) (ls : List Level) (i : Nat) : Nat := μ - ((ls.take (i + 1)).map (·.fold)).sum

/-- At every level of the ladder that takes the sparse arm, the domain's size is in its bounds. -/
def dimOk (μ ρ : Nat) : Bool := match ladder μ ρ with
  | none => true
  | some ls => (List.range ls.length).all fun i ↦ match ls[i]? with
    | none => true
    | some l => !induceUseNttHeuristic (colsAt μ ls i) l.logInvRate l.queries ||
      (decide (i = 0) && decide (1 ≤ l.logInvRate) && decide (l.logInvRate ≤ 3) && decide (colsAt μ ls i + l.logInvRate ≤ 27))

end

public section

theorem dimOk_all : ∀ μ < 31, ∀ ρ < 5, dimOk μ ρ = true := by decide +kernel

/-- **A level that takes the sparse arm** is the first, its message domain has at least `2^12` columns, and its code's domain at most `2^27` positions. `n` is the number of
its queries, or fewer. -/
theorem sparse_dim {μ ρ : Nat} {ls : List Level} (h : ladder μ ρ = some ls) {i : Nat} {l : Level} (hl : ls[i]? = some l) {n : Nat} (hn : n ≤ l.queries)
    (hs : induceUseNttHeuristic (colsAt μ ls i) l.logInvRate n = true) :
    i = 0 ∧ 12 ≤ colsAt μ ls i ∧ 1 ≤ l.logInvRate ∧ l.logInvRate ≤ 3 ∧ colsAt μ ls i + l.logInvRate ≤ 27 := by
  have ha : Admissible μ ρ := by
    unfold ladder at h
    split at h
    · assumption
    · cases h
  obtain ⟨-, h2, -, h4⟩ := ha
  have h2 : μ ≤ 30 := h2
  have hk := dimOk_all μ (by omega) ρ (by omega)
  simp only [dimOk, h] at hk
  have hi := List.all_eq_true.mp hk i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hl).1)
  simp only [induceUseNttHeuristic, Bool.and_eq_true, decide_eq_true_eq] at hs
  have h8 := Nat.lt_of_lt_of_le hs.2 hn
  simp only [hl, induceUseNttHeuristic, hs.1, h8, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact ⟨hi.1.1.1, hs.1, hi.1.1.2, hi.1.2, hi.2⟩

/-- **The first pass's domain**, for its caller: `2^k` rows of `2^10` columns and `2^R` replicas make the level's domain. -/
theorem FillData.dim_le {D : FillData} {μ ρ : Nat} {ls : List Level} (h : ladder μ ρ = some ls) {i : Nat} {l : Level} (hl : ls[i]? = some l) {n : Nat}
    (hn : n ≤ l.queries) (hs : induceUseNttHeuristic (colsAt μ ls i) l.logInvRate n = true) (hk : D.k + 10 = colsAt μ ls i) (hR : D.R = l.logInvRate) : D.dim ≤ 27 := by
  have := (sparse_dim h hl hn hs).2.2.2.2
  unfold FillData.dim
  omega

#guard_axioms sparse_dim
#guard_axioms FillData.dim_le

end

end ProverX64V3Clmul.Whir.FillStrips
