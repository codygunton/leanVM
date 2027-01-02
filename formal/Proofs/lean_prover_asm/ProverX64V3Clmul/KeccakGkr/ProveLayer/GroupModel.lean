module

public import ProverAsm.Model.KeccakGkr.Callees.BucketSums

/-!
# `Groups::new`, step by step

- `cntF ds n`: the counts after the first `n` positions; `cntF_le`: at most `n`;
- `mixF ds k`: the prefix sums up to `k`, the counts past it; `mixF_succ`, `mixF_all`: after `256` steps, `startsOf`;
- `ordF ds n`: `order` and the next slots after the first `n` positions; `ordF_next`: the next slot of position `n` is below `1600`; `ordF_all`: after all, `orderOf`;
- `startsOf_le`: a start is at most `1600`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open ProverAsm.Model.KeccakGkr.Callees LeanVM.Parameters LeanVM.Prover.KeccakGkr
open LeanVM.Protocol.Verifier (keccakBits)

@[expose] public section

/-- The counts at `v + 1` after the positions below `n`. -/
def cntF (ds : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := (List.range n).foldl (fun st p ↦ Function.update st (ds p + 1) (st (ds p + 1) + 1)) fun _ ↦ 0

/-- The counts with the sums up to `k`. -/
def mixF (ds : ℕ → ℕ) (k w : ℕ) : ℕ := if w ≤ k then startsOf ds w else cntF ds keccakBits w

/-- `order` and the next slots after the positions below `n`. -/
def ordF (ds : ℕ → ℕ) (n : ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  (List.range n).foldl (fun (st : (ℕ → ℕ) × (ℕ → ℕ)) p ↦ (Function.update st.1 (st.2 (ds p)) p, Function.update st.2 (ds p) (st.2 (ds p) + 1))) (fun _ ↦ 0, startsOf ds)

end

public section

theorem bits1600 : keccakBits = 1600 := rfl

variable (ds : ℕ → ℕ)

theorem cntF_zero : cntF ds 0 = fun _ ↦ 0 := rfl

theorem cntF_succ (n : ℕ) : cntF ds (n + 1) = Function.update (cntF ds n) (ds n + 1) (cntF ds n (ds n + 1) + 1) := by
  unfold cntF
  rw [List.range_succ, List.foldl_append]
  rfl

theorem cntF_le (n w : ℕ) : cntF ds n w ≤ n := by
  unfold cntF
  rw [counts_eq]
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

theorem cntF_z (n : ℕ) : cntF ds n 0 = 0 := by
  unfold cntF
  rw [counts_eq]
  simp

theorem cntF_digit (w : ℕ) : cntF ds keccakBits (w + 1) = (withDigit ds keccakBits w).length := by
  unfold cntF withDigit
  rw [counts_eq]
  congr 2

theorem startsOf_z : startsOf ds 0 = 0 := by rw [startsOf_eq ds (by decide)]; rfl

theorem total (n : ℕ) : ∑ u ∈ Finset.range 256, (withDigit ds n u).length ≤ n := by
  induction n with
  | zero => simp [withDigit]
  | succ n ih =>
    simp only [withDigit_succ, List.length_append, Finset.sum_add_distrib]
    have : ∑ u ∈ Finset.range 256, (if ds n = u then [n] else []).length ≤ 1 := by
      rw [Finset.sum_congr rfl fun u _ ↦ show (if ds n = u then [n] else []).length = if ds n = u then 1 else 0 by split <;> rfl, Finset.sum_ite_eq]
      split <;> omega
    omega

theorem startsOf_le {w : ℕ} (hw : w ≤ 256) : startsOf ds w ≤ 1600 := by
  refine (startsOf_mono ds hw (Nat.le_refl _)).trans ?_
  rw [startsOf_eq ds (Nat.le_refl _)]
  exact (total ds keccakBits).trans (Nat.le_of_eq bits1600)

theorem mixF_zero : mixF ds 0 = cntF ds keccakBits := by
  funext w
  unfold mixF
  split
  · next h =>
    obtain rfl : w = 0 := by omega
    rw [startsOf_z, cntF_z]
  · rfl

/-- The step of the sums at `w + 1`. -/
theorem startsOf_step {w : ℕ} (hw : w < 256) : startsOf ds (w + 1) = cntF ds keccakBits (w + 1) + startsOf ds w := by rw [startsOf_succ ds hw, cntF_digit, Nat.add_comm]

theorem mixF_all {w : ℕ} (hw : w < 257) : mixF ds 256 w = startsOf ds w := by
  unfold mixF
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show w ≤ 256 by omega))]

theorem ordF_zero : ordF ds 0 = (fun _ ↦ 0, startsOf ds) := rfl

theorem ordF_succ (n : ℕ) : ordF ds (n + 1) = (Function.update (ordF ds n).1 ((ordF ds n).2 (ds n)) n, Function.update (ordF ds n).2 (ds n) ((ordF ds n).2 (ds n) + 1)) := by
  conv => lhs; unfold ordF
  rw [List.range_succ, List.foldl_append]
  rfl

theorem ordF_all : (ordF ds keccakBits).1 = ProverAsm.Model.KeccakGkr.Callees.orderOf ds := rfl

variable {ds}

/-- **The next slot is a slot of `order`.** -/
theorem ordF_next (hds : ∀ p, ds p < 256) {n : ℕ} (hn : n < 1600) : (ordF ds n).2 (ds n) < 1600 := by
  have h1 := (sortInv_foldl ds hds n (bits1600 ▸ Nat.le_of_lt hn) (ds n) (hds n)).1
  have h2 : (ordF ds n).2 (ds n) = startsOf ds (ds n) + (withDigit ds n (ds n)).length := h1
  have h3 := startsOf_succ ds (hds n)
  have h4 := startsOf_le ds (w := ds n + 1) (hds n)
  have h5 := withDigit_length_mono ds (show n + 1 ≤ keccakBits from bits1600 ▸ hn) (ds n)
  rw [withDigit_succ, List.length_append, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h5
  simp only [List.length_singleton] at h5
  omega

theorem ordF_le (hds : ∀ p, ds p < 256) (n : ℕ) (hn : n ≤ 1600) (v : ℕ) (hv : v ≤ 256) : (ordF ds n).2 v ≤ 1600 := by
  induction n generalizing v with
  | zero => rw [ordF_zero]; dsimp only; exact startsOf_le ds hv
  | succ n ih =>
    rw [ordF_succ]
    show (Function.update (ordF ds n).2 (ds n) ((ordF ds n).2 (ds n) + 1) : ℕ → ℕ) v ≤ 1600
    rw [Function.update_apply]
    split
    · exact ordF_next hds hn
    · exact ih (Nat.le_of_succ_le hn) v hv

/-- An entry of `order` is a position. -/
theorem ordF_pos (n : ℕ) (hn : n ≤ 1600) (v : ℕ) : (ordF ds n).1 v < 1600 := by
  induction n with
  | zero => rw [ordF_zero]; exact (by decide : (0 : ℕ) < 1600)
  | succ n ih =>
    rw [ordF_succ]
    show (Function.update (ordF ds n).1 ((ordF ds n).2 (ds n)) n : ℕ → ℕ) v < 1600
    rw [Function.update_apply]
    split
    · exact hn
    · exact ih (Nat.le_of_succ_le hn)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
