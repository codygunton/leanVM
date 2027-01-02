module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Model
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Link
public import ProverAsm.Model.KeccakGkr.Open.Sumcheck

/-!
# The rows of a round and the specification's state

The state of the rounds over the step has two pairs of tables. The code keeps them as rows of four elements (`StepState.rows`), and folds a row at a time.

- `Shaped`, `openSteps_shape`: the two pairs, `2^(nv - r)` entries each after `r` rounds;
- `rows_at`: element `k` of row `t`;
- `fold_row`, `fold_sums`: the rows that the code makes of old ones are the next state's, and the sums over them its next message.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open ProverAsm.Model.KeccakGkr (row4 rowsAndSums rowsAndSums_congr rowsAndSums_sums foldPairsA_size interp interp_fold)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState openSteps_split)
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- **The state has two pairs of tables** of `N` entries. -/
def Shaped (N : Nat) (st : OpenState) : Prop := ∃ A0 A1 B0 B1 : Array E, st = ⟨1, [(A0, B0), (A1, B1)]⟩ ∧ A0.size = N ∧ A1.size = N ∧ B0.size = N ∧ B1.size = N

end

public section

variable {i : OpenInput} {r : Nat} {sp sp' : Sponge} {pf pf' : List UInt8} {x : StepState}

theorem Shaped.fold {n : Nat} {st : OpenState} (h : Shaped (2 * n) st) (ch : E) : Shaped n (openFold st ch) := by
  obtain ⟨A0, A1, B0, B1, rfl, h1, h2, h3, h4⟩ := h
  exact ⟨foldPairsA ch A0, foldPairsA ch A1, foldPairsA ch B0, foldPairsA ch B1, rfl, by rw [foldPairsA_size]; omega, by rw [foldPairsA_size]; omega, by rw [foldPairsA_size]; omega, by rw [foldPairsA_size]; omega⟩

/-- **The state after `r` rounds.** -/
theorem openSteps_shape (he : i.eq.size = 2 ^ (i.P + 4)) : ∀ {r : Nat} {x : StepState} {sp' : Sponge} {pf' : List UInt8}, r ≤ i.P + 4 → drive (i.openSteps r) sp pf = some (x, sp', pf') → Shaped (2 ^ (i.P + 4 - r)) x.st
  | 0, x, sp', pf', _, h => by
    cases h
    exact ⟨_, _, _, _, rfl, by simp, he, by simp [stepSums], by simp⟩
  | r + 1, x, sp', pf', hr, h => by
    have h0 := h
    rw [openSteps_split, drive_bind] at h0
    obtain ⟨⟨y, sp1, pf1⟩, h1, -⟩ := Option.bind_eq_some_iff.1 h0
    have h2 := openSteps_next h1
    rw [h] at h2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h2)
    have := openSteps_shape he (by omega) h1
    rw [show i.P + 4 - r = i.P + 4 - (r + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm] at this
    exact this.fold _

theorem flat4 {f : Nat → List E} (hf : ∀ t, (f t).length = 4) : ∀ {n t k : Nat}, t < n → k < 4 → ((List.range n).flatMap f).getD (4 * t + k) 0 = (f t).getD k 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, k, h, hk => by
    have hl : ((List.range n).flatMap f).length = 4 * n := by simp [List.length_flatMap, hf, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact flat4 hf h hk
    · rw [List.getD_append_right _ _ _ _ (by omega), hl]
      exact congrArg (fun u ↦ (f t).getD u 0) (by omega)

/-- **Element `k` of row `t`.** -/
theorem rows_at {A0 A1 B0 B1 : Array E} (hx : x.st = ⟨1, [(A0, B0), (A1, B1)]⟩) {n t k : Nat} (ht : t < n) (hk : k < 4) : (x.rows n).getD (4 * t + k) 0 = (row4 A0 A1 B0 B1 t)[k] := by
  unfold StepState.rows
  rw [flat4 (fun _ ↦ rfl) ht hk, hx]
  interval_cases k <;> rfl

/-- **A new row** is two old ones, folded at the challenge. -/
theorem fold_row {m : Nat} {ch : E} {A0 A1 B0 B1 : Array E} (hx : x.st = ⟨1, [(A0, B0), (A1, B1)]⟩) (h0 : A0.size = 2 ^ (m + 1)) (h1 : A1.size = 2 ^ (m + 1)) (h2 : B0.size = 2 ^ (m + 1)) (h3 : B1.size = 2 ^ (m + 1)) {t : Nat} (ht : t < 2 ^ m) :
    (Vector.ofFn fun k : Fin 4 ↦ interp ((x.rows (2 ^ (m + 1))).getD (4 * (2 * t) + k.val) 0) ((x.rows (2 ^ (m + 1))).getD (4 * (2 * t + 1) + k.val) 0) ch) =
      row4 (foldPairsA ch A0) (foldPairsA ch A1) (foldPairsA ch B0) (foldPairsA ch B1) t := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  ext k hk
  rw [Vector.getElem_ofFn, rows_at hx (by omega) hk, rows_at hx (by omega) hk]
  interval_cases k
  · exact interp_fold A0 m h0 ch t
  · exact interp_fold A1 m h1 ch t
  · exact interp_fold B0 m h2 ch t
  · exact interp_fold B1 m h3 ch t

/-- **The sums over the new rows are the next message's values** at zero and at infinity. -/
theorem fold_sums {m : Nat} {ch : E} {row : ℕ → Vector E 4} (hs : Shaped (2 ^ (m + 1)) x.st) (hm : 1 ≤ m)
    (hr : ∀ t < 2 ^ m, row t = Vector.ofFn fun k : Fin 4 ↦ interp ((x.rows (2 ^ (m + 1))).getD (4 * (2 * t) + k.val) 0) ((x.rows (2 ^ (m + 1))).getD (4 * (2 * t + 1) + k.val) 0) ch) :
    (rowsAndSums (2 ^ m) row).2 = (zeroOf (nextStep x ch).st, infOf (nextStep x ch).st) := by
  obtain ⟨A0, A1, B0, B1, hx, h0, h1, h2, h3⟩ := hs
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [rowsAndSums_congr fun t ht ↦ (hr t ht).trans (fold_row hx h0 h1 h2 h3 ht)]
  rw [rowsAndSums_sums _ _ _ _ ⟨m, rfl⟩ (by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm) (by rw [foldPairsA_size]; omega) (by rw [foldPairsA_size]; omega)]
  have e : (nextStep x ch).st = ⟨1, [(foldPairsA ch A0, foldPairsA ch B0), (foldPairsA ch A1, foldPairsA ch B1)]⟩ := by
    show openFold x.st ch = _
    rw [hx]; rfl
  rw [e]
  unfold zeroOf infOf
  simp only [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, List.head?_eq_getElem?]

/-- Element `k` of row `t` of the next state. -/
theorem next_at {m : Nat} {ch : E} (hs : Shaped (2 ^ (m + 1)) x.st) {t k : Nat} (ht : t < 2 ^ m) (hk : k < 4) :
    ((nextStep x ch).rows (2 ^ m)).getD (4 * t + k) 0 = interp ((x.rows (2 ^ (m + 1))).getD (4 * (2 * t) + k) 0) ((x.rows (2 ^ (m + 1))).getD (4 * (2 * t + 1) + k) 0) ch := by
  obtain ⟨A0, A1, B0, B1, hx, h0, h1, h2, h3⟩ := hs
  have e : (nextStep x ch).st = ⟨1, [(foldPairsA ch A0, foldPairsA ch B0), (foldPairsA ch A1, foldPairsA ch B1)]⟩ := by
    show openFold x.st ch = _
    rw [hx]; rfl
  rw [rows_at e ht hk, ← fold_row hx h0 h1 h2 h3 ht, Vector.getElem_ofFn]

end

#guard_axioms openSteps_shape
#guard_axioms fold_sums

end ProverX64V3Clmul.KeccakGkr.OpenFn
