module

public import ProverX64V3Clmul.Whir.RunReplica.Start

/-!
# `run_replica`: the plan in memory

- `step_eq`: step `j` of replica `rep` is step `rep * k + j` of all. `ends_words`: its range in `plan`. `plan_words`: an entry's two words.
- `blk_le`: a block lies in the tile.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips
open ProverX64V3Clmul.Whir.ChunkWalk (wordAt_of_bytes wordBytes_get length_wordBytes kBytes_get length_kBytes flatMap_eq_range flat_get)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- The blocks of step `j` of replica `rep`. -/
abbrev bls (D : SumData) (rep j : Nat) : List (Nat × K) := (D.plans.getD rep []).getD j []

/-- The first entry of step `j` of replica `rep`. -/
abbrev fst (D : SumData) (rep j : Nat) : Nat := D.first (rep * D.k + j)

end

public section

/-- An entry of a flattened list. -/
theorem flatten_at {α : Type} (l : List (List α)) (d : α) {s i : Nat} (hs : s < l.length) (hi : i < (l.getD s []).length) :
    ((l.take s).map List.length).sum + i < l.flatten.length ∧ l.flatten.getD (((l.take s).map List.length).sum + i) d = (l.getD s []).getD i d := by
  have hg : l.getD s [] = l[s] := List.getD_eq_getElem _ _ hs
  have e : l.flatten = (l.take s).flatten ++ (l[s] ++ (l.drop (s + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop s l, List.drop_eq_getElem_cons hs]
    rw [List.flatten_append, List.flatten_cons]
  have hl : (l.take s).flatten.length = ((l.take s).map List.length).sum := List.length_flatten
  rw [hg] at hi ⊢
  refine ⟨by rw [e, List.length_append, List.length_append, hl]; omega, ?_⟩
  rw [e, List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left, List.getD_append _ _ _ _ hi]

variable {D : SumData} {c rep j i : Nat}

/-- **A replica's step among all steps.** -/
theorem step_eq (f : D.Fit) (hr : rep < 2 ^ D.R) (hj : j < D.k) : rep * D.k + j < D.steps.length ∧ D.steps.getD (rep * D.k + j) [] = bls D rep j := by
  have hl : rep < D.plans.length := by rw [f.plans.1]; exact hr
  have hg : D.plans.getD rep [] = D.plans[rep] := List.getD_eq_getElem _ _ hl
  have h1 := flatten_at D.plans [] (s := rep) (i := j) hl (by rw [hg, f.plans.2 _ (List.getElem_mem hl)]; exact hj)
  have e : ((D.plans.take rep).map List.length).sum = rep * D.k := by
    rw [← List.length_flatten, flatten_length fun p hp ↦ f.plans.2 p (List.mem_of_mem_take hp), List.length_take, Nat.min_eq_left (by omega)]
  rw [e] at h1
  exact h1

/-- The next step's first entry. -/
theorem fst_succ (f : D.Fit) (hr : rep < 2 ^ D.R) (hj : j < D.k) : fst D rep (j + 1) = fst D rep j + (bls D rep j).length := by
  obtain ⟨h1, h2⟩ := step_eq f hr hj
  rw [← h2, List.getD_eq_getElem _ _ h1]
  show ((D.steps.take (rep * D.k + j + 1)).map List.length).sum = ((D.steps.take (rep * D.k + j)).map List.length).sum + _
  rw [List.take_add_one, List.getElem?_eq_getElem h1, List.map_append, List.sum_append]
  rfl

/-- The steps' entries lie in `plan`. -/
theorem first_le (D : SumData) (s : Nat) : D.first s ≤ D.steps.flatten.length := by
  rw [SumData.first, ← List.length_flatten]
  conv_rhs => rw [← List.take_append_drop s D.steps, List.flatten_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **An entry of `plan`** is the step's block. -/
theorem entry_eq (f : D.Fit) (hr : rep < 2 ^ D.R) (hj : j < D.k) (hi : i < (bls D rep j).length) :
    fst D rep j + i < D.steps.flatten.length ∧ D.steps.flatten.getD (fst D rep j + i) (0, 0) = (bls D rep j).getD i (0, 0) := by
  obtain ⟨h1, h2⟩ := step_eq f hr hj
  have := flatten_at D.steps (0, 0) (s := rep * D.k + j) (i := i) h1 (by rw [h2]; exact hi)
  rw [h2] at this
  exact this

theorem planBytes_length (D : SumData) : (planBytes D).length = 16 * D.steps.flatten.length := by
  unfold planBytes
  generalize D.steps.flatten = l
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, List.length_append, length_wordBytes, length_kBytes, ih, List.length_cons]; omega

/-- **The two words of an entry.** -/
theorem plan_words {d : DataMem} {a : BitVec 64} (h : BytesAt d a (planBytes D)) {n : Nat} (hn : n < D.steps.flatten.length) :
    WordAt d (a + BitVec.ofNat 64 (16 * n)) 8 (BitVec.ofNat 64 (D.steps.flatten.getD n (0, 0)).1).toNat ∧
      WordAt d (a + BitVec.ofNat 64 (16 * n + 8)) 8 (D.steps.flatten.getD n (0, 0)).2.lane.toBitVec.toNat := by
  have hf : ∀ bt : Nat × K, (wordBytes bt.1.toUInt64 ++ bt.2.toBytes).length = 16 := fun bt ↦ by rw [List.length_append, length_wordBytes, length_kBytes]
  have hL := planBytes_length D
  have hb : ∀ o < 16, d.get? (a + BitVec.ofNat 64 (16 * n + o)) =
      some ((wordBytes (D.steps.flatten.getD n (0, 0)).1.toUInt64 ++ (D.steps.flatten.getD n (0, 0)).2.toBytes).getD o 0) := fun o ho ↦ by
    have hi : 16 * n + o < (planBytes D).length := by rw [hL]; omega
    rw [h _ hi, ← List.getD_eq_getElem (d := 0)]
    unfold planBytes
    rw [flatMap_eq_range _ (0, 0), flat_get _ 16 (fun _ ↦ hf _) _ n hn o ho]
  constructor
  · refine wordAt_of_bytes fun i hi ↦ ?_
    rw [add_ofNat_add, hb i (by omega), List.getD_append _ _ _ _ (by rw [length_wordBytes]; exact hi), wordBytes_get _ hi]
    rfl
  · refine wordAt_of_bytes fun i hi ↦ ?_
    rw [add_ofNat_add, Nat.add_assoc, hb (8 + i) (by omega), List.getD_append_right _ _ _ _ (by rw [length_wordBytes]; omega), length_wordBytes,
      Nat.add_sub_cancel_left, kBytes_get _ hi]

/-- **A block lies in the tile.** -/
theorem blk_le (f : D.Fit) (hr : rep < 2 ^ D.R) (hj : j < D.k) (hi : i < (bls D rep j).length) :
    (((bls D rep j).getD i (0, 0)).1 + 1) * len j ≤ D.rows * 16 := by
  have h1 := f.blocks rep hr j hj ((bls D rep j).getD i (0, 0)) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  have e : D.rows * 16 = 2 ^ (D.k - (j + 1)) * len j := by
    show 2 ^ D.k * 16 = 2 ^ (D.k - (j + 1)) * (2 * (2 ^ j * 16))
    rw [show 2 ^ D.k = 2 ^ (D.k - (j + 1)) * (2 * 2 ^ j) by rw [← pow_succ', ← pow_add]; congr 1; omega]
    ring
  rw [e]
  exact Nat.mul_le_mul_right _ h1

end

end ProverX64V3Clmul.Whir.RunReplica
