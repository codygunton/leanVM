module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsStart
import ProverX64V3Clmul.Execute.ExecOnce.Glue2

/-!
# `Plan::new`'s `hint_streams` in the model: its length and its ids

- `number_len`: a part has an id for each of its hints;
- `rename_fold`, `renumber_ids`: a part renumbered adds its ids, each `u32::MAX` or a stream's number;
- `model_ids`: so after `t` parts; `parts_len`: all the parts' ids are the map's hints.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.Execute

public section

private theorem number_len_fold : ∀ (l : List RHint) (st : List (String × Nat) × List Nat × Bool),
    (l.foldl numberStep st).2.1.length = st.2.1.length + l.length
  | [], _ => rfl
  | a :: l, st => by
    have h : (numberStep st a).2.1.length = st.2.1.length + 1 := by
      obtain ⟨names, ids, printing⟩ := st
      unfold numberStep
      cases a.streamName <;> simp
    rw [List.foldl_cons, number_len_fold l, h, List.length_cons]
    omega

/-- **A part has an id for each of its hints.** -/
theorem number_len (l : List RHint) : (numberTask l).2.1.length = l.length :=
  (number_len_fold l ([], [], false)).trans (Nat.zero_add _)

variable {wit : List (String × List (List LeanVM.Parameters.E))}

private theorem rename_step (st : List String × List Stream × List Nat × List Nat) (p : String × Nat)
    (h : ∀ w ∈ st.2.2.2, w < st.1.length) :
    st.1.length ≤ (renameStep wit st p).1.length ∧
      (renameStep wit st p).2.2.2.length = st.2.2.2.length + 1 ∧
      ∀ w ∈ (renameStep wit st p).2.2.2, w < (renameStep wit st p).1.length := by
  obtain ⟨sn, str, pops, gl⟩ := st
  obtain ⟨name, n⟩ := p
  dsimp only at h
  have hle : sn.findIdx (· == name) ≤ sn.length := List.findIdx_le_length
  unfold renameStep
  dsimp only
  by_cases hs : sn.findIdx (· == name) < sn.length
  · simp only [ite_eq_left hs, List.length_append, List.length_singleton]
    refine ⟨Nat.le_refl _, trivial, fun w hw ↦ ?_⟩
    rcases List.mem_append.mp hw with hw | hw
    · exact h w hw
    · exact List.mem_singleton.mp hw ▸ hs
  · simp only [ite_eq_right hs, List.length_append, List.length_singleton]
    refine ⟨Nat.le_succ _, trivial, fun w hw ↦ ?_⟩
    rcases List.mem_append.mp hw with hw | hw
    · exact Nat.lt_succ_of_lt (h w hw)
    · exact List.mem_singleton.mp hw ▸ Nat.lt_succ_of_le hle

private theorem rename_fold : ∀ (ns : List (String × Nat)) (st : List String × List Stream × List Nat × List Nat),
    (∀ w ∈ st.2.2.2, w < st.1.length) →
    st.1.length ≤ (ns.foldl (renameStep wit) st).1.length ∧
      (ns.foldl (renameStep wit) st).2.2.2.length = st.2.2.2.length + ns.length ∧
      ∀ w ∈ (ns.foldl (renameStep wit) st).2.2.2, w < (ns.foldl (renameStep wit) st).1.length
  | [], _, h => ⟨Nat.le_refl _, rfl, h⟩
  | p :: ns, st, h => by
    obtain ⟨h1, h2, h3⟩ := rename_step (wit := wit) st p h
    obtain ⟨i1, i2, i3⟩ := rename_fold ns _ h3
    rw [List.foldl_cons, List.length_cons]
    exact ⟨Nat.le_trans h1 i1, by rw [i2, h2]; omega, i3⟩

/-- **A part renumbered** adds its ids, each `u32::MAX` or a stream's number. -/
theorem renumber_ids (st : RenState) (part : PartT) (h : ∀ v ∈ st.2.2.2.1, v = noMark ∨ v < st.1.length)
    (hp : ∀ s ∈ part.2.1, s = noMark ∨ s < part.1.length) :
    (renumberStep wit st part).2.2.2.1.length = st.2.2.2.1.length + part.2.1.length ∧
      ∀ v ∈ (renumberStep wit st part).2.2.2.1, v = noMark ∨ v < (renumberStep wit st part).1.length := by
  obtain ⟨sn, str, pops, hsv, pr⟩ := st
  obtain ⟨names, ids, p⟩ := part
  dsimp only at h hp
  obtain ⟨h1, h2, h3⟩ := rename_fold (wit := wit) names (sn, str, pops, []) fun _ hw ↦ absurd hw List.not_mem_nil
  unfold renumberStep
  dsimp only
  generalize names.foldl (renameStep wit) (sn, str, pops, []) = r at h1 h2 h3 ⊢
  obtain ⟨sn', str', pops', gl⟩ := r
  dsimp only at h1 h2 h3 ⊢
  rw [List.length_nil, Nat.zero_add] at h2
  refine ⟨by rw [List.length_append, List.length_map], fun v hv ↦ ?_⟩
  rcases List.mem_append.mp hv with hv | hv
  · exact (h v hv).imp_right fun h ↦ Nat.lt_of_lt_of_le h h1
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    by_cases e : s = noMark
    · exact .inl (by rw [ite_eq_left e]; exact e)
    · have hs' : s < gl.length := h2 ▸ (hp s hs).resolve_left e
      refine .inr ?_
      rw [ite_eq_right e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some]
      exact h3 _ (List.getElem_mem _)

/-- **`hint_streams` after `t` parts**: the parts' ids, each `u32::MAX` or a stream's number. -/
theorem model_ids {x : PCx} (hids : ∀ q < x.T, ∀ s ∈ (x.part q).2.1, s = noMark ∨ s < (x.part q).1.length) :
    ∀ t ≤ x.T, (modelAt x t).2.2.2.1.length = ((List.range t).map fun q ↦ (x.part q).2.1.length).sum ∧
      ∀ v ∈ (modelAt x t).2.2.2.1, v = noMark ∨ v < (modelAt x t).1.length
  | 0, _ => ⟨rfl, fun _ hv ↦ absurd hv List.not_mem_nil⟩
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := model_ids hids t (Nat.le_of_succ_le ht)
    obtain ⟨i1, i2⟩ := renumber_ids (wit := x.wit) (modelAt x t) (x.part t) h2 (hids t ht)
    have e : modelAt x (t + 1) = renumberStep x.wit (modelAt x t) (x.part t) := by
      unfold modelAt
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [e]
    exact ⟨by rw [i1, h1, List.range_succ, List.map_append, List.sum_append]; rfl, i2⟩

/-- **All the parts' ids are as many as the map's hints.** -/
theorem parts_len {nc : Nat} {hs : List (Nat × List RHint)} :
    ((List.range (eoTasks hs)).map fun q ↦ (eoPart nc hs q).2.1.length).sum = (hmFold nc hs hs.length).2.2 := by
  have hlen : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  rw [hmFold_k (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _), ← lists_count (nc := nc), ← tasks_sum, hlen]
  show ((List.range (eoTasks hs)).map fun q ↦ (numberTask (PlanJob.taskHints (eoLists nc hs) q)).2.1.length).sum =
    ((List.range (eoTasks hs)).map _).sum
  exact congrArg _ (List.map_congr_left fun q _ ↦ number_len _)

/-- **List `i`'s hints end inside the map's.** -/
theorem list_room {nc : Nat} {hs : List (Nat × List RHint)} {i : Nat} (hi : i < hs.length) :
    (hmFold nc hs i).2.2 + hs[i].2.length ≤ (hmFold nc hs hs.length).2.2 := by
  rw [hmFold_k (Nat.le_of_lt hi), hmFold_k (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  have h : hs.take (i + 1) = hs.take i ++ [hs[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have h2 : ((hs.take (i + 1)).flatMap (·.2)).length = ((hs.take i).flatMap (·.2)).length + hs[i].2.length := by
    rw [h, List.flatMap_append, List.length_append]
    simp
  rw [← h2]
  conv => rhs; rw [← List.take_append_drop (i + 1) hs, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

#guard_axioms model_ids
#guard_axioms parts_len
#guard_axioms list_room

end

end ProverX64V3Clmul.Execute.ExecOnce
