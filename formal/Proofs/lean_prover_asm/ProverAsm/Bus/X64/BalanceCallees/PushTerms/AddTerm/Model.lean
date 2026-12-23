module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Facts

/-!
# `leaf::add_term`: the model's cases

`addTerm` by where the term's source is: absent (`addTerm_push`), or first at `j`, its sum nonzero
(`addTerm_set`), zero with `j` not the last term (`addTerm_swap`) or the last (`addTerm_pop`); each as
the result's size and elements, as the exits read them.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)

@[expose] public section

theorem findIdx_some {ts : Array Term} {t : Term} {j : Nat} (hj : j < ts.size) (he : ts[j].1 = t.1)
    (hn : NoneBefore ts t j) : ts.findIdx? (fun u ↦ decide (u.1 = t.1)) = some j :=
  Array.findIdx?_eq_some_iff_getElem.mpr ⟨hj, by simpa using he, fun i hi => by simpa using hn i (by omega) hi⟩

theorem findIdx_none {ts : Array Term} {t : Term} (hn : NoneBefore ts t ts.size) :
    ts.findIdx? (fun u ↦ decide (u.1 = t.1)) = none :=
  Array.findIdx?_eq_none_iff.mpr fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    simpa using hn i hi hi

theorem addTerm_push {ts : Array Term} {t : Term} (hn : NoneBefore ts t ts.size) : addTerm ts t = ts.push t := by
  unfold addTerm; rw [findIdx_none hn]

theorem addTerm_found {ts : Array Term} {t : Term} {j : Nat} (hj : j < ts.size) (he : ts[j].1 = t.1)
    (hn : NoneBefore ts t j) : addTerm ts t = if ts[j].2 + t.2 = 0 then
      swapRemove (ts.set j (t.1, ts[j].2 + t.2)) j else ts.set j (t.1, ts[j].2 + t.2) := by
  unfold addTerm; rw [findIdx_some hj he hn]
  simp only [getElem!_pos ts j hj, Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hj]

/-- Nonzero sum: the term at `j` replaced. -/
theorem addTerm_set {ts : Array Term} {t : Term} {j : Nat} (hj : j < ts.size) (he : ts[j].1 = t.1)
    (hn : NoneBefore ts t j) (hc : ts[j].2 + t.2 ≠ 0) :
    (addTerm ts t).size = ts.size ∧ ∀ i (hi : i < ts.size), ∃ h : i < (addTerm ts t).size,
      (addTerm ts t)[i] = if i = j then (t.1, ts[j].2 + t.2) else ts[i] := by
  rw [addTerm_found hj he hn, ite_eq_right hc]
  refine ⟨by simp, fun i hi => ⟨by simpa using hi, ?_⟩⟩
  rw [Array.getElem_set]
  by_cases h : j = i
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Zero sum, `j` not the last: the last term moved to `j`. -/
theorem addTerm_swap {ts : Array Term} {t : Term} {j : Nat} (hj : j + 1 < ts.size) (he : ts[j].1 = t.1)
    (hn : NoneBefore ts t j) (hc : ts[j].2 + t.2 = 0) :
    (addTerm ts t).size = ts.size - 1 ∧ ∀ i (hi : i < ts.size - 1), ∃ h : i < (addTerm ts t).size,
      (addTerm ts t)[i] = if i = j then ts[ts.size - 1] else ts[i] := by
  rw [addTerm_found (by omega) he hn, ite_eq_left hc]
  unfold swapRemove
  rw [ite_eq_left (by simpa using hj)]
  refine ⟨by simp, fun i hi => ⟨by simpa using hi, ?_⟩⟩
  have hb : (ts.set j (t.1, ts[j].2 + t.2) (by omega)).back! = ts[ts.size - 1] := by
    rw [Array.back!, getElem!_pos _ _ (by simp; omega), Array.getElem_set, ite_eq_right (by simp; omega)]
    simp
  simp only [Array.getElem_pop, Array.set!_eq_setIfInBounds]
  by_cases h : i = j
  · subst h
    rw [Array.getElem_setIfInBounds_self, hb, ite_eq_left rfl]
  · rw [Array.getElem_setIfInBounds_ne (by simp; omega) (Ne.symm h), Array.getElem_set,
      ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Zero sum, `j` the last: the last term dropped. -/
theorem addTerm_pop {ts : Array Term} {t : Term} {j : Nat} (hj : j + 1 = ts.size) (he : ts[j].1 = t.1)
    (hn : NoneBefore ts t j) (hc : ts[j].2 + t.2 = 0) :
    (addTerm ts t).size = ts.size - 1 ∧ ∀ i (hi : i < ts.size - 1), ∃ h : i < (addTerm ts t).size,
      (addTerm ts t)[i] = ts[i] := by
  rw [addTerm_found (by omega) he hn, ite_eq_left hc]
  unfold swapRemove
  rw [ite_eq_right (by simp; omega)]
  refine ⟨by simp, fun i hi => ⟨by simp; omega, ?_⟩⟩
  simp only [Array.getElem_pop, Array.getElem_set]
  rw [ite_eq_right (by omega)]

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
