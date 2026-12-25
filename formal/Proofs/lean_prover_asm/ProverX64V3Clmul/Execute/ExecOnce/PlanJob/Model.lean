module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Contract

/-!
# `Plan::new`'s numbering: the model's facts the proofs use

- `numberOne_witness_found`, `numberOne_witness_new`, `numberOne_other`: one hint's numbering, by
  whether it pops a stream whose name is already numbered (`nameMap`);
- `numberStep_eq`: `numberStep` is `numberOne` with the number appended to the hints' numbers, so
  `numberTask` is `next`'s numbering run over the task's hints with the numbers collected;
- `nameMap_modify`, `nameMap_push`: the names' map after a pop count, after a new name.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open ProverAsm.Model.Execute (RHint numberStep numberTask noMark)

public section

theorem findIdx_lt_iff {α : Type} {l : List α} {p : α → Bool} :
    l.findIdx p < l.length ↔ ∃ x ∈ l, p x := by
  simp [List.findIdx_lt_length]

theorem findIdx_fst_eq : ∀ {l l' : List (String × Nat)}, l.map (·.1) = l'.map (·.1) → ∀ k : String,
    l.findIdx (·.1 == k) = l'.findIdx (·.1 == k)
  | [], [], _, _ => rfl
  | a :: l, b :: l', h, k => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [List.findIdx_cons, h.1, findIdx_fst_eq h.2 k]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- The names' keys after a change of pops. -/
theorem nameMap_modify (names : List (String × Nat)) (i : Nat) (f : String × Nat → String × Nat)
    (hf : ∀ x, (f x).1 = x.1) : nameMap (names.modify i f) = nameMap names := by
  have hk : (names.modify i f).map (·.1) = names.map (·.1) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_modify]
    split <;> simp [hf]
  funext k
  have hl : (names.modify i f).length = names.length := by simp
  unfold nameMap
  rw [findIdx_fst_eq hk k, hl]

theorem modify_concat_length {α : Type} (l : List α) (a : α) (f : α → α) :
    (l ++ [a]).modify l.length f = l ++ [f a] := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.modify_succ_cons, ih]

/-- The names' map after a new name `k`: `k` the last index, the others kept. -/
theorem nameMap_push (names : List (String × Nat)) (k : String) (hk : nameMap names k = none) :
    nameMap (names ++ [(k, 0)]) = fun x ↦ if x = k then some names.length else nameMap names x := by
  have hnot : ¬ names.findIdx (·.1 == k) < names.length := by
    intro h; unfold nameMap at hk; simp [h] at hk
  funext x
  unfold nameMap
  by_cases hx : x = k
  · subst hx
    rw [List.findIdx_append]
    simp only [hnot, ↓reduceIte, List.length_append, List.length_singleton]
    simp [List.findIdx_cons]
  · simp only [hx, ↓reduceIte]
    rw [List.findIdx_append]
    by_cases hin : names.findIdx (·.1 == x) < names.length
    · simp [hin, Nat.lt_succ_of_lt hin]
    · simp only [hin, ↓reduceIte, List.length_append, List.length_singleton]
      have : List.findIdx (fun p : String × Nat ↦ p.1 == x) [(k, 0)] = 1 := by
        simp [List.findIdx_cons, Ne.symm hx]
      rw [this]
      simp

/-- `nameMap` gives an index of the names holding the name. -/
theorem nameMap_some {names : List (String × Nat)} {k : String} {s : Nat}
    (h : nameMap names k = some s) : ∃ hs : s < names.length, names[s].1 = k := by
  unfold nameMap at h
  split at h
  · rename_i hlt
    cases h
    refine ⟨hlt, ?_⟩
    have := List.findIdx_getElem (w := hlt)
    simpa using this
  · cases h

/-- **A witness hint whose name is numbered**: its number, the name's pops one more. -/
theorem numberOne_found {names : List (String × Nat)} {printing : Bool} {x : RHint} {n : String}
    (hx : x.streamName = some n) {s : Nat} (hs : nameMap names n = some s) :
    numberOne names printing x =
      ((names.modify s (fun p ↦ (p.1, p.2 + 1)), printing), s) := by
  have hlt : names.findIdx (·.1 == n) < names.length := by
    refine Classical.byContradiction fun h ↦ ?_
    unfold nameMap at hs; simp [h] at hs
  have hseq : names.findIdx (·.1 == n) = s := by
    unfold nameMap at hs; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hs; exact Option.some.inj hs
  have hs' : s < names.length := hseq ▸ hlt
  simp [numberOne, numberStep, hx, hseq, hs']

/-- **A witness hint whose name is new**: the name appended with one pop, its number the old
count. -/
theorem numberOne_new {names : List (String × Nat)} {printing : Bool} {x : RHint} {n : String}
    (hx : x.streamName = some n) (hs : nameMap names n = none) :
    numberOne names printing x = ((names ++ [(n, 1)], printing), names.length) := by
  have hlt : ¬ names.findIdx (·.1 == n) < names.length := by
    intro h; unfold nameMap at hs; simp [h] at hs
  have hge : names.length ≤ names.findIdx (·.1 == n) := Nat.le_of_not_lt hlt
  have heq : names.findIdx (·.1 == n) = names.length :=
    Nat.le_antisymm (List.findIdx_le_length) hge
  simp only [numberOne, numberStep, hx, heq, Nat.lt_irrefl, ↓reduceIte]
  simp [modify_concat_length]

/-- **A hint that pops no stream**: `u32::MAX`, the flag set if it prints. -/
theorem numberOne_other {names : List (String × Nat)} {printing : Bool} {x : RHint}
    (hx : x.streamName = none) :
    numberOne names printing x = ((names, printing || x.isPrint), noMark) := by
  simp [numberOne, numberStep, hx]

/-- **`numberStep` is `numberOne`** with the number appended. -/
theorem numberStep_eq (names : List (String × Nat)) (ids : List Nat) (printing : Bool) (x : RHint) :
    numberStep (names, ids, printing) x =
      ((numberOne names printing x).1.1, ids ++ [(numberOne names printing x).2],
        (numberOne names printing x).1.2) := by
  unfold numberOne numberStep
  cases hx : x.streamName <;> simp

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
