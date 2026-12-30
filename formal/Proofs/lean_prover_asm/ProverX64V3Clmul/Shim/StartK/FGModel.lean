module

public import ProverAsm.Model.Shim.StartFG

/-!
# `start`'s phases F and G: facts of the model the walk needs

- `bind_ok`: a bind that succeeds, its two halves;
- `decodeHint_arms`: `decode_hint` leaves a suffix of the arm sizes (`AllocArm` takes its sizes
  from the front);
- `checkPcs`: its count shifts with the start (`checkPcs_shift`), a record at a greater `pc` after
  `some p` counts as after `none` (`checkPcs_some_gt`), and a run's records at one `pc` count once
  (`checkPcs_run`): `checkPcs_drop_run` gives the count of the records past the first run; the
  `pc`s of a list it accepts ascend (`checkPcs_sorted`) and lie below the length (`checkPcs_lt`).
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open ProverAsm.Model.Shim ProverAsm.Model.Execute

@[expose] public section

/-! ## Binds -/

theorem bind_ok {α β : Type} {x : Dec α} {f : α → Dec β} {o o' : List Bool} {b : β}
    (h : (x >>= f) o = .ok (b, o')) : ∃ a o1, x o = .ok (a, o1) ∧ f a o1 = .ok (b, o') := by
  change StateT.bind x f o = _ at h
  cases hx : x o with
  | error e =>
    have he : StateT.bind x f o = .error e := by
      simp only [StateT.bind, hx]; rfl
    rw [he] at h
    cases h
  | ok p =>
    obtain ⟨a, o1⟩ := p
    have he : StateT.bind x f o = f a o1 := by
      simp only [StateT.bind, hx]; rfl
    exact ⟨a, o1, rfl, he ▸ h⟩

/-! ## `checkPcs` -/

/-- A record's `pc`, its word `0`. -/
abbrev pcW (r : List Nat) : Nat := r.getD 0 0

/-- `checkPcs`' refusal of a record at `pc` after `last`: `pc` past the program, or below `last`. -/
def bad (len : Nat) (last : Option Nat) (pc : Nat) : Prop :=
  len ≤ pc ∨ match last with
    | some l => pc < l
    | none => False

instance (len pc : Nat) : (last : Option Nat) → Decidable (bad len last pc)
  | some l => inferInstanceAs (Decidable (len ≤ pc ∨ pc < l))
  | none => inferInstanceAs (Decidable (len ≤ pc ∨ False))

theorem bad_some {len p x : Nat} : bad len (some p) x ↔ len ≤ x ∨ x < p := Iff.rfl

theorem bad_none {len x : Nat} : bad len none x ↔ len ≤ x :=
  ⟨fun h ↦ h.resolve_right id, .inl⟩

theorem checkPcs_cons (len : Nat) (r : List Nat) (rs : List (List Nat)) (last : Option Nat)
    (acc : Nat) (o : List Bool) :
    checkPcs len (r :: rs) last acc o =
      if bad len last (pcW r) then .error badInput
      else checkPcs len rs (some (pcW r)) (acc + if last = some (pcW r) then 0 else 1) o := by
  have e : (len ≤ pcW r ∨ last.elim false (pcW r < ·) = true) ↔ bad len last (pcW r) := by
    cases last <;> simp [bad, Option.elim]
  simp only [checkPcs]
  by_cases hc : bad len last (pcW r)
  · rw [ite_eq_left hc, ite_eq_left (e.mpr hc)]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (fun h' ↦ hc (e.mp h'))]

theorem checkPcs_shift (len : Nat) : ∀ (recs : List (List Nat)) (last : Option Nat) (acc k : Nat)
    (o : List Bool),
    checkPcs len recs last (acc + k) o = (checkPcs len recs last acc o).map fun p ↦ (p.1 + k, p.2)
  | [], _, _, _, _ => rfl
  | r :: rs, last, acc, k, o => by
    rw [checkPcs_cons, checkPcs_cons]
    by_cases hc : bad len last (pcW r)
    · rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc, show acc + k + (if last = some (pcW r) then 0 else 1) =
        acc + (if last = some (pcW r) then 0 else 1) + k by omega]
      exact checkPcs_shift len rs _ _ k o

/-- A record at a `pc` above `p`: after `some p` as after `none`. -/
theorem checkPcs_some_gt {len p : Nat} {r : List Nat} {rs : List (List Nat)} {acc : Nat}
    {o : List Bool} (hp : p < pcW r) :
    checkPcs len (r :: rs) (some p) acc o = checkPcs len (r :: rs) none acc o := by
  have e : bad len (some p) (pcW r) ↔ bad len none (pcW r) := by
    rw [bad_some, bad_none]
    constructor
    · rintro (h' | h')
      · exact h'
      · exact absurd h' (by omega)
    · exact .inl
  rw [checkPcs_cons, checkPcs_cons]
  by_cases hc : bad len none (pcW r)
  · rw [ite_eq_left (e.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (mt e.mp hc), ite_eq_right hc,
      ite_eq_right (show some p ≠ some (pcW r) from fun h' ↦ by cases h'; omega),
      ite_eq_right (show (none : Option Nat) ≠ some (pcW r) from fun h' ↦ by cases h')]

/-- The records of a run at `p` (below `len`) after `some p`: skipped. -/
theorem checkPcs_run {len p : Nat} (hp : p < len) : ∀ (run rs : List (List Nat)) (acc : Nat)
    (o : List Bool), (∀ r ∈ run, pcW r = p) →
    checkPcs len (run ++ rs) (some p) acc o = checkPcs len rs (some p) acc o
  | [], _, _, _, _ => rfl
  | r :: run, rs, acc, o, hrun => by
    have hr : pcW r = p := hrun r List.mem_cons_self
    rw [List.cons_append, checkPcs_cons, hr,
      ite_eq_right (show ¬ bad len (some p) p from fun h' ↦ by rw [bad_some] at h'; omega), ite_eq_left rfl,
      Nat.add_zero]
    exact checkPcs_run hp run rs acc o fun r' h' ↦ hrun r' (List.mem_cons_of_mem _ h')

/-- A list `checkPcs` accepts after `last`: each `pc` below `len`, none below `last`, ascending. -/
theorem checkPcs_sorted (len : Nat) : ∀ (recs : List (List Nat)) (last : Option Nat) (acc : Nat)
    (o : List Bool) (x : Nat × List Bool), checkPcs len recs last acc o = .ok x →
    (∀ r ∈ recs, pcW r < len) ∧ (∀ l, last = some l → ∀ r ∈ recs, l ≤ pcW r) ∧
      (recs.map pcW).Pairwise (· ≤ ·)
  | [], _, _, _, _, _ => ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun _ _ _ h ↦ (List.not_mem_nil h).elim,
      List.Pairwise.nil⟩
  | r :: rs, last, acc, o, x, h => by
    rw [checkPcs_cons] at h
    by_cases hc : bad len last (pcW r)
    · rw [ite_eq_left hc] at h
      cases h
    · rw [ite_eq_right hc] at h
      obtain ⟨hlt, hge, hsort⟩ := checkPcs_sorted len rs _ _ o x h
      have hr1 : pcW r < len := by
        by_contra hh
        exact hc (.inl (by omega))
      have hr2 : ∀ l, last = some l → l ≤ pcW r := fun l hl ↦ by
        subst hl
        by_contra hh
        exact hc (bad_some.mpr (.inr (by omega)))
      refine ⟨fun r' h' ↦ ?_, fun l hl r' h' ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact hr1
        · exact hlt r' h'
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact hr2 l hl
        · exact Nat.le_trans (hr2 l hl) (hge _ rfl r' h')
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun q hq ↦ ?_, hsort⟩
        obtain ⟨r', h', rfl⟩ := List.mem_map.mp hq
        exact hge _ rfl r' h'

/-- **The records past the first run**: `checkPcs` counts one list fewer there. -/
theorem checkPcs_drop_run {len : Nat} {rest : List (List Nat)} {lists : Nat} (hne : rest ≠ [])
    (h : checkPcs len rest none 0 [] = .ok (lists, [])) :
    1 ≤ lists ∧ checkPcs len (rest.drop (runLen rest)) none 0 [] = .ok (lists - 1, []) := by
  obtain ⟨first, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hlt, -, hsort⟩ := checkPcs_sorted len _ none 0 [] _ h
  have hp : pcW first < len := hlt first List.mem_cons_self
  have hsplit : first :: tl = (first :: tl).take (runLen (first :: tl)) ++
      (first :: tl).drop (runLen (first :: tl)) := (List.take_append_drop _ _).symm
  have hpos := runLen_pos (first := first) (tl := tl)
  -- the run: `first`, then the rest of the run at its `pc`
  obtain ⟨run', hrun'⟩ : ∃ run', (first :: tl).take (runLen (first :: tl)) = first :: run' := by
    cases hk : runLen (first :: tl) with
    | zero => omega
    | succ k => exact ⟨tl.take k, by rw [List.take_succ_cons]⟩
  have hpc : ∀ r ∈ run', pcW r = pcW first := fun r hr ↦
    runLen_take_pc r (by rw [hrun']; exact List.mem_cons_of_mem _ hr)
  have h1 : checkPcs len (first :: tl) none 0 [] =
      checkPcs len ((first :: tl).drop (runLen (first :: tl))) (some (pcW first)) 1 [] := by
    conv_lhs => rw [hsplit, hrun', List.cons_append]
    rw [checkPcs_cons, ite_eq_right (show ¬ bad len none (pcW first) from fun h' ↦ by
        rw [bad_none] at h'; omega),
      ite_eq_right (show (none : Option Nat) ≠ some (pcW first) from fun h' ↦ by cases h'), Nat.zero_add]
    exact checkPcs_run hp run' _ 1 [] hpc
  -- past the run: after `some p` as after `none`
  have h2 : checkPcs len ((first :: tl).drop (runLen (first :: tl))) (some (pcW first)) 1 [] =
      checkPcs len ((first :: tl).drop (runLen (first :: tl))) none 1 [] := by
    cases hd : (first :: tl).drop (runLen (first :: tl)) with
    | nil => rfl
    | cons r rs =>
      exact checkPcs_some_gt (runLen_drop_gt hsort r (by rw [hd]; exact List.mem_cons_self))
  have hs := checkPcs_shift len ((first :: tl).drop (runLen (first :: tl))) none 0 1 []
  rw [Nat.zero_add] at hs
  rw [h1, h2, hs] at h
  cases hq : checkPcs len ((first :: tl).drop (runLen (first :: tl))) none 0 [] with
  | error e =>
    rw [hq] at h
    simp [Except.map] at h
  | ok q =>
    rw [hq] at h
    obtain ⟨n, o⟩ := q
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, by rw [show n + 1 - 1 = n by omega]⟩

end

end ProverX64V3Clmul.Shim.StartK
