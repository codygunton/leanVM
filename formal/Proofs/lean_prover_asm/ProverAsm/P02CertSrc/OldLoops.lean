module

public import ProverAsm.P02CertSrc.OldFn
import ProverAsm.Heavy

/-!
# The loops of the old search, by invariants

`Ok x P`: the program `x` ends well, with a result that has `P`. The rules are for the loops of `discoverX64ElfLayout`, which all run through a list and yield; `add_loop` is its loop that adds the pairs with a new name to a map.
-/

namespace ProverAsm.P02CertSrc

@[expose] public section

/-- The program ends well, with a result that has `P`. -/
def Ok {α : Type} (x : Except String α) (P : α → Prop) : Prop := ∃ a, x = .ok a ∧ P a

/-- The map has the name. -/
def Has {β : Type} (m : List (String × β)) (k : String) : Prop := (m.find? fun p ↦ p.1 == k).isNone = false

/-- `m'` has what `m` has, with the same values. -/
def Grows {β : Type} (m m' : List (String × β)) : Prop := ∀ k p, (m.find? fun p ↦ p.1 == k) = some p → (m'.find? fun p ↦ p.1 == k) = some p

end

public section

theorem Ok.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Ok (Pure.pure a) P := ⟨a, rfl, h⟩

theorem Ok.bind {α β : Type} {x : Except String α} {f : α → Except String β} {P : α → Prop} {Q : β → Prop} (h : Ok x P) (hf : ∀ a, P a → Ok (f a) Q) : Ok (x >>= f) Q := by
  obtain ⟨a, rfl, h⟩ := h
  exact hf a h

theorem Ok.mono {α : Type} {x : Except String α} {P Q : α → Prop} (h : Ok x P) (hq : ∀ a, P a → Q a) : Ok x Q := by
  obtain ⟨a, e, h⟩ := h
  exact ⟨a, e, hq a h⟩

theorem Ok.of_eq {α : Type} {x : Except String α} {a : α} {P : α → Prop} (e : x = .ok a) (h : P a) : Ok x P := ⟨a, e, h⟩

/-- **A loop that always yields**: `P` has the part of the list that is done. -/
theorem ok_for {α β : Type} (P : List α → β → Prop) {f : α → β → Except String (ForInStep β)} : ∀ {l : List α} {s : β}, P [] s →
    (∀ pre a post s, l = pre ++ a :: post → P pre s → Ok (f a s) fun r ↦ ∃ s', r = .yield s' ∧ P (pre ++ [a]) s') → Ok (forIn l s f) (P l) := by
  have key : ∀ (l pre : List α) (s : β), P pre s → (∀ p a post s, pre ++ l = p ++ a :: post → P p s → Ok (f a s) fun r ↦ ∃ s', r = .yield s' ∧ P (p ++ [a]) s') →
      Ok (forIn l s f) (P (pre ++ l)) := by
    intro l
    induction l with
    | nil => intro pre s h _; rw [List.append_nil]; exact ⟨s, rfl, h⟩
    | cons a l ih =>
      intro pre s h hf
      rw [List.forIn_cons]
      refine Ok.bind (hf pre a l s rfl h) fun r ⟨s', hr, h'⟩ ↦ ?_
      subst hr
      have := ih (pre ++ [a]) s' h' fun p b post s e hp ↦ hf p b post s (by rw [← e]; simp) hp
      simpa using this
  intro l s h hf
  exact key l [] s h hf

/-- **A loop that may stop early**, over a list that is not empty: after the first round there is `Q`, and it stays. -/
theorem ok_for_done {α β : Type} {P Q : β → Prop} {f : α → β → Except String (ForInStep β)} (hq : ∀ s, Q s → P s) (hf : ∀ a s, P s → Ok (f a s) fun r ↦ (∃ s', r = .yield s' ∧ Q s') ∨ ∃ s', r = .done s' ∧ Q s')
    {l : List α} (hl : l ≠ []) {s : β} (h : P s) : Ok (forIn l s f) Q := by
  have key : ∀ (l : List α) (s : β), Q s → Ok (forIn l s f) Q := by
    intro l
    induction l with
    | nil => intro s h; exact ⟨s, rfl, h⟩
    | cons a l ih =>
      intro s h
      rw [List.forIn_cons]
      refine Ok.bind (hf a s (hq s h)) fun r hr ↦ ?_
      rcases hr with ⟨s', rfl, h'⟩ | ⟨s', rfl, h'⟩
      · exact ih s' h'
      · exact ⟨s', rfl, h'⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    rw [List.forIn_cons]
    refine Ok.bind (hf a s h) fun r hr ↦ ?_
    rcases hr with ⟨s', rfl, h'⟩ | ⟨s', rfl, h'⟩
    · exact key l s' h'
    · exact ⟨s', rfl, h'⟩

theorem ok_mapM {α β : Type} {f : α → Except String β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self]
    show (l.mapM f >>= fun bs ↦ Pure.pure (g a :: bs)) = _
    rw [ok_mapM fun b hb ↦ h b (List.mem_cons_of_mem _ hb)]
    rfl

/-! ## Maps -/

variable {β : Type} {m m' : List (String × β)}

theorem Grows.rfl : Grows m m := fun _ _ h ↦ h

theorem Grows.trans {m'' : List (String × β)} (h : Grows m m') (h' : Grows m' m'') : Grows m m'' := fun k p hp ↦ h' k p (h k p hp)

theorem Has.some {k : String} (h : Has m k) : ∃ p ∈ m, (m.find? fun p ↦ p.1 == k) = some p ∧ p.1 = k := by
  unfold Has at h
  cases e : m.find? fun p ↦ p.1 == k with
  | none => rw [e] at h; cases h
  | some p => exact ⟨p, List.mem_of_find?_eq_some e, _root_.rfl, by simpa using List.find?_some e⟩

theorem Has.grow {k : String} (h : Has m k) (hg : Grows m m') : Has m' k := by
  obtain ⟨p, -, e, -⟩ := h.some
  unfold Has
  rw [hg k p e]
  exact _root_.rfl

/-- A pair with a new name leaves the others. -/
theorem Grows.cons {k : String} {v : β} (h : (m.find? fun p ↦ p.1 == k).isNone = true) : Grows m ((k, v) :: m) := fun k' p hp ↦ by
  rw [List.find?_cons]
  cases e : k == k' with
  | false => exact hp
  | true =>
    rw [beq_iff_eq.mp e, hp] at h
    cases h

theorem Has.head {k : String} {v : β} : Has ((k, v) :: m) k := by
  unfold Has
  rw [List.find?_cons, beq_self_eq_true]
  rfl

/-- A new name is not among the names. -/
theorem new_name {k : String} (h : (m.find? fun p ↦ p.1 == k).isNone = true) : k ∉ m.map (·.1) := fun hk ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  have := List.find?_eq_none.mp (Option.isNone_iff_eq_none.mp h) p hp
  simp at this

/-- **The loop that adds pairs with a new name.** -/
theorem add_loop (xs : List (String × β)) (m : List (String × β)) :
    Ok (forIn xs m fun x (s : List (String × β)) ↦ match x with
      | (k, v) => if (s.find? fun p ↦ p.1 == k).isNone = true then (Pure.pure (ForInStep.yield ((k, v) :: s)) : Except String _) else Pure.pure (ForInStep.yield s))
      fun m' ↦ Grows m m' ∧ (∀ p : String × β, p ∈ m' → p ∈ m ∨ p ∈ xs) ∧ (∀ x : String × β, x ∈ xs → Has m' x.1) ∧ ((m.map (·.1)).Nodup → (m'.map (·.1)).Nodup) := by
  refine ok_for (l := xs) (s := m) (fun pre m' ↦ Grows m m' ∧ (∀ p : String × β, p ∈ m' → p ∈ m ∨ p ∈ xs) ∧ (∀ x : String × β, x ∈ pre → Has m' x.1) ∧ ((m.map (·.1)).Nodup → (m'.map (·.1)).Nodup))
    ⟨.rfl, fun p h ↦ .inl h, fun _ h ↦ absurd h List.not_mem_nil, id⟩ ?_
  rintro pre ⟨k, v⟩ post s e ⟨h1, h2, h3, h4⟩
  have hx : (k, v) ∈ xs := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
  dsimp only
  split
  · next hn =>
    refine Ok.pure ⟨_, rfl, h1.trans (.cons hn), fun p hp ↦ ?_, fun x hx ↦ ?_, fun hd ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr hx
      · exact h2 p hp
    · rcases List.mem_append.mp hx with hx | hx
      · exact (h3 x hx).grow (.cons hn)
      · obtain rfl := List.mem_singleton.mp hx
        exact Has.head
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨new_name hn, h4 hd⟩
  · next hn =>
    refine Ok.pure ⟨_, rfl, h1, h2, fun x hx ↦ ?_, h4⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h3 x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact Bool.eq_false_iff.mpr hn

end

end ProverAsm.P02CertSrc
