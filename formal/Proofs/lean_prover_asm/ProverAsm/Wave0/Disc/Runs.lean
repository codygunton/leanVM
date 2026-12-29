import Bridge.Elf.X64.BinaryBridge

/-!
# A run of an `Except` program that returns, and the rules for its loops

`Runs x Q`: `x` returns a value with `Q`. One rule for each construct of the checker's search. `Runs.loop` is the rule for
a loop with an invariant over the elements already seen, `Runs.loopBreak` the same for a loop that may stop early.
-/

namespace Wave0.Disc

variable {ε α β γ : Type}

def Runs (x : Except ε α) (Q : α → Prop) : Prop := ∃ a, x = .ok a ∧ Q a

theorem Runs.pure {a : α} {Q : α → Prop} (h : Q a) : Runs (Pure.pure a : Except ε α) Q := ⟨a, rfl, h⟩

theorem Runs.ok {a : α} {Q : α → Prop} (h : Q a) : Runs (.ok a : Except ε α) Q := ⟨a, rfl, h⟩

theorem Runs.bind {x : Except ε α} {k : α → Except ε β} {Q : β → Prop} (P : α → Prop) (hx : Runs x P)
    (hk : ∀ a, P a → Runs (k a) Q) : Runs (x >>= k) Q := by
  obtain ⟨a, rfl, ha⟩ := hx
  exact hk a ha

theorem Runs.mono {x : Except ε α} {P Q : α → Prop} (hx : Runs x P) (h : ∀ a, P a → Q a) : Runs x Q := by
  obtain ⟨a, e, ha⟩ := hx
  exact ⟨a, e, h a ha⟩

/-- The elements before, the element and the state give the next state. -/
theorem Runs.loop {f : α → β → Except ε (ForInStep β)} (P : List α → β → Prop) :
    ∀ (l pre : List α) {b : β}, P pre b →
      (∀ p a q b, pre ++ l = p ++ a :: q → P p b → Runs (f a b) fun s => ∃ b', s = .yield b' ∧ P (p ++ [a]) b') →
      Runs (forIn l b f) (P (pre ++ l))
  | [], pre, b, h, _ => by
    rw [List.append_nil]
    exact ⟨b, rfl, h⟩
  | a :: l, pre, b, h, hs => by
    obtain ⟨s, e, b', rfl, h'⟩ := hs pre a l b rfl h
    have ih := Runs.loop P l (pre ++ [a]) h' (by simpa only [List.append_assoc, List.singleton_append] using hs)
    rw [List.append_assoc, List.singleton_append] at ih
    rw [List.forIn_cons, e]
    exact ih

/-- The same for a loop that may stop at an element, with `R`. -/
theorem Runs.loopBreak {f : α → β → Except ε (ForInStep β)} (P : List α → β → Prop) (R : β → Prop) :
    ∀ (l pre : List α) {b : β}, P pre b →
      (∀ p a q b, pre ++ l = p ++ a :: q → P p b →
        Runs (f a b) fun s => (∃ b', s = .yield b' ∧ P (p ++ [a]) b') ∨ ∃ b', s = .done b' ∧ R b') →
      Runs (forIn l b f) fun b => P (pre ++ l) b ∨ R b
  | [], pre, b, h, _ => by
    rw [List.append_nil]
    exact ⟨b, rfl, .inl h⟩
  | a :: l, pre, b, h, hs => by
    obtain ⟨s, e, ⟨b', rfl, h'⟩ | ⟨b', rfl, h'⟩⟩ := hs pre a l b rfl h
    · have ih := Runs.loopBreak P R l (pre ++ [a]) h' (by simpa only [List.append_assoc, List.singleton_append] using hs)
      rw [List.append_assoc, List.singleton_append] at ih
      rw [List.forIn_cons, e]
      exact ih
    · rw [List.forIn_cons, e]
      exact ⟨b', rfl, .inr h'⟩

theorem Runs.loop' {f : α → β → Except ε (ForInStep β)} (P : List α → β → Prop) {l : List α} {b : β} (h : P [] b)
    (hs : ∀ p a q b, l = p ++ a :: q → P p b → Runs (f a b) fun s => ∃ b', s = .yield b' ∧ P (p ++ [a]) b') :
    Runs (forIn l b f) (P l) := Runs.loop P l [] h hs

/-- A step that goes on. -/
theorem Runs.yield {b : β} {Q : β → Prop} (h : Q b) :
    Runs (Pure.pure (.yield b) : Except ε (ForInStep β)) fun s => ∃ b', s = .yield b' ∧ Q b' := ⟨_, rfl, b, rfl, h⟩

/-- A loop whose steps are the function `g`. -/
theorem Runs.fold {f : α → β → Except ε (ForInStep β)} {g : β → α → β} (h : ∀ a b, f a b = .ok (.yield (g b a))) :
    ∀ (l : List α) (b : β), forIn l b f = .ok (l.foldl g b)
  | [], _ => rfl
  | a :: l, b => by
    rw [List.forIn_cons, h]
    exact Runs.fold h l (g b a)

/-- `mapM` of a function that gives, for each element, the entry of `r` at its place. -/
theorem Runs.mapM {f : α → Except ε β} {l : List α} {r : List β} (hlen : r.length = l.length)
    (h : ∀ x ∈ l.zip r, f x.1 = .ok x.2) : Runs (l.mapM f) (· = r) := by
  refine ⟨r, ?_, rfl⟩
  induction l generalizing r with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    rfl
  | cons a l ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have h1 : f a = .ok b := h (a, b) List.mem_cons_self
      have h2 := ih (by simpa using hlen) fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [List.mapM_cons, h1]
      change (List.mapM f l >>= fun bs => Pure.pure (b :: bs)) = _
      rw [h2]
      rfl

/-! ## The search's maps -/

section
variable {κ : Type}

/-- Each entry of `m` for a key of `T` has the value that `T` gives it. -/
def Agree (T m : List (κ × α)) : Prop := ∀ p ∈ m, ∀ a, (p.1, a) ∈ T → p.2 = a

def Has (m : List (κ × α)) (l : κ) : Prop := ∃ v, (l, v) ∈ m

theorem Agree.nil {T : List (κ × α)} : Agree T [] := fun _ h => absurd h List.not_mem_nil

theorem Agree.cons {T m : List (κ × α)} (h : Agree T m) {l : κ} {v : α} (hv : ∀ a, (l, a) ∈ T → v = a) :
    Agree T ((l, v) :: m) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hv
  · exact h p hp

theorem Has.head {m : List (κ × α)} {l : κ} {v : α} : Has ((l, v) :: m) l := ⟨v, List.mem_cons_self⟩

theorem Has.sub {m m' : List (κ × α)} (h : m <:+ m') {l : κ} (hl : Has m l) : Has m' l := by
  obtain ⟨v, hv⟩ := hl
  exact ⟨v, h.subset hv⟩

theorem suffix_cons {m m' : List (κ × α)} (h : m <:+ m') (p : κ × α) : m <:+ p :: m' := h.trans (List.suffix_cons p m')

variable [BEq κ]

/-- The entry `p` in front, if its key is new. -/
def addNew (m : List (κ × α)) (p : κ × α) : List (κ × α) :=
  if (m.find? (fun q => q.1 == p.1)).isNone then p :: m else m

variable [LawfulBEq κ]

theorem has_iff {m : List (κ × α)} {l : κ} : Has m l ↔ (m.find? (fun p => p.1 == l)).isNone = false := by
  rw [Bool.eq_false_iff, ne_eq, Option.isNone_iff_eq_none, List.find?_eq_none]
  constructor
  · rintro ⟨v, hv⟩ h
    exact h _ hv (beq_self_eq_true l)
  · intro h
    simp only [Classical.not_forall] at h
    obtain ⟨p, hp, h⟩ := h
    have h : p.1 = l := by simpa using h
    exact ⟨p.2, by rw [← h]; exact hp⟩

theorem find_of {T m : List (κ × α)} (hm : Agree T m) {l : κ} {a : α} (h : Has m l) (ha : (l, a) ∈ T) :
    m.find? (fun p => p.1 == l) = some (l, a) := by
  cases e : m.find? (fun p => p.1 == l) with
  | none => rw [has_iff, e] at h; cases h
  | some p =>
    have h1 : p.1 = l := by simpa using List.find?_some e
    have h2 := hm p (List.mem_of_find?_eq_some e) a (by rw [h1]; exact ha)
    rw [← h1, ← h2]

end

end Wave0.Disc
