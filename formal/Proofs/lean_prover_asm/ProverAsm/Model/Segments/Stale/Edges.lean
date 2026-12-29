module

public import ProverAsm.Model.Segments.Stale.Good
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.SegHist
import all ProverAsm.Model.Segments.E2b
import ProverAsm.Heavy

/-!
# A merge leaves the serial run's links

`EdgesEq m t`: at each cell that the serial memory `t` holds unwritten, the merged memory `m` has the same links, each with the same end. `MergeRel` says only that the links connect the
same cells; which links they are matters once an unwritten read cuts them. `edges_step`: a merge keeps `EdgesEq`. A link of the merged memory was there before, is one of the
segment's own, or comes with a `link` event, and so is a serial one (`SegHist`); and back.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Cell CellState WalkState GPowTable LawfulGPowTable)

@[expose] public section

/-- **The merged memory `m` has the serial memory `t`'s links** at each cell unwritten in `t`. -/
def EdgesEq {T : Type} (m t : Mem T) : Prop := ∀ x y, ¬ Wr t x → (y ∈ m.links x ↔ y ∈ t.links x)

end

public section

variable {T : Type} {n n' : Mem T} {X : Nat → Prop} {skip : Nat → Bool}

/-- **One event's replay on the links**: a new one is the event's; a cell left unwritten keeps its own; and a `link` event links each end that is left unwritten. -/
private theorem replay_edges {e : Event} (hn : E2b.XInv X n) (he : E2b.EvX X skip e) (h : replay skip n e = some n') :
    (∀ x y, y ∈ n'.links x → y ∈ n.links x ∨ e = .link x y ∨ e = .link y x) ∧ (∀ x y, ¬ Wr n' x → y ∈ n.links x → y ∈ n'.links x) ∧
      ∀ a b, e = .link a b → (¬ Wr n' a → b ∈ n'.links a) ∧ (¬ Wr n' b → a ∈ n'.links b) := by
  have hput : ∀ {c : Nat} {v : E}, X c → n.put c v = .ok n' →
      (∀ x y, y ∈ n'.links x → y ∈ n.links x) ∧ (∀ x y, ¬ Wr n' x → y ∈ n.links x → y ∈ n'.links x) ∧ Wr n' c ∧ ∀ x, Wr n x → Wr n' x := fun {c v} hc hp ↦ by
    obtain ⟨-, h1, h2, h3, -⟩ := E2b.put_facts hn hc hp
    exact ⟨fun x y hy ↦ (E2b.put_reach hn hc hp).1 x hy, fun x y hx hy ↦ by rw [(h3 x).resolve_right hx]; exact hy, h1.1, fun x hx ↦ h2.wr hx⟩
  cases e with
  | put c v =>
    simp only [replay] at h
    split at h
    · cases h; exact ⟨fun _ _ h ↦ .inl h, fun _ _ _ h ↦ h, fun _ _ h ↦ by cases h⟩
    · rename_i hsk
      obtain ⟨h1, h2, -⟩ := hput (he.1 c v rfl (by simpa using hsk)) (E2b.toOption_eq_some h)
      exact ⟨fun x y hy ↦ .inl (h1 x y hy), h2, fun _ _ h ↦ by cases h⟩
  | link a b =>
    cases ha : skip a <;> cases hb : skip b <;> simp only [replay, ha, hb] at h
    · obtain ⟨hXa, hXb⟩ := he.2 a b rfl ha hb
      rcases derefCell_cases (E2b.toOption_eq_some h) with ⟨hw, hp⟩ | ⟨-, hw, hp⟩ | ⟨-, -, rfl⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hput hXb hp
        refine ⟨fun x y hy ↦ .inl (h1 x y hy), h2, fun p q hpq ↦ ?_⟩
        cases hpq
        exact ⟨fun hn' ↦ absurd (h4 _ (E2b.wr_of_isWritten hw)) hn', fun hn' ↦ absurd h3 hn'⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hput hXa hp
        refine ⟨fun x y hy ↦ .inl (h1 x y hy), h2, fun p q hpq ↦ ?_⟩
        cases hpq
        exact ⟨fun hn' ↦ absurd h3 hn', fun hn' ↦ absurd (h4 _ (E2b.wr_of_isWritten hw)) hn'⟩
      · obtain ⟨-, -, -, h4, -⟩ := link_spec n a b
        refine ⟨fun x y hy ↦ ?_, fun x y _ hy ↦ (h4 x y).2 (.inl hy), fun p q hpq ↦ ?_⟩
        · rcases (h4 x y).1 hy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl h
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
        · cases hpq
          exact ⟨fun _ ↦ (h4 _ _).2 (.inr (.inl ⟨rfl, rfl⟩)), fun _ ↦ (h4 _ _).2 (.inr (.inr ⟨rfl, rfl⟩))⟩
    all_goals first
      | (split at h
         · rename_i hw
           cases h
           simp only [Bool.and_eq_true] at hw
           refine ⟨fun _ _ h ↦ .inl h, fun _ _ _ h ↦ h, fun p q hpq ↦ ?_⟩
           cases hpq
           exact ⟨fun hn' ↦ absurd (E2b.wr_of_isWritten hw.1.1) hn', fun hn' ↦ absurd (E2b.wr_of_isWritten hw.1.2) hn'⟩
         · cases h)
      | cases h
  | unwritten c =>
    simp only [replay] at h
    split at h
    · cases h; exact ⟨fun _ _ h ↦ .inl h, fun _ _ _ h ↦ h, fun _ _ h ↦ by cases h⟩
    · cases h

/-- **The replay of the events on the links.** -/
private theorem fold_edges : ∀ {evs : List Event} {n n' : Mem T}, E2b.XInv X n → (∀ e ∈ evs, E2b.EvX X skip e) → evs.foldlM (replay skip) n = some n' →
    (∀ x y, y ∈ n'.links x → y ∈ n.links x ∨ Event.link x y ∈ evs ∨ Event.link y x ∈ evs) ∧ (∀ x y, ¬ Wr n' x → y ∈ n.links x → y ∈ n'.links x) ∧
      (∀ a b, Event.link a b ∈ evs → (¬ Wr n' a → b ∈ n'.links a) ∧ (¬ Wr n' b → a ∈ n'.links b)) ∧ ∀ x, Wr n x → Wr n' x
  | [], n, n', _, _, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ h ↦ .inl h, fun _ _ _ h ↦ h, fun _ _ h ↦ (by cases h), fun _ h ↦ h⟩
  | e :: evs, n, n', hn, hE, h => by
    rw [List.foldlM_cons] at h
    cases h1 : replay skip n e with
    | none => rw [h1] at h; cases h
    | some n1 =>
      rw [h1] at h
      obtain ⟨he, hE'⟩ := E2b.evX_cons hE
      obtain ⟨a1, a2, a3⟩ := replay_edges hn he h1
      obtain ⟨b1, b2, b3, b4⟩ := fold_edges (E2b.replay_xinv hn he h1) hE' h
      have hm : ∀ x, Wr n x → Wr n1 x := fun x hx ↦ ((E2b.replay_mono hn he h1) x).1 hx
      refine ⟨fun x y hy ↦ ?_, fun x y hx hy ↦ b2 x y hx (a2 x y (fun h ↦ hx (b4 x h)) hy), fun a b hab ↦ ?_, fun x hx ↦ b4 x (hm x hx)⟩
      · rcases b1 x y hy with h | h | h
        · rcases a1 x y h with h | rfl | rfl
          · exact .inl h
          · exact .inr (.inl List.mem_cons_self)
          · exact .inr (.inr List.mem_cons_self)
        · exact .inr (.inl (List.mem_cons_of_mem _ h))
        · exact .inr (.inr (List.mem_cons_of_mem _ h))
      · rcases List.mem_cons.1 hab with rfl | hab
        · obtain ⟨c1, c2⟩ := a3 a b rfl
          exact ⟨fun ha ↦ b2 a b ha (c1 fun h ↦ ha (b4 a h)), fun hb ↦ b2 b a hb (c2 fun h ↦ hb (b4 b h))⟩
        · exact b3 a b hab



/-- **A merge keeps `EdgesEq`**: `t` and `t'` are the serial states at the segment's first iteration and at its end, `ctx` the segment's lockstep, from `t`. -/
theorem edges_step {ctx : SegCtx T} {m m' t t' : WalkState T} {si' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat} {last : Bool} (hct : ctx.t = t.1)
    (H : MergeHyps m.1 g.2.1 (mergeSkip g.2.1 last) g.2.1.events.toList X) (hm : segMerge m g p b last = some m') (hH : SegHist ctx t'.1 (toSegMem (si', g)))
    (hls : (toSegMem (si', g)).LinkSym)
    (hcomp : ∀ k j, g.2.1.ownIn k = true → j ∈ g.2.1.links k → g.2.1.ownIn j = false → Event.link k j ∈ g.2.1.events.toList ∨ Event.link j k ∈ g.2.1.events.toList)
    (hk : Mem.KeepsWritten t.1 t'.1) (ht' : Good t'.1) (hcell : ∀ x, (t'.1.cells x).state = .linked → (m'.1.cells x).state = .linked)
    (h : EdgesEq m.1 t.1) : EdgesEq m'.1 t'.1 := by
  obtain ⟨m1, hrep, -, -, -, -, -, rfl⟩ := segMerge_some hm
  have hlinks : (mergeMemOut m.1 m1 g.2.1 (mergeSkip g.2.1 last)).links = m1.links := foldl_putCount_links _ _ _ _
  have hstate : ∀ x, ((mergeMemOut m.1 m1 g.2.1 (mergeSkip g.2.1 last)).cells x).state = (m1.cells x).state := fun x ↦ by
    show ((g.2.1.overlayKeys.foldl _ m1).cells x).state = _
    rw [foldl_putCount_cells]
    unfold pcCell
    split <;> (try split) <;> rfl
  obtain ⟨f1, f2, f3, -⟩ := fold_edges H.xinv H.evX hrep
  -- the links before the events
  have h0 : ∀ x y, y ∈ (mergeMem0 m.1 g.2.1).links x → y ∈ m.1.links x ∨ (g.2.1.ownIn x = true ∧ y ∈ g.2.1.links x) := fun x y hy ↦ by
    have hu : (mergeUsed m.1 g.2.1).links = m.1.links := by unfold mergeUsed; split <;> simp
    change y ∈ (if g.2.1.ownIn x then (mergeUsed m.1 g.2.1).links x ++ g.2.1.links x else (mergeUsed m.1 g.2.1).links x) at hy
    rw [hu] at hy
    split at hy
    · rename_i ho; exact (List.mem_append.1 hy).imp id fun h ↦ ⟨ho, h⟩
    · exact .inl hy
  have hwr : ∀ x, t'.1.isWritten x = true → Wr t'.1 x := fun x hx ↦ E2b.wr_of_isWritten hx
  intro x y hx
  have hxt : ¬ Wr t.1 x := fun hw ↦ hx (hk x hw).1
  show y ∈ (mergeMemOut m.1 m1 g.2.1 (mergeSkip g.2.1 last)).links x ↔ _
  rw [hlinks]
  have hev : ∀ a b, Event.link a b ∈ g.2.1.events.toList → (a = x ∧ b = y) ∨ (a = y ∧ b = x) → y ∈ t'.1.links x := by
    rintro a b hab (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hH.evLinks _ _ hab).resolve_right fun h ↦ hx (hwr _ h.1)
    · have h1 := (hH.evLinks _ _ hab).resolve_right fun h ↦ hx (hwr _ h.2.1)
      exact ht'.sym _ _ hx h1
  constructor
  · intro hy
    rcases f1 x y hy with h1 | h1 | h1
    · rcases h0 x y h1 with h2 | ⟨ho, h2⟩
      · have h3 := (h x y hxt).1 h2
        rw [← hct] at h3
        exact (hH.tLinks x y h3).resolve_right fun h ↦ hx (hwr _ h.1)
      · cases hoy : g.2.1.ownIn y with
        | true => exact (hH.ownLinks x y ho hoy h2).resolve_right fun h ↦ hx (hwr _ h.1)
        | false =>
          rcases hcomp x y ho h2 hoy with h3 | h3
          · exact hev _ _ h3 (.inl ⟨rfl, rfl⟩)
          · exact hev _ _ h3 (.inr ⟨rfl, rfl⟩)
    · exact hev _ _ h1 (.inl ⟨rfl, rfl⟩)
    · exact hev _ _ h1 (.inr ⟨rfl, rfl⟩)
  · intro hy
    have hxl : ¬ Wr m1 x := fun hw ↦ by
      have h1 := hcell x (linked_of ht'.within hy hx)
      have h2 := hstate x
      rw [show _ = CellState.linked from h1] at h2
      unfold Wr at hw
      rw [hw] at h2
      cases h2
    rcases hH.serialLinks x y hy with h1 | ⟨ho, -, h1⟩ | h1 | h1
    · rw [hct] at h1
      exact f2 x y hxl (mergeMem0_links (.inl ((h x y hxt).2 h1)))
    · have h2 : y ∈ g.2.1.links x := h1.elim id fun h ↦ hls.2.2 y x h
      exact f2 x y hxl (mergeMem0_links (.inr ⟨ho, h2⟩))
    · exact (f3 x y h1).1 hxl
    · exact (f3 y x h1).2 hxl

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.edges_step
