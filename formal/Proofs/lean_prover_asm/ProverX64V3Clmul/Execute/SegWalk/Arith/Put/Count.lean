module

public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.MemInv
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Model

/-!
# `Segment`'s `Machine::put` keeps every cell's count

`put` writes words and states, never a count: every cell's slot (`slot k`, its own cell or its
overlay cell, `fresh` if not in the overlay yet) has the count it had (`put_count`). The proof
reads a slot's cell off the fields it depends on (`slot_fst_cases`) and carries `SameCounts` through
`ensure`, the slot, the store's `setSlot`, the event, `abandon` and `spread`'s stores.
-/

namespace ProverAsm.Model.Segments.SegMem

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Cell Mem)

variable {T : Type}

public section

/-- **The cell `slot k` gives**: the own cell in memory, else the overlay's, else `fresh k`. -/
theorem slot_fst_cases (s : SegMem T) (k : Nat) :
    (s.slot k).1 = if s.own k then s.mem.cells k else
      ((s.seg.overlay k).map Over.cell).getD (s.fresh k) := by
  by_cases ho : s.own k
  · simp only [slot, ho, ↓reduceIte]
  have ha : s.abandon.seg.overlay = s.seg.overlay := rfl
  have hfa : s.abandon.fresh k = s.fresh k := rfl
  by_cases hf : s.foreign k = true <;> cases hv : s.seg.overlay k <;>
    simp only [slot, over, ho, hf, hv, ha, hfa, ↓reduceIte, Bool.false_eq_true, Option.map,
      Option.getD]

/-- `over` keeps what a slot reads but the overlay (`over_own`, `over_mem`: `MemInv`). -/
theorem over_fresh (s : SegMem T) (c : Nat) : (s.over c).2.fresh = s.fresh := by
  have ha : s.abandon.seg.overlay = s.seg.overlay := rfl
  by_cases hf : s.foreign c = true <;> cases hv : s.seg.overlay c <;>
    simp only [over, hf, hv, ha, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- `over`'s overlay, read as cells: `c`'s entry the cell `slot c` gave. -/
theorem over_overlay_cell (s : SegMem T) (c k : Nat) :
    ((s.over c).2.seg.overlay k).map Over.cell =
      if k = c then some (((s.seg.overlay c).map Over.cell).getD (s.fresh c))
      else (s.seg.overlay k).map Over.cell := by
  have ha : s.abandon.seg.overlay = s.seg.overlay := rfl
  have hfa : s.abandon.fresh c = s.fresh c := rfl
  by_cases hf : s.foreign c = true <;> cases hv : s.seg.overlay c <;> by_cases hk : k = c <;>
    simp only [over, hf, hv, ha, hfa, hk, ↓reduceIte, Bool.false_eq_true, setAt, Option.map,
      Option.getD]


theorem setSlot_of_own {s : SegMem T} {c : Nat} (h : s.own c = true) (x : Cell) :
    s.setSlot c x = { s with mem := s.mem.setCell c x } := by simp [setSlot, h]

theorem setSlot_of_not_own {s : SegMem T} {c : Nat} (h : s.own c = false) (x : Cell) :
    s.setSlot c x =
      { s with seg.overlay := setAt s.seg.overlay c ((s.seg.overlay c).map ({ · with cell := x })) } := by
  simp [setSlot, h]

/-- **Two machines whose slots have the same counts.** -/
def SameCounts (s s' : SegMem T) : Prop := ∀ k, (s'.slot k).1.count = (s.slot k).1.count

theorem SameCounts.refl (s : SegMem T) : SameCounts s s := fun _ ↦ rfl

theorem SameCounts.trans {s1 s2 s3 : SegMem T} (h1 : SameCounts s1 s2) (h2 : SameCounts s2 s3) :
    SameCounts s1 s3 := fun k ↦ (h2 k).trans (h1 k)

/-- **A machine whose slots read the same fields**, the overlay's cells but at `c` the same, and
at `c` an own cell, or an overlay entry for a cell with `c`'s count, has the same counts. -/
theorem SameCounts.of_fields {s s' : SegMem T} (hc : s'.mem.cells = s.mem.cells)
    (hp : s'.mem.pages = s.mem.pages) (ho : s'.seg.own = s.seg.own) (hn : s'.seg.next = s.seg.next)
    (hl : s'.seg.parLo = s.seg.parLo) (hs : s'.seg.seeds = s.seg.seeds)
    (hv : s'.seg.overlay = s.seg.overlay) : SameCounts s s' := fun k ↦ by
  have hown : s'.own k = s.own k := by simp [own, ho]
  have hfr : s'.fresh k = s.fresh k := by simp [fresh, foreign, hs, hn, hl, hp, hc]
  rw [slot_fst_cases, slot_fst_cases, hown, hv, hfr, hc]

theorem sameCounts_ensure (s : SegMem T) (c : Nat) : SameCounts s (s.ensure c) :=
  .of_fields rfl rfl rfl rfl rfl rfl rfl

theorem sameCounts_abandon (s : SegMem T) : SameCounts s s.abandon :=
  .of_fields rfl rfl rfl rfl rfl rfl rfl

theorem sameCounts_event (s : SegMem T) (e : Event) : SameCounts s (s.event e) :=
  .of_fields rfl rfl rfl rfl rfl rfl rfl

/-- **The slot's machine has the same slots**: `over` enters `fresh c`, which `slot c` gave. -/
theorem sameCounts_slot (s : SegMem T) (c : Nat) : SameCounts s (s.slot c).2 := by
  by_cases ho : s.own c
  · simp only [slot, ho, ↓reduceIte]; exact .refl s
  have e : (s.slot c).2 = (s.over c).2 := by simp [slot, ho]
  intro k
  rw [e, slot_fst_cases, slot_fst_cases, over_own, over_mem, over_fresh, over_overlay_cell]
  by_cases hk : k = c
  · subst hk; simp [ho]
  · simp [hk]

/-- **A slot rewritten with its own count** keeps every slot's count. -/
theorem sameCounts_setSlot (s : SegMem T) (c : Nat) (x : Cell)
    (hx : x.count = (s.slot c).1.count) : SameCounts s (s.setSlot c x) := by
  intro k
  rw [slot_fst_cases] at hx
  rw [slot_fst_cases, slot_fst_cases, setSlot_own]
  cases hoc : s.own c
  · simp only [hoc, Bool.false_eq_true, ↓reduceIte] at hx
    rw [setSlot_of_not_own hoc]
    have hfr : ({ s with seg.overlay := setAt s.seg.overlay c ((s.seg.overlay c).map
        ({ · with cell := x })) } : SegMem T).fresh k = s.fresh k := rfl
    rw [hfr]
    split
    · rfl
    · by_cases hkc : k = c
      · subst hkc
        cases hv : s.seg.overlay k <;> simp_all [setAt]
      · simp [setAt, hkc]
  · simp only [hoc, ↓reduceIte] at hx
    rw [setSlot_of_own hoc]
    by_cases hkc : k = c
    · subst hkc
      simp only [hoc, ↓reduceIte, Mem.setCell]
      exact hx
    · have hfr : ({ s with mem := s.mem.setCell c x } : SegMem T).fresh k = s.fresh k := by
        simp [fresh, foreign, Mem.setCell, hkc]
      split
      · simp [Mem.setCell, hkc]
      · rw [hfr]

/-- **`store` keeps every slot's count.** -/
theorem sameCounts_store (s : SegMem T) (c : Nat) (v : E) : SameCounts s (s.store c v).2 := by
  have h1 := sameCounts_slot s c
  unfold store
  dsimp only
  split
  · exact h1.trans (sameCounts_abandon _)
  · have h2 : SameCounts (s.slot c).2 ((s.slot c).2.setSlot c
        { (s.slot c).1 with word := v, state := .written }) :=
      sameCounts_setSlot _ c _ ((h1 c).trans rfl).symm
    split
    · exact h1.trans (h2.trans (sameCounts_event _ _))
    · exact h1.trans h2

theorem sameCounts_links (s : SegMem T) (f : Nat → List Nat) :
    SameCounts s { s with seg.links := f } :=
  .of_fields rfl rfl rfl rfl rfl rfl rfl

theorem sameCounts_spreadTo (v : E) :
    ∀ (ps todo : List Nat) (s : SegMem T), SameCounts s (spreadTo v ps (todo, s)).2
  | [], _, s => .refl s
  | p :: ps, _, s => (sameCounts_store s p v).trans (sameCounts_spreadTo v ps _ _)

theorem sameCounts_spreadLoop (v : E) :
    ∀ (n : Nat) (todo : List Nat) (s : SegMem T), SameCounts s (spreadLoop v n todo s)
  | 0, _, s => .refl s
  | _ + 1, [], s => .refl s
  | n + 1, _ :: _, s =>
    ((sameCounts_links s _).trans (sameCounts_spreadTo v _ _ _)).trans
      (sameCounts_spreadLoop v n _ _)

theorem sameCounts_spread (s : SegMem T) (c : Nat) (v : E) : SameCounts s (s.spread c v) :=
  sameCounts_spreadLoop v _ _ s

/-- **`put` keeps every cell's count.** -/
theorem put_count (s : SegMem T) (c : Nat) (v : E) (k : Nat) :
    ((s.put c v).slot k).1.count = (s.slot k).1.count := by
  have h : SameCounts s (s.put c v) := by
    have h1 := (sameCounts_ensure s c).trans (sameCounts_store (s.ensure c) c v)
    unfold put
    dsimp only
    split
    · exact h1.trans (sameCounts_spread _ c v)
    · exact h1
  exact h k

/-- `store` keeps `nbump`. -/
theorem store_nbump (s : SegMem T) (c : Nat) (v : E) : (s.store c v).2.seg.nbump = s.seg.nbump := by
  have hs : (s.slot c).2.seg.nbump = s.seg.nbump := by
    unfold slot; split
    · rfl
    · exact (ProverX64V3Clmul.Execute.SegWalk.ReadK.over_fields s c).2.2.2.2.2.2.1
  unfold store; dsimp only
  split
  · exact hs
  · unfold setSlot; split <;> split <;> exact hs

theorem spreadTo_nbump (v : E) :
    ∀ (ps todo : List Nat) (s : SegMem T), (spreadTo v ps (todo, s)).2.seg.nbump = s.seg.nbump
  | [], _, _ => rfl
  | p :: ps, _, s => (spreadTo_nbump v ps _ _).trans (store_nbump s p v)

theorem spreadLoop_nbump (v : E) :
    ∀ (n : Nat) (todo : List Nat) (s : SegMem T), (spreadLoop v n todo s).seg.nbump = s.seg.nbump
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, _ :: _, _ => (spreadLoop_nbump v n _ _).trans (spreadTo_nbump v _ _ _)

/-- **`put` keeps `nbump`.** -/
theorem put_nbump (s : SegMem T) (c : Nat) (v : E) : (s.put c v).seg.nbump = s.seg.nbump := by
  unfold put; dsimp only
  split
  · exact (spreadLoop_nbump v _ _ _).trans (store_nbump _ c v)
  · exact store_nbump _ c v

theorem slot_pending (s : SegMem T) (c : Nat) : (s.slot c).2.seg.pending = s.seg.pending := by
  unfold slot; split
  · rfl
  · by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;> simp [over, hf, ho, abandon]

/-- `store` keeps the pending counts. -/
theorem store_pending (s : SegMem T) (c : Nat) (v : E) :
    (s.store c v).2.seg.pending = s.seg.pending := by
  have hs := slot_pending s c
  unfold store; dsimp only
  split
  · exact hs
  · unfold setSlot; split <;> split <;> exact hs

theorem spreadTo_pending (v : E) :
    ∀ (ps todo : List Nat) (s : SegMem T), (spreadTo v ps (todo, s)).2.seg.pending = s.seg.pending
  | [], _, _ => rfl
  | p :: ps, _, s => (spreadTo_pending v ps _ _).trans (store_pending s p v)

theorem spreadLoop_pending (v : E) :
    ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
      (spreadLoop v n todo s).seg.pending = s.seg.pending
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, _ :: _, _ => (spreadLoop_pending v n _ _).trans (spreadTo_pending v _ _ _)

/-- **`put` keeps the pending counts.** -/
theorem put_pending (s : SegMem T) (c : Nat) (v : E) :
    (s.put c v).seg.pending = s.seg.pending := by
  unfold put; dsimp only
  split
  · exact (spreadLoop_pending v _ _ _).trans (store_pending _ c v)
  · exact store_pending _ c v

/-- **Two machines with the same own ranges and rows.** -/
def SameOwnRows (s s' : SegMem T) : Prop := s'.seg.own = s.seg.own ∧ s'.seg.rows = s.seg.rows

theorem SameOwnRows.trans {s1 s2 s3 : SegMem T} (h1 : SameOwnRows s1 s2)
    (h2 : SameOwnRows s2 s3) : SameOwnRows s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem sameOwnRows_slot (s : SegMem T) (c : Nat) : SameOwnRows s (s.slot c).2 := by
  unfold slot; split
  · exact ⟨rfl, rfl⟩
  · by_cases hf : s.foreign c = true <;> cases ho : s.seg.overlay c <;>
      simp [SameOwnRows, over, hf, ho, abandon]

theorem sameOwnRows_store (s : SegMem T) (c : Nat) (v : E) : SameOwnRows s (s.store c v).2 := by
  have hs := sameOwnRows_slot s c
  unfold store; dsimp only
  split
  · exact hs
  · unfold setSlot; split <;> split <;> exact hs

theorem sameOwnRows_spreadTo (v : E) :
    ∀ (ps todo : List Nat) (s : SegMem T), SameOwnRows s (spreadTo v ps (todo, s)).2
  | [], _, _ => ⟨rfl, rfl⟩
  | p :: ps, _, s => (sameOwnRows_store s p v).trans (sameOwnRows_spreadTo v ps _ _)

theorem sameOwnRows_links (s : SegMem T) (f : Nat → List Nat) :
    SameOwnRows s { s with seg.links := f } := ⟨rfl, rfl⟩

theorem sameOwnRows_spreadLoop (v : E) :
    ∀ (n : Nat) (todo : List Nat) (s : SegMem T), SameOwnRows s (spreadLoop v n todo s)
  | 0, _, _ => ⟨rfl, rfl⟩
  | _ + 1, [], _ => ⟨rfl, rfl⟩
  | n + 1, _ :: _, s =>
    ((sameOwnRows_links s _).trans (sameOwnRows_spreadTo v _ _ _)).trans
      (sameOwnRows_spreadLoop v n _ _)

theorem sameOwnRows_put (s : SegMem T) (c : Nat) (v : E) : SameOwnRows s (s.put c v) := by
  have h1 : SameOwnRows s ((s.ensure c).store c v).2 :=
    (show SameOwnRows s (s.ensure c) from ⟨rfl, rfl⟩).trans (sameOwnRows_store _ c v)
  unfold put; dsimp only
  split
  · exact h1.trans (sameOwnRows_spreadLoop v _ _ _)
  · exact h1

/-- **The slot keeps the rows.** -/
theorem slot_rows (s : SegMem T) (c : Nat) : (s.slot c).2.seg.rows = s.seg.rows :=
  (sameOwnRows_slot s c).2

/-- **The slot keeps the own ranges.** -/
theorem slot_ownR (s : SegMem T) (c : Nat) : (s.slot c).2.seg.own = s.seg.own :=
  (sameOwnRows_slot s c).1

/-- **`put` keeps the own ranges.** -/
theorem put_own (s : SegMem T) (c : Nat) (v : E) : (s.put c v).seg.own = s.seg.own :=
  (sameOwnRows_put s c v).1

/-- **`put` keeps the rows.** -/
theorem put_rows (s : SegMem T) (c : Nat) (v : E) : (s.put c v).seg.rows = s.seg.rows :=
  (sameOwnRows_put s c v).2

end

end ProverAsm.Model.Segments.SegMem
