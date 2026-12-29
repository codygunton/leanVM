module

public import ProverAsm.Model.Segments.Stale.Put
import all ProverAsm.Model.Segments.E2b
import ProverAsm.Heavy

/-!
# What the serial memory keeps, past unwritten reads too

`Good`: nothing past `used`, counts at most the highest, a link at each linked cell; each link leaves a cell that is not unwritten for a cell below `used`; a link between two
unwritten cells goes both ways; an unwritten cell holds `0`; and the pages cover `used`. Each operation keeps it (`good_preserves`), a read of an unwritten cell too, which
`MemRel` does not allow.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM.Parameters
open ProverAsm.Model.Execute (Mem Cell CellState GPowTable Preserves page)

variable {T : Type} {m m' : Mem T} {v w : E} {c : Nat}

/-- **The serial memory's invariant**, which an unwritten read keeps. -/
public structure Good (m : Mem T) : Prop where
  ok : m.SerialOk
  linked : ∀ x y, y ∈ m.links x → (m.cells x).state ≠ .unwritten
  below : ∀ x y, y ∈ m.links x → y < m.used
  sym : ∀ x y, ¬ Wr m y → y ∈ m.links x → x ∈ m.links y
  blank : ∀ x, ¬ Wr m x → (m.cells x).word = 0
  cover : m.used ≤ m.pages * page

public section

theorem Good.within (h : Good m) : Within (fun _ ↦ True) m := .of_clean h.ok.1 h.linked

theorem Good.live (h : Good m) : ∀ x y, Live m x y → Live m y x := fun x y ⟨a, b, d, e⟩ ↦ ⟨b, a, d.symm, h.sym x y b e⟩

/-! ## What a store keeps of the memory but for its cells -/

/-- What `store`, and the removal of links, keep, a store through `put` keeps. -/
theorem put_induct {P : Mem T → Prop} (h1 : ∀ m c x, P m → P ((m.ensure c).setCell c x)) (h2 : ∀ m c l, P m → P (m.setLinks c l)) (hm : P m)
    (h : m.put c v = .ok m') : P m' := by
  have hst : ∀ {m m' : Mem T} {c : Nat} {b : Bool}, P m → m.store c v = .ok (b, m') → P m' := fun {m m' c b} hm h ↦ by
    rw [Execute.store_eq] at h
    split at h
    · cases h
    · cases h; exact h1 _ _ _ hm
  have hto : ∀ (ps todo : List Nat) {todo' : List Nat} {m m' : Mem T}, P m → Mem.spreadTo v ps (todo, m) = .ok (todo', m') → P m' := by
    intro ps
    induction ps with
    | nil => intro todo todo' m m' hm h; cases h; exact hm
    | cons p ps ih =>
      intro todo todo' m m' hm h
      rw [Execute.Mem.spreadTo_cons] at h
      split at h
      · cases h
      · rename_i b m1 hs
        exact ih _ (hst hm hs) h
  have hlo : ∀ (n : Nat) (todo : List Nat) {m m' : Mem T}, P m → Mem.spreadLoop v n todo m = .ok m' → P m' := by
    intro n
    induction n with
    | zero => intro todo m m' hm h; cases h; exact hm
    | succ n ih =>
      intro todo m m' hm h
      rcases todo with _ | ⟨q, todo⟩
      · rw [Execute.Mem.spreadLoop_nil] at h; cases h; exact hm
      · rw [Execute.Mem.spreadLoop_cons] at h
        split at h
        · cases h
        · rename_i todo1 m1 hs
          exact ih _ (hto _ _ (h2 _ _ _ hm) hs) h
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i b m1 hs
    split at h
    · exact hlo _ _ (hst hm hs) h
    · cases h; exact hst hm hs

theorem put_g (h : m.put c v = .ok m') : m'.g = m.g :=
  put_induct (P := fun k ↦ k.g = m.g) (fun _ _ _ h ↦ by rw [Execute.Mem.g_setCell, Execute.Mem.g_ensure]; exact h) (fun _ _ _ h ↦ h) rfl h

theorem put_cover (h : m.put c v = .ok m') (hm : m.used ≤ m.pages * page) : m'.used ≤ m'.pages * page :=
  put_induct (P := fun k ↦ k.used ≤ k.pages * page) (fun _ _ _ h ↦ Execute.Mem.pages_ensure h _) (fun _ _ _ h ↦ h) hm h

theorem put_used_le (h : m.put c v = .ok m') : m.used ≤ m'.used :=
  put_induct (P := fun k ↦ m.used ≤ k.used) (fun k c _ h ↦ h.trans (by rw [Execute.Mem.used_setCell, Execute.Mem.used_ensure]; exact le_max_left _ _)) (fun _ _ _ h ↦ h)
    le_rfl h

/-- A store with its cell covered first is the store. -/
theorem put_ensure (m : Mem T) (c : Nat) (v : E) : (m.ensure c).put c v = m.put c v := by
  have he : (m.ensure c).ensure c = m.ensure c := Execute.Mem.ensure_of_lt (Execute.Mem.lt_used_ensure m c)
  rw [Execute.put_eq, Execute.put_eq, Execute.store_eq, Execute.store_eq, he, Execute.Mem.cells_ensure]

/-- **A store covers its cell and no other**, where the links lead below `used`. -/
theorem put_used_eq {X : Nat → Prop} (hm : Within X m) (hc : X c) (hl : ∀ x y, y ∈ m.links x → y < m.used) (h : m.put c v = .ok m') : m'.used = max m.used (c + 1) := by
  rw [← put_ensure] at h
  have hx : E2b.XInv X (m.ensure c) := by
    refine ⟨fun k hk hX ↦ ?_, fun x y hy ↦ ?_⟩
    · rw [Execute.Mem.used_ensure] at hk
      rw [Execute.Mem.cells_ensure]
      exact hm.above k (by omega) hX
    · rw [Execute.Mem.links_ensure] at hy
      obtain ⟨h1, h2⟩ := hm.links x y hy
      exact ⟨h1, h2.imp_right fun h ↦ by unfold E2b.Wr; rw [Execute.Mem.cells_ensure]; exact h⟩
  rw [E2b.put_used hx hc (Execute.Mem.lt_used_ensure m c) (fun x y hy ↦ ?_) h, Execute.Mem.used_ensure]
  rw [Execute.Mem.links_ensure] at hy
  rw [Execute.Mem.used_ensure]
  exact (hl x y hy).trans_le (le_max_left _ _)

theorem Good.put (hm : Good m) (h : m.put c v = .ok m') : Good m' := by
  have hw := hm.within
  have hl := put_spec hw trivial h
  have hback : ∀ x, ¬ Wr m' x → ¬ Wr m x := fun x hx h1 ↦ hx (put_wr hw trivial h h1).1
  refine ⟨hm.ok.put h, (put_within hw trivial h).linked, fun x y hy ↦ (hm.below x y (hl.2.2.2.2 x hy)).trans_le (put_used_le h), fun x y hy hxy ↦ ?_, fun x hx ↦ ?_,
    put_cover h hm.cover⟩
  · rw [hl.2.2.1 y hy]
    exact hm.sym x y (hback y hy) (hl.2.2.2.2 x hxy)
  · rcases hl.2.1 x with he | he
    · rw [he]; exact hm.blank x (hback x hx)
    · exact absurd (by unfold Wr; rw [he.2]) hx

/-! ## A link -/

/-- **`link`'s cells and links**: the two cells linked if they were unwritten, a link each way. -/
theorem link_spec (m : Mem T) (a b : Nat) :
    (∀ x, Wr (m.link a b) x ↔ Wr m x) ∧ (∀ x, ((m.link a b).cells x).word = (m.cells x).word) ∧ (∀ x, ((m.link a b).cells x).count = (m.cells x).count) ∧
      (∀ x y, y ∈ (m.link a b).links x ↔ y ∈ m.links x ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
      (∀ x, (m.cells x).state ≠ .unwritten ∨ x = a ∨ x = b → ((m.link a b).cells x).state ≠ .unwritten) ∧
      (∀ x, x ≠ a → x ≠ b → (m.link a b).cells x = m.cells x) ∧ (m.link a b).used = max (max m.used (a + 1)) (b + 1) := by
  obtain ⟨g1, l1, k1⟩ := E2b.linkTo_facts m a b
  obtain ⟨g2, l2, k2⟩ := E2b.linkTo_facts (m.linkTo a b) b a
  have hg := g1.trans g2
  have hne : ∀ {n : Mem T} {x : Nat}, (n.cells x).state = .linked ∨ E2b.Wr n x → (n.cells x).state ≠ .unwritten := fun h ↦ by
    rcases h with h | h
    · rw [h]; nofun
    · rw [show _ = CellState.written from h]; nofun
  have hkeep : ∀ x, (m.cells x).state ≠ .unwritten → ((m.link a b).cells x).state ≠ .unwritten := fun x hx ↦ by
    cases hs : (m.cells x).state
    · exact absurd hs hx
    · exact hne (.inl (hg.linked x hs))
    · exact hne (.inr ((hg.wr x).2 hs))
  refine ⟨hg.wr, hg.word, ((Mem.sameCounts_linkTo m a b).trans (Mem.sameCounts_linkTo _ b a)).1, fun x y ↦ ⟨E2b.link_links, ?_⟩, fun x hx ↦ ?_, fun x ha hb ↦ ?_, ?_⟩
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hg.links x h
    · exact g2.links _ k1
    · exact k2
  · rcases hx with hx | rfl | rfl
    · exact hkeep x hx
    · by_cases hw : E2b.Wr m x
      · exact hne (.inr ((hg.wr x).2 hw))
      · exact hne (.inl (g2.linked x (l1 hw)))
    · by_cases hw : E2b.Wr m x
      · exact hne (.inr ((hg.wr x).2 hw))
      · exact hne (.inl (l2 fun h ↦ hw ((g1.wr x).1 h)))
  · show ((m.linkTo a b).linkTo b a).cells x = _
    rw [E2b.linkTo_cells_ne _ a hb, E2b.linkTo_cells_ne m b ha]
  · show ((m.linkTo a b).linkTo b a).used = _
    rw [E2b.linkTo_used_eq, E2b.linkTo_used_eq]

theorem linkTo_cover (h : m.used ≤ m.pages * page) (a b : Nat) : (m.linkTo a b).used ≤ (m.linkTo a b).pages * page := by
  have h1 := Execute.Mem.pages_ensure h a
  unfold Mem.linkTo
  dsimp only
  split <;> exact h1

theorem linkTo_g (m : Mem T) (a b : Nat) : (m.linkTo a b).g = m.g := by
  unfold Mem.linkTo
  dsimp only
  split <;> simp

theorem Good.link (hm : Good m) {a b : Nat} (ha : ¬ Wr m a) (hb : ¬ Wr m b) : Good (m.link a b) := by
  obtain ⟨h1, h2, -, h4, h5, -, h7⟩ := link_spec m a b
  refine ⟨⟨hm.ok.1.link a b, hm.ok.2.1.link a b, hm.ok.2.2.link a b⟩, fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun x y hy hxy ↦ ?_, fun x hx ↦ ?_, linkTo_cover (linkTo_cover hm.cover a b) b a⟩
  · rcases (h4 x y).1 hy with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h5 x (.inl (hm.linked x y h))
    · exact h5 _ (.inr (.inl rfl))
    · exact h5 _ (.inr (.inr rfl))
  · rw [h7]
    rcases (h4 x y).1 hy with h | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have := hm.below x y h; omega
    · omega
    · omega
  · rw [h4]
    rcases (h4 x y).1 hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (hm.sym x y (fun h ↦ hy ((h1 y).2 h)) h)
    · exact .inr (.inr ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
  · rw [h2]; exact hm.blank x fun h ↦ hx ((h1 x).2 h)

/-- **`deref_cell` in its three cases**: a store from a written side, or a link of two unwritten cells. -/
theorem derefCell_cases {a b : Nat} (h : m.derefCell a b = .ok m') :
    (m.isWritten a = true ∧ m.put b (m.word a) = .ok m') ∨ (m.isWritten a = false ∧ m.isWritten b = true ∧ m.put a (m.word b) = .ok m') ∨
      (m.isWritten a = false ∧ m.isWritten b = false ∧ m' = m.link a b) := by
  unfold Mem.derefCell at h
  split at h
  · rename_i ha; exact .inl ⟨ha, h⟩
  · rename_i ha
    split at h
    · rename_i hb; exact .inr (.inl ⟨by simpa using ha, hb, h⟩)
    · rename_i hb; cases h; exact .inr (.inr ⟨by simpa using ha, by simpa using hb, rfl⟩)

/-- A cell of `X` is written where `is_written` says so. -/
theorem isWritten_iff {X : Nat → Prop} (hm : Within X m) {x : Nat} (hx : X x) : m.isWritten x = true ↔ Wr m x := by
  rw [E2b.isWritten_eq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hn
  have := hm.above x (Nat.le_of_not_lt hn) hx
  unfold Wr at h
  rw [h] at this
  cases this

theorem not_wr_of {X : Nat → Prop} (hm : Within X m) {x : Nat} (hx : X x) (h : m.isWritten x = false) : ¬ Wr m x := fun hw ↦ by
  rw [(isWritten_iff hm hx).2 hw] at h; cases h

theorem Good.derefCell (hm : Good m) {a b : Nat} (h : m.derefCell a b = .ok m') : Good m' := by
  rcases derefCell_cases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨ha, hb, rfl⟩
  · exact hm.put h
  · exact hm.put h
  · exact hm.link (not_wr_of hm.within trivial ha) (not_wr_of hm.within trivial hb)

/-! ## The other operations -/

theorem Good.ensure (hm : Good m) (c : Nat) : Good (m.ensure c) := by
  refine ⟨hm.ok.ensure c, ?_, ?_, ?_, ?_, Execute.Mem.pages_ensure hm.cover c⟩ <;>
    simp only [Wr, Execute.Mem.links_ensure, Execute.Mem.cells_ensure, Execute.Mem.used_ensure]
  · exact hm.linked
  · exact fun x y hy ↦ (hm.below x y hy).trans_le (le_max_left _ _)
  · exact hm.sym
  · exact hm.blank

/-- An access's count, and a state that is not less written, keep `Good`. -/
private theorem Good.count {n : Mem T} (hm : Good m) (hok : n.SerialOk) (hl : n.links = m.links) (hu : m.used ≤ n.used) (hp : n.used ≤ n.pages * page)
    (hc : ∀ x, (n.cells x).word = (m.cells x).word ∧ ((n.cells x).state = (m.cells x).state ∨ Wr n x)) : Good n := by
  have hb : ∀ x, ¬ Wr n x → ¬ Wr m x := fun x hx h ↦ (hc x).2.elim (fun he ↦ hx (by unfold Wr; rw [he]; exact h)) hx
  refine ⟨hok, fun x y hy ↦ ?_, fun x y hy ↦ ?_, fun x y hy hxy ↦ ?_, fun x hx ↦ ?_, hp⟩
  · rw [hl] at hy
    rcases (hc x).2 with he | he
    · rw [he]; exact hm.linked x y hy
    · rw [show _ = CellState.written from he]; nofun
  · rw [hl] at hy; exact (hm.below x y hy).trans_le hu
  · rw [hl] at hxy ⊢; exact hm.sym x y (hb y hy) hxy
  · rw [(hc x).1]; exact hm.blank x (hb x hx)

theorem Good.read [GPowTable T] (hm : Good m) (c : Nat) : Good (m.read c).2.2 := by
  refine hm.count (mem_serialOk_preserves.read m c hm.ok) (Execute.read_links) (by rw [Execute.read_used, Execute.Mem.used_ensure]; exact le_max_left _ _)
    (by rw [Execute.read_used, Execute.read_pages]; exact Execute.Mem.pages_ensure hm.cover c) fun x ↦ ?_
  unfold Wr
  rw [Execute.read_cells]
  split
  · rename_i hx; subst hx; exact ⟨rfl, .inr rfl⟩
  · exact ⟨rfl, .inl rfl⟩

theorem Good.bump [GPowTable T] (hm : Good m) (c : Nat) : Good (m.bump c).2 := by
  refine hm.count (mem_serialOk_preserves.bump m c hm.ok) (Execute.bump_links) (by rw [Execute.bump_used, Execute.Mem.used_ensure]; exact le_max_left _ _)
    (by rw [Execute.bump_used, Execute.bump_pages]; exact Execute.Mem.pages_ensure hm.cover c) fun x ↦ ?_
  unfold Wr
  rw [Execute.bump_cells]
  split
  · rename_i hx; subst hx; exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

theorem Good.setG (hm : Good m) (g : T) : Good { m with g := g } := ⟨hm.ok, hm.linked, hm.below, hm.sym, hm.blank, hm.cover⟩

/-- **Each operation keeps `Good`.** -/
theorem good_preserves [GPowTable T] : Preserves (M := Mem T) Good where
  ensure _ c h := h.ensure c
  written _ _ h := h
  get _ _ h := h
  read _ c h := h.read c
  put _ _ _ _ h hs := h.put hs
  bump _ c h := h.bump c
  derefCell _ _ _ _ h hs := h.derefCell hs
  row _ _ h := h
  gNote _ _ h := h.setG _
  gGrow _ _ h := h.setG _
  gPow _ _ h := h
  gLogBelow _ _ _ h := h.setG _

/-- A serial piece keeps `Good`. -/
theorem reaches_good [GPowTable T] {plan : Execute.Plan} {x t : Execute.WalkState T} (h : Reaches (execInterp plan) x t) (hx : Good x.1) : Good t.1 := by
  induction h with
  | refl => exact hx
  | step _ hst _ ih => exact ih (Execute.walkStepM_pres good_preserves hx ((Execute.walkStep_eq_M _ _ _ _).trans hst))

/-- The start's memory is good. -/
theorem good_new (g : T) : Good (Mem.new g) :=
  ⟨Mem.serialOk_new g, fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h), fun _ _ ↦ rfl, Nat.zero_le _⟩

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.good_preserves
