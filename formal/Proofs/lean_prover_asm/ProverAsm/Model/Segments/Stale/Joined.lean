module

public import ProverAsm.Model.Segments.Stale.Good
import ProverAsm.Heavy

/-!
# What each operation of the serial memory keeps towards the last memory

- `Joined m a b`: the cells `a` and `b` hold the same word, and each of them that is not written has a link to the other. A cell-mode `DEREF` leaves its two cells so.
- `Grows m n`: `n` has `m`'s written cells with their words, covers `m`'s cells, and keeps each joined pair.

Each operation keeps both, a read of an unwritten cell too (`grows_preserves`): it writes `0` where the word is `0`, and a later store on a linked cell carries its word over the link.
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM.Parameters
open ProverAsm.Model.Execute (Mem GPowTable Preserves)

@[expose] public section

/-- Two cells with one word, each linked to the other as long as it is not written. -/
structure Joined {T : Type} (m : Mem T) (a b : Nat) : Prop where
  word : (m.cells a).word = (m.cells b).word
  left : ¬ Wr m a → b ∈ m.links a
  right : ¬ Wr m b → a ∈ m.links b

/-- `n` is a later memory of `m`'s run. -/
structure Grows {T : Type} (m n : Mem T) : Prop where
  keeps : Mem.KeepsWritten m n
  used : m.used ≤ n.used
  joined : ∀ a b, Joined m a b → Joined n a b

end

public section

variable {T : Type} {m m' n : Mem T} {a b c : Nat} {v : E}

theorem Grows.refl (m : Mem T) : Grows m m := ⟨.refl m, le_rfl, fun _ _ h ↦ h⟩

theorem Grows.trans (h : Grows m m') (h' : Grows m' n) : Grows m n :=
  ⟨h.keeps.trans h'.keeps, h.used.trans h'.used, fun a b h1 ↦ h'.joined a b (h.joined a b h1)⟩

/-- An operation that keeps the words, the written cells and the links keeps the joined pairs. -/
private theorem Joined.of_same (hc : ∀ x, (n.cells x).word = (m.cells x).word) (hw : ∀ x, Wr m x → Wr n x) (hl : ∀ x y, y ∈ m.links x → y ∈ n.links x) (h : Joined m a b) :
    Joined n a b :=
  ⟨by rw [hc, hc]; exact h.word, fun hx ↦ hl _ _ (h.left fun h ↦ hx (hw _ h)), fun hx ↦ hl _ _ (h.right fun h ↦ hx (hw _ h))⟩

theorem Grows.ensure (m : Mem T) (c : Nat) : Grows m (m.ensure c) :=
  ⟨Mem.keeps_ensure m c, by rw [Execute.Mem.used_ensure]; exact le_max_left _ _, fun _ _ ↦ Joined.of_same (fun x ↦ by rw [Execute.Mem.cells_ensure])
    (fun x h ↦ by unfold Wr; rw [Execute.Mem.cells_ensure]; exact h) fun x y h ↦ by rw [Execute.Mem.links_ensure]; exact h⟩

/-- A read leaves its cell written with the word that it gives. -/
theorem read_wr (m : Mem T) (c : Nat) : Wr (m.read c).2.2 c ∧ ((m.read c).2.2.cells c).word = (m.read c).1 := by
  unfold Wr
  rw [Execute.read_cells, Execute.read_fst, ite_eq_left rfl]
  exact ⟨rfl, rfl⟩

theorem Grows.read (m : Mem T) (c : Nat) : Grows m (m.read c).2.2 := by
  refine ⟨Mem.keeps_read m c, by rw [Execute.read_used, Execute.Mem.used_ensure]; exact le_max_left _ _, fun _ _ ↦ Joined.of_same (fun x ↦ ?_) (fun x h ↦ ?_) fun x y h ↦ ?_⟩
  · rw [Execute.read_cells]
    split
    · rename_i hx; subst hx; rfl
    · rfl
  · exact (Mem.keeps_read m c x h).1
  · rw [Execute.read_links]; exact h

theorem Grows.bump (m : Mem T) (c : Nat) : Grows m (m.bump c).2 := by
  refine ⟨Mem.keeps_bump m c, by rw [Execute.bump_used, Execute.Mem.used_ensure]; exact le_max_left _ _, fun _ _ ↦ Joined.of_same (fun x ↦ ?_) (fun x h ↦ ?_) fun x y h ↦ ?_⟩
  · rw [Execute.bump_cells]
    split
    · rename_i hx; subst hx; rfl
    · rfl
  · exact (Mem.keeps_bump m c x h).1
  · rw [Execute.bump_links]; exact h

theorem Grows.setG (m : Mem T) (g : T) : Grows m { m with g := g } := ⟨.refl m, le_rfl, fun _ _ h ↦ ⟨h.word, h.left, h.right⟩⟩

/-- A store carries its word over the links of a joined pair. -/
private theorem Joined.put (hm : Good m) (hp : m.put c v = .ok m') (h : Joined m a b) : Joined m' a b := by
  have hW := hm.within
  have hs := put_spec hW trivial hp
  have hback : ∀ x, ¬ Wr m' x → ¬ Wr m x := fun x hx h1 ↦ hx (put_wr hW trivial hp h1).1
  have hnew : ∀ x y, ¬ Wr m x → Wr m' x → y ∈ m.links x → (m'.cells x).word = (m'.cells y).word := fun x y h1 h2 h3 ↦ by
    rw [put_new hW trivial hp h1 h2, (hs.2.2.2.1 x (linked_of hW h3 h1) h2 y h3).2]
  have hold : ∀ x, ¬ (¬ Wr m x ∧ Wr m' x) → (m'.cells x).word = (m.cells x).word := fun x hx ↦ by
    rcases hs.2.1 x with he | he
    · rw [he]
    · exact absurd ⟨he.1, by unfold Wr; rw [he.2]⟩ hx
  refine ⟨?_, fun hx ↦ by rw [hs.2.2.1 a hx]; exact h.left (hback a hx), fun hx ↦ by rw [hs.2.2.1 b hx]; exact h.right (hback b hx)⟩
  by_cases ha : ¬ Wr m a ∧ Wr m' a
  · exact hnew a b ha.1 ha.2 (h.left ha.1)
  · by_cases hb : ¬ Wr m b ∧ Wr m' b
    · exact (hnew b a hb.1 hb.2 (h.right hb.1)).symm
    · rw [hold a ha, hold b hb]; exact h.word

theorem Grows.put (hm : Good m) (h : m.put c v = .ok m') : Grows m m' := ⟨Mem.keeps_put h, put_used_le h, fun _ _ ↦ Joined.put hm h⟩

theorem Grows.link (m : Mem T) (a b : Nat) : Grows m (m.link a b) := by
  obtain ⟨h1, h2, -, h4, -, -, h7⟩ := link_spec m a b
  refine ⟨fun k hk ↦ ⟨(h1 k).2 hk, h2 k⟩, by rw [h7]; omega, fun _ _ ↦ Joined.of_same h2 (fun x ↦ (h1 x).2) fun x y h ↦ (h4 x y).2 (.inl h)⟩

theorem Grows.derefCell (hm : Good m) (h : m.derefCell a b = .ok m') : Grows m m' := by
  rcases derefCell_cases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, rfl⟩
  · exact .put hm h
  · exact .put hm h
  · exact .link m a b

/-- The word that `word` gives, where nothing is past `used`. -/
theorem Good.word_eq (hm : Good m) (c : Nat) : m.word c = (m.cells c).word := by
  unfold Mem.word Mem.covered
  by_cases hc : c < m.used
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    rw [hm.ok.1 c (Nat.le_of_not_lt hc)]
    rfl

/-- **A cell-mode `DEREF` joins its two cells.** -/
theorem derefCell_joined (hm : Good m) (h : m.derefCell a b = .ok m') : Joined m' a b := by
  rcases derefCell_cases h with ⟨ha, h⟩ | ⟨-, hb, h⟩ | ⟨ha, hb, rfl⟩
  · have h1 := put_wr hm.within trivial h ((isWritten_iff hm.within trivial).1 ha)
    have h2 := (put_spec hm.within trivial h).1
    exact ⟨by rw [h1.2, h2.2, hm.word_eq], fun h ↦ absurd h1.1 h, fun h ↦ absurd h2.1 h⟩
  · have h1 := put_wr hm.within trivial h ((isWritten_iff hm.within trivial).1 hb)
    have h2 := (put_spec hm.within trivial h).1
    exact ⟨by rw [h1.2, h2.2, hm.word_eq], fun h ↦ absurd h2.1 h, fun h ↦ absurd h1.1 h⟩
  · obtain ⟨-, h2, -, h4, -⟩ := link_spec m a b
    refine ⟨?_, fun _ ↦ (h4 a b).2 (.inr (.inl ⟨rfl, rfl⟩)), fun _ ↦ (h4 b a).2 (.inr (.inr ⟨rfl, rfl⟩))⟩
    rw [h2, h2, hm.blank a (not_wr_of hm.within trivial ha), hm.blank b (not_wr_of hm.within trivial hb)]

/-- **Each operation gives a good later memory.** -/
theorem grows_preserves [GPowTable T] (m : Mem T) : Preserves (M := Mem T) fun n ↦ Good n ∧ Grows m n where
  ensure n c h := ⟨h.1.ensure c, h.2.trans (.ensure n c)⟩
  written _ _ h := h
  get _ _ h := h
  read n c h := ⟨h.1.read c, h.2.trans (.read n c)⟩
  put _ _ _ _ h hs := ⟨h.1.put hs, h.2.trans (.put h.1 hs)⟩
  bump n c h := ⟨h.1.bump c, h.2.trans (.bump n c)⟩
  derefCell _ _ _ _ h hs := ⟨h.1.derefCell hs, h.2.trans (.derefCell h.1 hs)⟩
  row _ _ h := h
  gNote n _ h := ⟨h.1.setG _, h.2.trans (.setG n _)⟩
  gGrow n _ h := ⟨h.1.setG _, h.2.trans (.setG n _)⟩
  gPow _ _ h := h
  gLogBelow n _ _ h := ⟨h.1.setG _, h.2.trans (.setG n _)⟩

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.grows_preserves
#guard_axioms ProverAsm.Model.Segments.Stale.derefCell_joined
