module

public import ProverAsm.Model.Segments.E3Links

/-!
# A segment's overlay only grows

A segment enters a cell that is not its own into its overlay once (`over`), with the count the
cell has as it enters (`fresh`) and no shortfall (`delta` zero), and afterwards changes only the
entry's cell (`setSlot`). So from any state `s0` of a segment's walk on (`OverFrom s0`): each
entry of `s0` stays, with its start count and shortfall; each entry made since is a cell not
`s0`'s own, entered with `s0`'s `fresh` count of it and no shortfall; `s0`'s memory but for its
own cells, its seeds, next frame and `parLo` stay, so `fresh` of a cell not its own stays
(`fresh_eq`). Every operation keeps it (`overFrom_preserves`), so a walk does (`segWalk_overFrom`).

The merge reads the entries at the segment's end (`segments.rs:398`); a row's count of an overlay
cell, read at any pass before, started from the same entry.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

open ProverAsm.Model.Execute (WalkState Plan Mem Cell CellState GPowTable Preserves)

@[expose] public section

namespace SegMem

variable {T : Type}

/-- **What a segment keeps of its state `s0`'s overlay**, and what `fresh` reads. -/
structure OverFrom (s0 s : SegMem T) : Prop where
  grows : Grows s0 s
  fixed : s.fixed = s0.fixed
  parLo : s.seg.parLo = s0.seg.parLo
  /-- An entry of `s0` stays, with its start count and shortfall. -/
  keep : ∀ k o, s0.seg.overlay k = some o →
    ∃ o', s.seg.overlay k = some o' ∧ o'.init = o.init ∧ o'.delta = o.delta
  /-- An entry since `s0` is a cell not `s0`'s own, entered at `s0`'s `fresh` count with no
  shortfall. -/
  new : ∀ k o, s.seg.overlay k = some o → s0.seg.overlay k = none →
    s0.own k = false ∧ o.init = (s0.fresh k).count ∧ o.delta = 0

variable {s0 s : SegMem T}

/-- `fresh` of a cell not its own reads only what a segment keeps. -/
theorem fresh_eq {s s' : SegMem T} (hg : Grows s s') (hf : s'.fixed = s.fixed)
    (hp : s'.seg.parLo = s.seg.parLo) {k : Nat} (hk : s.own k = false) : s'.fresh k = s.fresh k := by
  obtain ⟨hseeds, hnext⟩ := Prod.mk.inj hf
  have hpages : s'.mem.pages = s.mem.pages := by have h := congrArg Mem.pages hg.2.2; exact h
  have hcell : s'.mem.cells k = s.mem.cells k := hg.2.1 k (by simpa [SegMem.own, ownIn] using hk)
  unfold SegMem.fresh SegMem.foreign
  rw [hseeds, hnext, hp, hpages, hcell]

theorem OverFrom.refl (s : SegMem T) : OverFrom s s where
  grows := .refl s
  fixed := rfl
  parLo := rfl
  keep _ o h := ⟨o, h, rfl, rfl⟩
  new _ _ h h' := by rw [h] at h'; cases h'

theorem OverFrom.own_eq (h : OverFrom s0 s) (k : Nat) : s.own k = s0.own k := by
  simp [SegMem.own, h.grows.1]

/-- A step that keeps the overlay and what `fresh` reads. -/
theorem OverFrom.of (h : OverFrom s0 s) {s' : SegMem T} (hg : Grows s s') (hf : s'.fixed = s.fixed)
    (hp : s'.seg.parLo = s.seg.parLo) (ho : s'.seg.overlay = s.seg.overlay) : OverFrom s0 s' where
  grows := h.grows.trans hg
  fixed := hf.trans h.fixed
  parLo := hp.trans h.parLo
  keep k o hk := ho ▸ h.keep k o hk
  new k o hk h0 := h.new k o (ho ▸ hk) h0

/-- A step that changes only the segment's bookkeeping. -/
theorem OverFrom.same (h : OverFrom s0 s) {s' : SegMem T} (hm : s'.mem = s.mem)
    (hown : s'.seg.own = s.seg.own) (hf : s'.fixed = s.fixed) (hp : s'.seg.parLo = s.seg.parLo)
    (ho : s'.seg.overlay = s.seg.overlay) : OverFrom s0 s' :=
  h.of (.of_eq hm hown) hf hp ho

theorem OverFrom.over (h : OverFrom s0 s) {c : Nat} (hc : s.own c = false) :
    OverFrom s0 (s.over c).2 := by
  unfold SegMem.over
  dsimp only
  generalize hs1 : (if s.foreign c = true then s.abandon else s) = s1
  have hfr : s1.fresh c = s.fresh c := by subst hs1; split <;> rfl
  have h1 : OverFrom s0 s1 := by subst hs1; split <;> exact h.same rfl rfl rfl rfl rfl
  split
  · exact h1
  · rename_i hn
    refine ⟨h1.grows.trans (.of_eq rfl rfl), h1.fixed, h1.parLo, fun k o hk ↦ ?_,
      fun k o hk h0 ↦ ?_⟩
    · obtain ⟨o', ho', hi, hd⟩ := h1.keep k o hk
      refine ⟨o', ?_, hi, hd⟩
      simp only [setAt]
      split
      · subst_vars; rw [hn] at ho'; cases ho'
      · exact ho'
    · simp only [setAt] at hk
      split at hk
      · rename_i hkc
        subst hkc
        cases hk
        have hc0 : s0.own k = false := by rw [← h.own_eq]; exact hc
        refine ⟨hc0, ?_, rfl⟩
        rw [hfr, fresh_eq h.grows h.fixed h.parLo hc0]
      · exact h1.new k o hk h0

theorem OverFrom.slot (h : OverFrom s0 s) (c : Nat) : OverFrom s0 (s.slot c).2 := by
  unfold SegMem.slot; split
  · exact h
  · rename_i hc
    exact h.over (by simpa using hc)

theorem OverFrom.setSlot (h : OverFrom s0 s) (c : Nat) (x : Cell) : OverFrom s0 (s.setSlot c x) := by
  refine ⟨h.grows.trans (setSlot_grows s c x), (fixed_setSlot c x).trans h.fixed, ?_,
    fun k o hk ↦ ?_, fun k o hk h0 ↦ ?_⟩
  · unfold SegMem.setSlot; split <;> exact h.parLo
  · obtain ⟨o', ho', hi, hd⟩ := h.keep k o hk
    unfold SegMem.setSlot
    split
    · exact ⟨o', ho', hi, hd⟩
    · simp only [setAt]
      split
      · subst_vars; rw [ho']; exact ⟨_, rfl, hi, hd⟩
      · exact ⟨o', ho', hi, hd⟩
  · unfold SegMem.setSlot at hk
    split at hk
    · exact h.new k o hk h0
    · simp only [setAt] at hk
      split at hk
      · subst_vars
        rcases hs : s.seg.overlay k with _ | o'
        · rw [hs] at hk; cases hk
        · rw [hs] at hk
          cases hk
          exact h.new k o' hs h0
      · exact h.new k o hk h0

theorem OverFrom.observe (h : OverFrom s0 s) (c : Nat) : OverFrom s0 (s.observe c).2 := by
  unfold SegMem.observe
  dsimp only
  have h1 := h.slot c
  revert h1
  rcases s.slot c with ⟨x, s1⟩
  intro h1
  dsimp only
  split <;> (try split) <;> exact h1.same rfl rfl rfl rfl rfl

theorem OverFrom.store (h : OverFrom s0 s) (c : Nat) (v : E) : OverFrom s0 (s.store c v).2 := by
  unfold SegMem.store
  dsimp only
  have h1 := h.slot c
  revert h1
  rcases s.slot c with ⟨x, s1⟩
  intro h1
  dsimp only
  split
  · exact h1.same rfl rfl rfl rfl rfl
  · have h2 := h1.setSlot c { x with word := v, state := .written }
    split
    · exact h2.same rfl rfl rfl rfl rfl
    · exact h2

theorem OverFrom.spreadTo (v : E) : ∀ (ps : List Nat) (acc : List Nat × SegMem T),
    OverFrom s0 acc.2 → OverFrom s0 (spreadTo v ps acc).2
  | [], _, h => h
  | p :: ps, (todo, s), h => by
    unfold SegMem.spreadTo
    dsimp only
    have h1 := h.store p v
    revert h1
    rcases s.store p v with ⟨b, s1⟩
    intro h1
    exact OverFrom.spreadTo v ps _ h1

theorem OverFrom.spreadLoop (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    OverFrom s0 s → OverFrom s0 (spreadLoop v n todo s)
  | 0, _, _, h => h
  | _ + 1, [], _, h => h
  | n + 1, c :: todo, s, h => by
    unfold SegMem.spreadLoop
    dsimp only
    have h1 := OverFrom.spreadTo v (s.seg.links c)
      (todo, { s with seg.links := setAt s.seg.links c [] }) (h.same rfl rfl rfl rfl rfl)
    revert h1
    rcases SegMem.spreadTo v (s.seg.links c) (todo, { s with seg.links := setAt s.seg.links c [] })
      with ⟨todo', s1⟩
    intro h1
    exact OverFrom.spreadLoop v n todo' s1 h1

theorem OverFrom.put (h : OverFrom s0 s) (c : Nat) (v : E) : OverFrom s0 (s.put c v) := by
  unfold SegMem.put
  dsimp only
  have h1 := (h.same (s' := s.ensure c) rfl rfl rfl rfl rfl).store c v
  revert h1
  rcases (s.ensure c).store c v with ⟨b, s1⟩
  intro h1
  dsimp only
  split
  · exact OverFrom.spreadLoop v _ _ _ h1
  · exact h1

theorem OverFrom.linkTo (h : OverFrom s0 s) (x y : Nat) : OverFrom s0 (s.linkTo x y) := by
  unfold SegMem.linkTo
  dsimp only
  have h1 := (h.same (s' := s.ensure x) rfl rfl rfl rfl rfl).slot x
  revert h1
  rcases (s.ensure x).slot x with ⟨cx, s1⟩
  intro h1
  dsimp only
  have h2 : OverFrom s0 (if cx.state = .unwritten then s1.setSlot x { cx with state := .linked }
      else s1) := by
    split
    · exact h1.setSlot _ _
    · exact h1
  exact h2.same rfl rfl rfl rfl rfl

theorem OverFrom.bump (h : OverFrom s0 s) (c : Nat) : OverFrom s0 (s.bump c).2 := by
  unfold SegMem.bump
  dsimp only
  have h1 := (h.same (s' := s.ensure c) rfl rfl rfl rfl rfl).slot c
  revert h1
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h1
  dsimp only
  have h2 := h1.setSlot c { x with count := x.count + 1 }
  split <;> exact h2.same rfl rfl rfl rfl rfl

theorem OverFrom.read (h : OverFrom s0 s) (c : Nat) : OverFrom s0 (s.read c).2.2 := by
  unfold SegMem.read
  dsimp only
  have h1 := (h.same (s' := s.ensure c) rfl rfl rfl rfl rfl).slot c
  revert h1
  rcases (s.ensure c).slot c with ⟨x, s1⟩
  intro h1
  have h2 : OverFrom s0 (if x.state ≠ .written then s1.abandon else s1) := by
    split
    · exact h1.same rfl rfl rfl rfl rfl
    · exact h1
  have h3 := h2.bump c
  revert h3
  rcases (if x.state ≠ .written then s1.abandon else s1).bump c with ⟨n, s2⟩
  exact id

theorem OverFrom.derefCell (h : OverFrom s0 s) (a2 a3 : Nat) : OverFrom s0 (s.derefCell a2 a3) := by
  unfold SegMem.derefCell
  dsimp only
  generalize hs : (if (!(s.own a2 && s.own a3)) = true then s.event (.link a2 a3) else s) = s1
  have h0 : OverFrom s0 s1 := by subst hs; split <;> exact h.same rfl rfl rfl rfl rfl
  have h1 := h0.slot a2
  revert h1
  rcases s1.slot a2 with ⟨c2, s2⟩
  intro h1
  have h2 := h1.slot a3
  revert h2
  rcases s2.slot a3 with ⟨c3, s3⟩
  intro h2
  dsimp only
  split
  · exact h2.put _ _
  · split
    · exact h2.put _ _
    · exact (h2.linkTo _ _).linkTo _ _

variable [GPowTable T] [SharedGPowTable T]

/-- **Every segment operation keeps `OverFrom s0`.** -/
theorem overFrom_preserves (s0 : SegMem T) : Preserves (M := SegMem T) (OverFrom s0) where
  ensure _ _ h := h.same rfl rfl rfl rfl rfl
  written s c h := by
    show OverFrom s0 (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := h.observe c
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show OverFrom s0 (match s.observe c with | (x, s) => (x.word, s)).2
    have := h.observe c
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read s c h := h.read c
  put s c v m' h e := by cases e; exact h.put c v
  bump s c h := h.bump c
  derefCell s a b m' h e := by cases e; exact h.derefCell a b
  row _ _ h := h.same rfl rfl rfl rfl rfl
  gNote s k h := by
    show OverFrom s0 (s.gNote k)
    unfold SegMem.gNote; split <;> exact h.same rfl rfl rfl rfl rfl
  gGrow s k h := by
    show OverFrom s0 (s.gGrow k)
    unfold SegMem.gGrow; split
    · exact h
    · exact h.same rfl rfl rfl rfl rfl
  gPow s k h := by
    show OverFrom s0 (s.gPow k).2
    unfold SegMem.gPow; split
    · exact h
    · exact h.same rfl rfl rfl rfl rfl
  gLogBelow s x b h := by
    show OverFrom s0 (s.gLogBelow x b).2
    unfold SegMem.gLogBelow
    split
    · exact h
    · split
      · exact h
      · exact h.same rfl rfl rfl rfl rfl

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk keeps `OverFrom` of its start.** -/
theorem segWalk_overFrom {plan : Plan} {stop : Stop} {x y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop x (.ok (b, y))) :
    SegMem.OverFrom (toSegMem x) (toSegMem y) :=
  segWalk_pres (SegMem.overFrom_preserves _) h (.refl _)

end

end ProverAsm.Model.Segments
