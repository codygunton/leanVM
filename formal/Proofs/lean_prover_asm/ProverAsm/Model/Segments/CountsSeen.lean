module

public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Sim.Store

/-!
# A segment's highest count is one it sees

`Segment::bump` raises `counts` to an own cell's new count (`segments.rs:659`), and no operation
lowers a count. So a segment's `counts` is `0` or at most the count of some cell it sees
(`SegMem.CountsSeen`), which its walk keeps (`segWalk_countsSeen`): a bound on the cells' counts
bounds `counts`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

open ProverAsm.Model.Execute (WalkState Plan Cell GPowTable Preserves)

@[expose] public section

namespace SegMem

variable {T : Type}

/-- **The highest count is `0` or at most a cell's that the segment sees.** -/
def CountsSeen (s : SegMem T) : Prop :=
  s.seg.counts = 0 ∨ ∃ k, s.seg.counts ≤ (s.view k).count

/-- `s'` has `s`'s highest count and every cell's count. -/
def SameCnt (s s' : SegMem T) : Prop :=
  s'.seg.counts = s.seg.counts ∧ ∀ k, (s'.view k).count = (s.view k).count

variable {s s' s'' : SegMem T}

theorem SameCnt.refl (s : SegMem T) : SameCnt s s := ⟨rfl, fun _ ↦ rfl⟩

theorem SameCnt.trans (h : SameCnt s s') (h' : SameCnt s' s'') : SameCnt s s'' :=
  ⟨h'.1.trans h.1, fun k ↦ (h'.2 k).trans (h.2 k)⟩

theorem CountsSeen.same (h : s.CountsSeen) (hs : SameCnt s s') : s'.CountsSeen := by
  unfold CountsSeen
  rw [hs.1]
  exact h.imp_right fun ⟨k, hk⟩ ↦ ⟨k, by rw [hs.2]; exact hk⟩

theorem slot_counts (s : SegMem T) (c : Nat) : (s.slot c).2.seg.counts = s.seg.counts := by
  unfold slot
  split
  · rfl
  · exact (over_rest s c).2.1

theorem slot_sameCnt (s : SegMem T) (c : Nat) : SameCnt s (s.slot c).2 :=
  ⟨slot_counts s c, fun k ↦ by rw [slot_view]⟩

/-- A write through `slot`'s reference that keeps the cell's count. -/
theorem slot_set_sameCnt (s : SegMem T) (c : Nat) {x : Cell} (hx : x.count = (s.view c).count) :
    SameCnt s ((s.slot c).2.setSlot c x) := by
  refine ⟨(setSlot_rest _ c x).2.2.1.trans (slot_counts s c), fun k ↦ ?_⟩
  rw [setSlot_view _ (slot_entered s c), slot_view]
  unfold setAt
  split
  · subst_vars; exact hx
  · rfl

theorem observe_sameCnt (s : SegMem T) (c : Nat) : SameCnt s (s.observe c).2 := by
  have h := slot_sameCnt s c
  unfold SegMem.observe
  dsimp only
  split <;> (try split) <;> exact h

theorem store_sameCnt (s : SegMem T) (c : Nat) (v : E) : SameCnt s (s.store c v).2 := by
  rw [store_eq]
  split
  · exact slot_sameCnt s c
  · have h : SameCnt s ((s.slot c).2.setSlot c { s.view c with word := v, state := .written }) :=
      slot_set_sameCnt s c rfl
    dsimp only
    split <;> exact h

theorem spreadTo_sameCnt (v : E) : ∀ (ps todo : List Nat) (s : SegMem T),
    SameCnt s (spreadTo v ps (todo, s)).2
  | [], _, s => .refl s
  | p :: ps, todo, s => by
    rw [spreadTo_cons]
    exact (store_sameCnt s p v).trans (spreadTo_sameCnt v ps _ _)

theorem spreadLoop_sameCnt (v : E) : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    SameCnt s (spreadLoop v n todo s)
  | 0, _, s => .refl s
  | _ + 1, [], s => by rw [spreadLoop_nil]; exact .refl s
  | n + 1, c :: todo, s => by
    rw [spreadLoop_cons]
    have h0 : SameCnt s (s.clearLinks c) := ⟨rfl, fun _ ↦ rfl⟩
    exact (SameCnt.trans h0 (spreadTo_sameCnt v _ _ _)).trans (spreadLoop_sameCnt v n _ _)

theorem put_sameCnt (s : SegMem T) (c : Nat) (v : E) : SameCnt s (s.put c v) := by
  have h0 : SameCnt s (s.ensure c) := ⟨rfl, fun _ ↦ rfl⟩
  have h : SameCnt s ((s.ensure c).store c v).2 := h0.trans (store_sameCnt _ c v)
  unfold SegMem.put
  dsimp only
  split
  · exact h.trans (spreadLoop_sameCnt v _ _ _)
  · exact h

theorem linkTo_sameCnt (s : SegMem T) (x y : Nat) : SameCnt s (s.linkTo x y) := by
  have h0 : SameCnt s (s.ensure x) := ⟨rfl, fun _ ↦ rfl⟩
  unfold linkTo
  dsimp only
  split
  · exact h0.trans (slot_set_sameCnt (s.ensure x) x (x := { ((s.ensure x).slot x).1 with
      state := .linked }) (by rw [slot_fst]))
  · exact h0.trans (slot_sameCnt (s.ensure x) x)

theorem derefCell_sameCnt (s : SegMem T) (a b : Nat) : SameCnt s (s.derefCell a b) := by
  have h0 : SameCnt s (if !(s.own a && s.own b) then s.event (.link a b) else s) := by
    split
    · exact ⟨rfl, fun _ ↦ rfl⟩
    · exact .refl s
  rw [derefCell_eq]
  generalize (if !(s.own a && s.own b) then s.event (.link a b) else s) = s0 at h0 ⊢
  beta_reduce
  have h1 := h0.trans ((slot_sameCnt s0 a).trans (slot_sameCnt _ b))
  split
  · exact h1.trans (put_sameCnt _ b _)
  · split
    · exact h1.trans (put_sameCnt _ a _)
    · exact h1.trans ((linkTo_sameCnt _ a b).trans (linkTo_sameCnt _ b a))

theorem CountsSeen.bump (h : s.CountsSeen) (c : Nat) : (s.bump c).2.CountsSeen := by
  -- the cells `bump` leaves, and the highest count before it raises it
  have hv : (((s.ensure c).slot c).2.setSlot c
      { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }).view =
      setAt s.view c { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 } := by
    rw [setSlot_view _ (slot_entered _ _), slot_view, view_ensure]
  have hc : (((s.ensure c).slot c).2.setSlot c
      { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }).seg.counts =
      s.seg.counts := (setSlot_rest _ c _).2.2.1.trans (slot_counts (s.ensure c) c)
  have hx : ((s.ensure c).slot c).1.count = (s.view c).count := by rw [slot_fst, view_ensure]
  -- no count falls
  have hup : ∀ k, (s.view k).count ≤ (setAt s.view c { ((s.ensure c).slot c).1 with
      count := ((s.ensure c).slot c).1.count + 1 } k).count := fun k ↦ by
    unfold setAt
    split
    · subst_vars
      dsimp only
      omega
    · exact Nat.le_refl _
  have hself : (setAt s.view c { ((s.ensure c).slot c).1 with
      count := ((s.ensure c).slot c).1.count + 1 } c).count =
        ((s.ensure c).slot c).1.count + 1 := by simp [setAt]
  unfold SegMem.bump
  dsimp only
  split
  · right
    rcases h with h | ⟨k, hk⟩
    · refine ⟨c, ?_⟩
      show max _ _ ≤ ((SegMem.view _) c).count
      erw [hv, hc, hself, h]
      omega
    · by_cases hle : s.seg.counts ≤ ((s.ensure c).slot c).1.count + 1
      · refine ⟨c, ?_⟩
        show max _ _ ≤ ((SegMem.view _) c).count
        erw [hv, hc, hself]
        omega
      · refine ⟨k, ?_⟩
        show max _ _ ≤ ((SegMem.view _) k).count
        erw [hv, hc]
        have := hup k
        omega
  · rcases h with h | ⟨k, hk⟩
    · exact .inl (hc.trans h)
    · refine .inr ⟨k, ?_⟩
      show _ ≤ ((SegMem.view _) k).count
      erw [hv, hc]
      exact hk.trans (hup k)

theorem CountsSeen.read (h : s.CountsSeen) (c : Nat) : (s.read c).2.2.CountsSeen := by
  have h0 : SameCnt s (s.ensure c) := ⟨rfl, fun _ ↦ rfl⟩
  have h1 : SameCnt s ((s.ensure c).slot c).2 := h0.trans (slot_sameCnt _ c)
  have h2 : SameCnt s ((s.ensure c).slot c).2.abandon := ⟨h1.1, h1.2⟩
  unfold SegMem.read
  dsimp only
  split
  · exact CountsSeen.bump (h.same h2) c
  · exact CountsSeen.bump (h.same h1) c

variable [GPowTable T] [SharedGPowTable T]

/-- **Every segment operation keeps `CountsSeen`.** -/
theorem countsSeen_preserves : Preserves (M := SegMem T) CountsSeen where
  ensure _ _ h := h
  written s c h := by
    show CountsSeen (match s.observe c with | (x, s) => (x.state == Execute.CellState.written, s)).2
    have := h.same (observe_sameCnt s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show CountsSeen (match s.observe c with | (x, s) => (x.word, s)).2
    have := h.same (observe_sameCnt s c)
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read _ c h := h.read c
  put s c v m' h e := by cases e; exact h.same (put_sameCnt s c v)
  bump _ c h := h.bump c
  derefCell s a b m' h e := by cases e; exact h.same (derefCell_sameCnt s a b)
  row _ _ h := h
  gNote s k h := by
    show CountsSeen (s.gNote k)
    unfold SegMem.gNote; split <;> exact h
  gGrow s k h := by
    show CountsSeen (s.gGrow k)
    unfold SegMem.gGrow; split <;> exact h
  gPow s k h := by
    show CountsSeen (s.gPow k).2
    unfold SegMem.gPow; split <;> exact h
  gLogBelow s x b h := by
    show CountsSeen (s.gLogBelow x b).2
    unfold SegMem.gLogBelow
    split
    · exact h
    · split <;> exact h

end SegMem

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's walk from its start keeps `CountsSeen`.** -/
theorem segWalk_countsSeen {plan : Plan} {stop : Stop} {s : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} {y : WalkState T × SegOut} {b : Bool}
    (h : Walk (segInterp (T := T) plan) stop (segInit s p bs c) (.ok (b, y))) :
    (toSegMem y).CountsSeen :=
  segWalk_pres SegMem.countsSeen_preserves h (.inl rfl)

end

end ProverAsm.Model.Segments
