module

public import ProverAsm.Model.Segments.PassCounts
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3Links

/-!
# A merge's counts

What a segment's end and a merge give for the access counts, with no serial run beside them:

- `SegMem.KeysMax`: an overlay cell is in the overlay's keys, and an own cell's count is at most the
  segment's highest or what it started at (`segWalk_keysMax`);
- `Above`: replayed events and `putCount` change a cell only below `used`;
- `merge_counts`: a merge's cells' counts, its `used` and its highest count.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell CellState GPowTable Preserves ExecError)

@[expose] public section

/-! ## A segment's keys and highest count -/

namespace SegMem

variable {T : Type}

/-- From `s0`: the own cells are `s0`'s, each overlay cell is none of them and in the keys, each own
cell counts at most the segment's highest count or what it did in `s0`. -/
structure KeysMax (s0 s : SegMem T) : Prop where
  own : s.own = s0.own
  keys : ∀ k o, s.seg.overlay k = some o → s0.own k = false ∧ k ∈ s.seg.overlayKeys
  max : ∀ k, s0.own k = true → s.cnt k ≤ Nat.max s.seg.counts (s0.cnt k)

variable {s0 s s' : SegMem T}

/-- A step that writes no count. -/
theorem KeysMax.wrote (h : KeysMax s0 s) {S : Nat → Prop} {v : E} (w : Wrote S v s s') :
    KeysMax s0 s' where
  own := w.own.trans h.own
  keys k o ho := by
    by_cases hk : s.own k = true
    · rw [w.ownOver k hk] at ho
      have := h.keys k o ho
      rw [h.own, this.1] at hk
      cases hk
    · have hk : s.own k = false := by simpa using hk
      refine ⟨by rw [← h.own]; exact hk, ?_⟩
      cases h1 : s.seg.overlay k with
      | none => exact (w.newOver k o hk h1 ho).2
      | some o1 => exact w.keysOld k (h.keys k o1 h1).2
  max k hk := by
    show (s'.view k).count ≤ _
    rw [w.count k, w.counts]
    exact h.max k hk

/-- A step that keeps the own cells, the overlay, its keys, the counts seen and the highest. -/
theorem KeysMax.same (h : KeysMax s0 s) (ho : s'.own = s.own) (hv : s'.seg.overlay = s.seg.overlay)
    (hk : s'.seg.overlayKeys = s.seg.overlayKeys) (hc : s'.cnt = s.cnt)
    (hm : s'.seg.counts = s.seg.counts) : KeysMax s0 s' where
  own := ho.trans h.own
  keys k o e := by rw [hk]; exact h.keys k o (hv ▸ e)
  max k e := by rw [hc, hm]; exact h.max k e

theorem KeysMax.slot (h : KeysMax s0 s) (c : Nat) : KeysMax s0 (s.slot c).2 :=
  h.wrote (wrote_slot (S := fun _ ↦ True) (v := 0) s c)

/-- An overlay after a write through `slot`'s reference has the same cells. -/
theorem setSlot_isSome (s : SegMem T) (c k : Nat) (x : Cell) :
    ((s.setSlot c x).seg.overlay k).isSome = (s.seg.overlay k).isSome := by
  unfold setSlot
  split
  · rfl
  · show (setAt s.seg.overlay c _ k).isSome = _
    unfold setAt
    split
    · subst_vars; simp
    · rfl

/-- The keys after a write through `slot`'s reference. -/
theorem KeysMax.setSlot_keys (h : KeysMax s0 s) (c : Nat) (x : Cell) :
    ∀ k o, (s.setSlot c x).seg.overlay k = some o →
      s0.own k = false ∧ k ∈ (s.setSlot c x).seg.overlayKeys := fun k o e ↦ by
  have h1 := setSlot_isSome s c k x
  rw [e] at h1
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp h1.symm
  rw [(setSlot_rest s c x).2.2.2.2.2.1]
  exact h.keys k o' ho'

theorem KeysMax.observe (h : KeysMax s0 s) (c : Nat) : KeysMax s0 (s.observe c).2 := by
  have h1 := h.slot c
  unfold SegMem.observe
  dsimp only
  split <;> (try split) <;> first | exact h1 | exact h1.same rfl rfl rfl rfl rfl

theorem wrote_spreadLoop {v : E} {y : SegMem T} : ∀ (n : Nat) (todo : List Nat) (s : SegMem T),
    Wrote (fun _ ↦ True) v y s → Wrote (fun _ ↦ True) v y (spreadLoop v n todo s)
  | 0, _, _, h => h
  | _ + 1, [], _, h => by rw [spreadLoop_nil]; exact h
  | n + 1, c :: todo, s, h => by
    rw [spreadLoop_cons]
    refine wrote_spreadLoop n _ _ (wrote_spreadTo _ _ _ ?_ fun _ _ ↦ trivial).1
    exact h.trans (Wrote.of_same rfl rfl rfl rfl rfl (fun _ _ ↦ rfl) (fun k j hj ↦ by
      change j ∈ setAt s.seg.links c [] k at hj
      unfold setAt at hj
      split at hj
      · cases hj
      · exact hj) ⟨[], by simp [clearLinks], by simp⟩ id rfl rfl rfl rfl)

theorem KeysMax.put (h : KeysMax s0 s) (c : Nat) (v : E) : KeysMax s0 (s.put c v) := by
  have h0 : KeysMax s0 (s.ensure c) := h.same rfl rfl rfl rfl rfl
  have h1 : Wrote (fun _ ↦ True) v (s.ensure c) ((s.ensure c).store c v).2 := wrote_store _ trivial
  unfold SegMem.put
  dsimp only
  split
  · exact h0.wrote (wrote_spreadLoop _ _ _ h1)
  · exact h0.wrote h1

theorem KeysMax.linkTo (h : KeysMax s0 s) (x y : Nat) : KeysMax s0 (s.linkTo x y) := by
  have h1 : KeysMax s0 ((s.ensure x).slot x).2 := (h.same (s' := s.ensure x) rfl rfl rfl rfl rfl).slot x
  unfold SegMem.linkTo
  dsimp only
  split
  · refine KeysMax.same (s := ((s.ensure x).slot x).2.setSlot x
      { ((s.ensure x).slot x).1 with state := .linked }) ?_ rfl rfl rfl rfl rfl
    have hc := slot_set_sameCnt (s.ensure x) x (x := { ((s.ensure x).slot x).1 with state := .linked })
      (by rw [slot_fst])
    refine ⟨(setSlot_own _ _).trans h1.own, h1.setSlot_keys _ _, fun k hk ↦ ?_⟩
    rw [hc.cnt, hc.1]
    exact h.max k hk
  · exact h1.same rfl rfl rfl rfl rfl

/-- A `bump` raises the highest count to an own cell's new one. -/
theorem bump_counts (s : SegMem T) (c : Nat) :
    (s.bump c).2.seg.counts =
      if s.own c then Nat.max s.seg.counts ((s.view c).count + 1) else s.seg.counts := by
  have hc : (((s.ensure c).slot c).2.setSlot c
      { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }).seg.counts =
      s.seg.counts := (setSlot_rest _ c _).2.2.1.trans (slot_counts (s.ensure c) c)
  have hx : ((s.ensure c).slot c).1.count = (s.view c).count := by rw [slot_fst, view_ensure]
  have ho : (s.ensure c).own c = s.own c := rfl
  unfold SegMem.bump
  dsimp only
  rw [ho]
  split
  · show Nat.max (SegMem.setSlot _ c _).seg.counts _ = _
    rw [hc, hx]
  · exact hc

theorem KeysMax.bump (h : KeysMax s0 s) (c : Nat) : KeysMax s0 (s.bump c).2 := by
  have h1 : KeysMax s0 ((s.ensure c).slot c).2 := (h.same (s' := s.ensure c) rfl rfl rfl rfl rfl).slot c
  refine ⟨?_, ?_, fun k hk ↦ ?_⟩
  · have h2 := (bump_grows s c).1
    refine Eq.trans ?_ h.own
    funext k
    show ownIn (s.bump c).2.seg.own k = ownIn s.seg.own k
    rw [h2]
  · have h2 := h1.setSlot_keys c
      { ((s.ensure c).slot c).1 with count := ((s.ensure c).slot c).1.count + 1 }
    unfold SegMem.bump
    dsimp only
    split <;> exact h2
  · rw [cnt_bump, bump_counts]
    have h3 := h.max k hk
    by_cases hkc : k = c
    · subst hkc
      rw [ite_eq_left rfl, ite_eq_left (by rw [h.own]; exact hk)]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    · rw [ite_eq_right hkc, Nat.add_zero]
      split
      · refine Nat.le_trans h3 (Nat.max_le.mpr ⟨?_, Nat.le_max_right _ _⟩)
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      · exact h3

theorem KeysMax.read (h : KeysMax s0 s) (c : Nat) : KeysMax s0 (s.read c).2.2 := by
  have h1 : KeysMax s0 ((s.ensure c).slot c).2 := (h.same (s' := s.ensure c) rfl rfl rfl rfl rfl).slot c
  unfold SegMem.read
  dsimp only
  split
  · exact KeysMax.bump (h1.same (s' := ((s.ensure c).slot c).2.abandon) rfl rfl rfl rfl rfl) c
  · exact KeysMax.bump h1 c

theorem KeysMax.derefCell (h : KeysMax s0 s) (a b : Nat) : KeysMax s0 (s.derefCell a b) := by
  have h0 : KeysMax s0 (if !(s.own a && s.own b) then s.event (.link a b) else s) := by
    split
    · exact h.same rfl rfl rfl rfl rfl
    · exact h
  rw [derefCell_eq]
  generalize (if !(s.own a && s.own b) then s.event (.link a b) else s) = s1 at h0 ⊢
  beta_reduce
  have h1 := (h0.slot a).slot b
  split
  · exact h1.put _ _
  · split
    · exact h1.put _ _
    · exact (h1.linkTo _ _).linkTo _ _

variable [GPowTable T] [SharedGPowTable T]

/-- **Every segment operation keeps `KeysMax s0`.** -/
theorem keysMax_preserves (s0 : SegMem T) : Preserves (M := SegMem T) (KeysMax s0) where
  ensure _ _ h := h.same rfl rfl rfl rfl rfl
  written s c h := by
    show KeysMax s0 (match s.observe c with | (x, s) => (x.state == CellState.written, s)).2
    have := h.observe c
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  get s c h := by
    show KeysMax s0 (match s.observe c with | (x, s) => (x.word, s)).2
    have := h.observe c
    revert this
    rcases s.observe c with ⟨x, s1⟩
    exact id
  read _ c h := h.read c
  put s c v m' h e := by cases e; exact h.put c v
  bump _ c h := h.bump c
  derefCell s a b m' h e := by cases e; exact h.derefCell a b
  row _ _ h := h.same rfl rfl rfl rfl rfl
  gNote s k h := by
    show KeysMax s0 (s.gNote k)
    unfold SegMem.gNote; split <;> exact h.same rfl rfl rfl rfl rfl
  gGrow s k h := by
    show KeysMax s0 (s.gGrow k)
    unfold SegMem.gGrow; split
    · exact h
    · exact h.same rfl rfl rfl rfl rfl
  gPow s k h := by
    show KeysMax s0 (s.gPow k).2
    unfold SegMem.gPow; split
    · exact h
    · exact h.same rfl rfl rfl rfl rfl
  gLogBelow s x b h := by
    show KeysMax s0 (s.gLogBelow x b).2
    unfold SegMem.gLogBelow
    split
    · exact h
    · split
      · exact h
      · exact h.same rfl rfl rfl rfl rfl

end SegMem

variable {T : Type}

/-- **A segment's walk from its start keeps `KeysMax`.** -/
theorem segWalk_keysMax [GPowTable T] [SharedGPowTable T] {plan : Plan} {stop : Stop}
    {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat} {y : WalkState T × SegOut}
    {b : Bool} (h : Walk (segInterp (T := T) plan) stop (segInit s p bs c) (.ok (b, y))) :
    SegMem.KeysMax (toSegMem (segInit s p bs c)) (toSegMem y) :=
  segWalk_pres (SegMem.keysMax_preserves _) h
    ⟨rfl, fun _ _ e ↦ (by cases e), fun _ _ ↦ Nat.le_max_right _ _⟩

/-! ## Cells change below `used` only -/

/-- `m'` covers at least `m`'s cells and has its cells from `used` on. -/
structure Above (m m' : Mem T) : Prop where
  used : m.used ≤ m'.used
  cells : ∀ k, m'.used ≤ k → m'.cells k = m.cells k

namespace Above

variable {m m' m'' : Mem T}

theorem refl (m : Mem T) : Above m m := ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩

theorem trans (h : Above m m') (h' : Above m' m'') : Above m m'' :=
  ⟨h.used.trans h'.used, fun k hk ↦ (h'.cells k hk).trans (h.cells k (h'.used.trans hk))⟩

theorem ensure (m : Mem T) (c : Nat) : Above m (m.ensure c) :=
  ⟨by rw [Mem.used_ensure]; exact Nat.le_max_left _ _, fun k _ ↦ by rw [Mem.cells_ensure]⟩

/-- A covered cell written. -/
theorem setCell (m : Mem T) (c : Nat) (x : Cell) : Above m ((m.ensure c).setCell c x) := by
  have hu : ((m.ensure c).setCell c x).used = max m.used (c + 1) := by
    show (m.ensure c).used = _
    rw [Mem.used_ensure]
  refine ⟨by rw [hu]; exact Nat.le_max_left _ _, fun k hk ↦ ?_⟩
  rw [hu] at hk
  rw [Mem.cells_setCell, ite_eq_right (by omega), Mem.cells_ensure]

theorem store {c : Nat} {v : E} {p : Bool × Mem T} (h : m.store c v = .ok p) : Above m p.2 := by
  simp only [Mem.store] at h
  split_ifs at h
  cases h
  exact setCell m c _

theorem spreadTo {v : E} : ∀ {ps : List Nat} {a b : List Nat × Mem T},
    Mem.spreadTo v ps a = .ok b → Above a.2 b.2
  | [], a, b, h => by cases h; exact refl _
  | p :: ps, (todo, m), b, h => by
    simp only [Mem.spreadTo, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      exact (store hq).trans (spreadTo h)

theorem spreadLoop {v : E} : ∀ {n : Nat} {todo : List Nat} {m m' : Mem T},
    Mem.spreadLoop v n todo m = .ok m' → Above m m'
  | 0, _, _, _, h => by cases h; exact refl _
  | _ + 1, [], _, _, h => by cases h; exact refl _
  | n + 1, c :: todo, m, m', h => by
    simp only [Mem.spreadLoop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      have h0 : Above m (m.setLinks c []) := ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩
      exact h0.trans ((spreadTo hq).trans (spreadLoop h))

theorem put {c : Nat} {v : E} (h : m.put c v = .ok m') : Above m m' := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · exact (store hq).trans (spreadLoop h)
    · cases h; exact store hq

theorem linkTo (m : Mem T) (x y : Nat) : Above m (m.linkTo x y) := by
  unfold Mem.linkTo
  dsimp only
  split
  · exact (setCell m x { (m.ensure x).cells x with state := .linked }).trans
      ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩
  · exact (ensure m x).trans ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩

theorem derefCell {a b : Nat} (h : m.derefCell a b = .ok m') : Above m m' := by
  unfold Mem.derefCell at h
  split at h
  · exact put h
  split at h
  · exact put h
  · cases h
    exact (linkTo m a b).trans (linkTo _ b a)

theorem replay {skip : Nat → Bool} {e : Event} (h : Segments.replay skip m e = some m') :
    Above m m' := by
  cases e with
  | put c v =>
    simp only [Segments.replay] at h
    split at h
    · cases h; exact refl _
    · rcases hp : m.put c v with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact put hp
  | link a b =>
    simp only [Segments.replay] at h
    split at h
    · rcases hp : m.derefCell a b with _ | m1
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact derefCell hp
    · cases h
    · split at h
      · cases h; exact refl _
      · cases h
  | unwritten c =>
    simp only [Segments.replay] at h
    split at h
    · cases h; exact refl _
    · cases h

theorem replayAll {skip : Nat → Bool} : ∀ {evs : List Event} {m m' : Mem T},
    evs.foldlM (Segments.replay skip) m = some m' → Above m m'
  | [], m, m', h => by cases h; exact refl _
  | e :: evs, m, m', h => by
    simp only [List.foldlM_cons] at h
    rcases he : Segments.replay skip m e with _ | m1
    · rw [he] at h; cases h
    · rw [he] at h
      exact (replay he).trans (replayAll h)

theorem putCount (skip : Nat → Bool) (ov : Nat → Option Over) (m : Mem T) (c : Nat) :
    Above m (Segments.putCount skip ov m c) := by
  rcases h : putCountN skip ov c with _ | n
  · rw [putCount_of_none skip ov h]; exact refl _
  · rw [putCount_of_some skip ov h]
    exact (setCell m c { (m.ensure c).cells c with count := n }).trans ⟨Nat.le_refl _, fun _ _ ↦ rfl⟩

theorem foldl_putCount (skip : Nat → Bool) (ov : Nat → Option Over) : ∀ (l : List Nat) (m : Mem T),
    Above m (l.foldl (Segments.putCount skip ov) m)
  | [], m => refl m
  | c :: l, m => (putCount skip ov m c).trans (foldl_putCount skip ov l _)

end Above

/-! ## A merge -/

theorem le_foldl_max (f : Nat → Nat) : ∀ (l : List Nat) (a : Nat),
    a ≤ l.foldl (fun a c ↦ max a (f c)) a ∧ ∀ c ∈ l, f c ≤ l.foldl (fun a c ↦ max a (f c)) a
  | [], a => ⟨Nat.le_refl a, fun _ h ↦ absurd h List.not_mem_nil⟩
  | c :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max a (f c))
    refine ⟨(Nat.le_max_left _ _).trans h1, fun d hd ↦ ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact (Nat.le_max_right _ _).trans h1
    · exact h2 d hd

theorem foldl_maxN_le (f : Nat → Nat) {B : Nat} : ∀ (l : List Nat) (a : Nat), a ≤ B →
    (∀ c ∈ l, f c ≤ B) → l.foldl (fun a c ↦ max a (f c)) a ≤ B
  | [], _, h, _ => h
  | c :: l, _, h, hl => foldl_maxN_le f l _ (Nat.max_le.mpr ⟨h, hl c List.mem_cons_self⟩)
      fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)

/-- **What a merge does to the counts**, `m` before it and `m'` after, the segment `seg`, skipping
`skip`. -/
structure MergeCnt (m m' : Mem T) (seg : Segment) (skip : Nat → Bool) : Prop where
  /-- A cell not in the overlay, or skipped. -/
  other : ∀ k, seg.overlay k = none ∨ skip k = true → (m'.cells k).count = (m.cells k).count
  /-- An overlay cell takes what the segment added to it. -/
  over : ∀ k o, seg.overlay k = some o → skip k = false → k ∈ seg.overlayKeys →
    (m'.cells k).count = (if o.cell.count ≠ o.init then
      o.cell.count + ((memCell m k).count - o.init) else (m.cells k).count) ∧
    (o.cell.count ≠ o.init → o.cell.count + ((memCell m k).count - o.init) ≤ m'.counts)
  used : m.used ≤ m'.used ∧ seg.used ≤ m'.used
  above : ∀ k, m'.used ≤ k → m'.cells k = m.cells k
  counts : m.counts ≤ m'.counts ∧ seg.counts ≤ m'.counts
  bound : ∀ B, m.counts ≤ B → seg.counts ≤ B →
    (∀ k o, seg.overlay k = some o → skip k = false →
      o.cell.count + ((memCell m k).count - o.init) ≤ B) → m'.counts ≤ B

/-- **A merge's counts.** -/
theorem merge_counts {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat} {last : Bool}
    (h : segMerge s g p b last = some s') :
    MergeCnt s.1 s'.1 g.2.1 (mergeSkip g.2.1 last) := by
  obtain ⟨m1, hr, -, -, -, -, -, rfl⟩ := segMerge_some h
  set skip := mergeSkip g.2.1 last with hskip
  set ov := mergeOverlay s.1 g.2.1 skip with hov
  have hK := CountKeep.replayAll hr
  have hA := Above.replayAll hr
  have h0c : ∀ k, ((mergeMem0 s.1 g.2.1).cells k) = s.1.cells k := fun k ↦ by
    show (mergeUsed s.1 g.2.1).cells k = _
    unfold mergeUsed
    split
    · rw [Mem.cells_ensure]
    · rfl
  have h0u : s.1.used ≤ (mergeMem0 s.1 g.2.1).used ∧ g.2.1.used ≤ (mergeMem0 s.1 g.2.1).used := by
    show s.1.used ≤ (mergeUsed s.1 g.2.1).used ∧ g.2.1.used ≤ (mergeUsed s.1 g.2.1).used
    unfold mergeUsed
    split
    · rw [Mem.used_ensure]; omega
    · omega
  have h0n : (mergeMem0 s.1 g.2.1).counts = s.1.counts := (countKeep_mergeMem0 s.1 g.2.1).counts
  have hP := Above.foldl_putCount skip ov g.2.1.overlayKeys m1
  -- the merged memory
  have hcell : ∀ k, (mergeMemOut s.1 m1 g.2.1 skip).cells k =
      if k ∈ g.2.1.overlayKeys then pcCell skip ov (m1.cells k) k else m1.cells k :=
    fun k ↦ foldl_putCount_cells skip ov g.2.1.overlayKeys m1 k
  have hcnt : (mergeMemOut s.1 m1 g.2.1 skip).counts =
      max (g.2.1.overlayKeys.foldl (fun a c ↦ max a ((putCountN skip ov c).getD 0)) m1.counts)
        g.2.1.counts := by
    show max (g.2.1.overlayKeys.foldl (putCount skip ov) m1).counts _ = _
    rw [foldl_putCount_counts]
  have h1n : m1.counts = s.1.counts := hK.counts.trans h0n
  have h1c : ∀ k, (m1.cells k).count = (s.1.cells k).count := fun k ↦ by rw [hK.count k, h0c k]
  obtain ⟨f1, f2⟩ := le_foldl_max (fun c ↦ (putCountN skip ov c).getD 0) g.2.1.overlayKeys m1.counts
  constructor
  · intro k hk
    show ((mergeMemOut s.1 m1 g.2.1 skip).cells k).count = _
    rw [hcell k]
    have hn : putCountN skip ov k = none := putCountN_none hk
    split
    · unfold pcCell
      rw [hn]
      exact h1c k
    · exact h1c k
  · intro k o ho hs hk
    have hn := putCountN_mergeOverlay (m := s.1) ho hs
    rw [← hov] at hn
    constructor
    · show ((mergeMemOut s.1 m1 g.2.1 skip).cells k).count = _
      rw [hcell k, ite_eq_left hk]
      unfold pcCell
      rw [hn]
      split_ifs with hc
      · rfl
      · exact h1c k
    · intro hc
      rw [ite_eq_left hc] at hn
      have h2 := f2 k hk
      rw [hn] at h2
      show _ ≤ (mergeMemOut s.1 m1 g.2.1 skip).counts
      rw [hcnt]
      exact Nat.le_trans h2 (Nat.le_max_left _ _)
  · exact ⟨h0u.1.trans (hA.used.trans hP.used), h0u.2.trans (hA.used.trans hP.used)⟩
  · intro k hk
    exact ((hP.cells k hk).trans (hA.cells k (hP.used.trans hk))).trans (h0c k)
  · show _ ≤ (mergeMemOut s.1 m1 g.2.1 skip).counts ∧ _ ≤ (mergeMemOut s.1 m1 g.2.1 skip).counts
    rw [hcnt]
    exact ⟨h1n.symm.le.trans (f1.trans (Nat.le_max_left _ _)), Nat.le_max_right _ _⟩
  · intro B h1 h2 h3
    show (mergeMemOut s.1 m1 g.2.1 skip).counts ≤ B
    rw [hcnt]
    refine Nat.max_le.mpr ⟨foldl_maxN_le _ _ _ (h1n.le.trans h1) fun k _ ↦ ?_, h2⟩
    cases ho : g.2.1.overlay k with
    | none => rw [putCountN_none (.inl ho)]; exact Nat.zero_le _
    | some o =>
      cases hs : skip k with
      | true => rw [putCountN_none (.inr hs)]; exact Nat.zero_le _
      | false =>
        rw [hov, putCountN_mergeOverlay ho hs]
        split_ifs
        · exact h3 k o ho hs
        · exact Nat.zero_le _

end

end ProverAsm.Model.Segments
