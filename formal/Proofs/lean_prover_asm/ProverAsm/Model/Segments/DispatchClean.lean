module

public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.SerialClean
import ProverAsm.Model.Execute.MemFacts
import ProverAsm.Heavy

/-!
# A merged dispatch leaves memory clean

`clean_dispatch`: from memory with nothing past `used` (`Mem.Clean`), a dispatch whose segments all
merged ends with nothing past `used`. While the first outputs merge, the later segments' own cells
lie past `used`, written in place. So the invariant over the merges (`CleanBut`) places each cell
that is not unwritten:

- below memory's `used`;
- or below the `used` of an output still to merge: a segment changes memory only below its own
  (`segWalk_keep`), and its merge covers it (`segMerge_above`);
- or on a predicted argument of a later segment, which that segment's start put in memory and which it
  may never access. The merge before it covers it: it checks that its own segment wrote the same cell
  (`NextOk`, `arg_lt_used`).

A merge changes no cell past the `used` it ends with (`Above`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Mem Cell CellState GPowTable)

@[expose] public section

variable {T : Type}

/-- **`m'` covers what it changed of `m`**: `used` only grows, and past `m'`'s the cells are `m`'s. -/
structure Above (m m' : Mem T) : Prop where
  used : m.used ≤ m'.used
  cells : ∀ c, m'.used ≤ c → m'.cells c = m.cells c

/-- **What an output holds of the next segment's first frame**, iteration `b`'s: the frame is `next`,
and an overlay cell of it that is written lies below the output's `used`. -/
structure NextOk (p : Prediction Arg) (b : Nat) (g : SegOut) : Prop where
  next : g.2.1.next = (max (p.start b).fp low, (p.start b).fp + p.stride)
  written : ∀ k o, g.2.1.overlay k = some o → inRange g.2.1.next k = true →
    o.cell.state = .written → k < g.2.1.used

/-- `k` is a predicted argument of iteration `b` that a segment's start puts in memory. -/
def ArgAt (p : Prediction Arg) (b k : Nat) : Prop := low ≤ k ∧ k ∈ (predArgs p b).map (·.1)

/-- **Before the merge of the outputs `gs`**, from segment `c`'s: a cell that is not unwritten lies
below memory's `used`, below that of an output of `gs`, or is an argument of a later segment. -/
def CleanBut (p : Prediction Arg) (bs : List Nat) (c : Nat) (m : Mem T) (gs : List SegOut) : Prop :=
  ∀ k, m.cells k ≠ .unwritten → k < m.used ∨ (∃ g ∈ gs, k < g.2.1.used) ∨
    ∃ j, c < j ∧ j + 1 < bs.length ∧ ArgAt p (bs.getD j 0) k

end

public section

variable {T : Type}

/-! ## A merge changes no cell past the `used` it ends with -/

namespace Above

variable {m m' m'' : Mem T}

theorem refl (m : Mem T) : Above m m := ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem trans (h : Above m m') (h' : Above m' m'') : Above m m'' :=
  ⟨h.used.trans h'.used, fun c hc ↦ (h'.cells c hc).trans (h.cells c (h'.used.trans hc))⟩

theorem ensure (m : Mem T) (c : Nat) : Above m (m.ensure c) :=
  ⟨by rw [Execute.Mem.used_ensure]; exact le_max_left _ _, fun i _ ↦ by
    rw [Execute.Mem.cells_ensure]⟩

theorem setLinks (m : Mem T) (c : Nat) (l : List Nat) : Above m (m.setLinks c l) :=
  ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem ensure_set (m : Mem T) (c : Nat) (x : Cell) : Above m ((m.ensure c).setCell c x) := by
  refine ⟨(ensure m c).used, fun i hi ↦ ?_⟩
  rw [Execute.Mem.used_setCell, Execute.Mem.used_ensure] at hi
  have hne : i ≠ c := by omega
  simp only [Execute.Mem.cells_setCell, hne, ↓reduceIte, Execute.Mem.cells_ensure]

theorem store {c : Nat} {v : E} {b : Bool} (h : m.store c v = .ok (b, m')) : Above m m' := by
  rw [Execute.store_eq] at h
  split at h
  · cases h
  · cases h
    exact ensure_set m c _

theorem spreadTo {v : E} (ps : List Nat) : ∀ {todo todo' : List Nat} {m : Mem T},
    Execute.Mem.spreadTo v ps (todo, m) = .ok (todo', m') → Above m m' := by
  induction ps with
  | nil => intro _ _ m h; cases h; exact refl _
  | cons p ps ih =>
    intro _ _ m h
    rw [Execute.Mem.spreadTo_cons] at h
    split at h
    · cases h
    · rename_i hst
      exact (store hst).trans (ih h)

theorem spreadLoop {v : E} (n : Nat) : ∀ {todo : List Nat} {m : Mem T},
    Execute.Mem.spreadLoop v n todo m = .ok m' → Above m m' := by
  induction n with
  | zero => intro _ m h; cases h; exact refl _
  | succ n ih =>
    intro todo m h
    rcases todo with _ | ⟨c, todo⟩
    · rw [Execute.Mem.spreadLoop_nil] at h; cases h; exact refl _
    · rw [Execute.Mem.spreadLoop_cons] at h
      split at h
      · cases h
      · rename_i hst
        exact ((setLinks m c []).trans (spreadTo _ hst)).trans (ih h)

theorem put {c : Nat} {v : E} (h : m.put c v = .ok m') : Above m m' := by
  rw [Execute.put_eq] at h
  split at h
  · cases h
  · rename_i hst
    split at h
    · exact (store hst).trans (spreadLoop _ h)
    · cases h; exact store hst

theorem linkTo (m : Mem T) (x y : Nat) : Above m (m.linkTo x y) := by
  unfold Execute.Mem.linkTo
  dsimp only
  split
  · exact (ensure_set m x _).trans (setLinks _ _ _)
  · exact (ensure m x).trans (setLinks _ _ _)

theorem derefCell {a b : Nat} (h : m.derefCell a b = .ok m') : Above m m' := by
  unfold Execute.Mem.derefCell at h
  split at h
  · exact put h
  · split at h
    · exact put h
    · cases h; exact (linkTo m a b).trans (linkTo _ b a)

theorem replay {skip : Nat → Bool} {e : Event} (h : Segments.replay skip m e = some m') :
    Above m m' := by
  cases e with
  | put c v =>
    simp only [Segments.replay] at h
    split at h
    · cases h; exact refl m
    · cases hp : m.put c v with
      | error => rw [hp] at h; cases h
      | ok m1 => rw [hp] at h; cases h; exact put hp
  | link a b =>
    simp only [Segments.replay] at h
    split at h
    · cases hd : m.derefCell a b with
      | error => rw [hd] at h; cases h
      | ok m1 => rw [hd] at h; cases h; exact derefCell hd
    · cases h
    · split at h
      · cases h; exact refl m
      · cases h
  | unwritten c =>
    simp only [Segments.replay] at h
    split at h
    · cases h; exact refl m
    · cases h

theorem replays {skip : Nat → Bool} (l : List Event) : ∀ {m : Mem T},
    l.foldlM (Segments.replay skip) m = some m' → Above m m' := by
  induction l with
  | nil => intro m h; cases h; exact refl _
  | cons e l ih =>
    intro m h
    rw [List.foldlM_cons] at h
    cases h1 : Segments.replay skip m e with
    | none => rw [h1] at h; cases h
    | some m1 => rw [h1] at h; exact (replay h1).trans (ih h)

theorem putCount (skip : Nat → Bool) (ov : Nat → Option Over) (m : Mem T) (c : Nat) :
    Above m (Segments.putCount skip ov m c) := by
  unfold Segments.putCount
  split
  · split
    · exact ⟨(ensure m c).used, fun i hi ↦ (ensure_set m c _).cells i hi⟩
    · exact refl m
  · exact refl m

theorem putCounts (skip : Nat → Bool) (ov : Nat → Option Over) (l : List Nat) : ∀ m : Mem T,
    Above m (l.foldl (Segments.putCount skip ov) m) := by
  induction l with
  | nil => exact refl
  | cons c l ih => exact fun m ↦ (putCount skip ov m c).trans (ih _)

end Above

variable [GPowTable T] [SharedGPowTable T]

omit [GPowTable T] [SharedGPowTable T] in
/-- **A merge covers what it changes, and the segment's cells.** -/
theorem segMerge_above {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b : Nat} {last : Bool}
    (h : segMerge s g p b last = some s') : Above s.1 s'.1 ∧ g.2.1.used ≤ s'.1.used := by
  obtain ⟨m1, hf, -, -, -, -, -, rfl⟩ := segMerge_some h
  have h0 : Above s.1 (mergeMem0 s.1 g.2.1) :=
    ⟨(le_mergeUsed_used s.1 g.2.1).1, fun c _ ↦ congrFun (mergeUsed_cells s.1 g.2.1) c⟩
  have hu : g.2.1.used ≤ (mergeMem0 s.1 g.2.1).used := (le_mergeUsed_used s.1 g.2.1).2
  have h1 := Above.replays _ hf
  have h2 := Above.putCounts (mergeSkip g.2.1 last)
    (mergeOverlay s.1 g.2.1 (mergeSkip g.2.1 last)) g.2.1.overlayKeys m1
  have h3 : Above m1 (mergeMemOut s.1 m1 g.2.1 (mergeSkip g.2.1 last)) := ⟨h2.used, h2.cells⟩
  exact ⟨(h0.trans h1).trans h3, (hu.trans h1.used).trans h3.used⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- **The merge before a segment covers its arguments**: its own segment wrote them. -/
theorem arg_lt_used {s s' : WalkState T} {g : SegOut} {p : Prediction Arg} {b k : Nat}
    (hargs : ∀ x ∈ predArgs p b, (p.start b).fp ≤ x.1 ∧ x.1 < (p.start b).fp + p.stride ∧
      x.2.state = .written) (hN : NextOk p b g)
    (h : segMerge s g p b false = some s') (hk : ArgAt p b k) : k < g.2.1.used := by
  obtain ⟨-, -, -, -, -, hnx, -, -⟩ := segMerge_some h
  obtain ⟨hlow, hk⟩ := hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
  obtain ⟨h1, h2, -⟩ := hargs x hx
  have hin : inRange g.2.1.next x.1 = true := by
    rw [hN.next]
    simp only [inRange, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  have hcr : x.1 ∈ cellRange g.2.1.next.1 g.2.1.next.2 := by
    simp only [inRange, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hin
    simp only [cellRange, List.mem_range'_1]
    omega
  have e := hnx rfl x.1 hcr
  cases hf : (predArgs p b).find? (·.1 == x.1) with
  | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simp)
  | some y =>
    have hy := (hargs y (List.mem_of_find?_eq_some hf)).2.2
    rw [hf] at e
    cases ho : g.2.1.overlay x.1 with
    | none =>
      rw [ho] at e
      simp only [Option.map_none, Option.getD_none, Option.map_some, Option.getD_some] at e
      rw [← e] at hy
      change CellState.unwritten = CellState.written at hy
      cases hy
    | some o =>
      rw [ho] at e
      simp only [Option.map_some, Option.getD_some] at e
      exact hN.written x.1 o ho hin (by rw [e]; exact hy)

/-! ## What the segments' runs leave -/

omit [GPowTable T] [SharedGPowTable T] in
/-- A segment's start changes memory only at its arguments, the first segment's nowhere. -/
theorem segInit_cells_arg {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c k : Nat}
    (h : (segInit s p bs c).1.1.cells k ≠ s.1.cells k) : 0 < c ∧ ArgAt p (bs.getD c 0) k := by
  by_cases hc : c = 0
  · exact absurd (by simp only [segInit, hc, ↓reduceIte]) h
  · refine ⟨Nat.pos_of_ne_zero hc, ?_⟩
    simp only [segInit, hc, ↓reduceIte] at h
    revert h
    suffices ∀ (l : List (Nat × Cell)) (m : Mem T),
        (l.foldl (fun m x ↦ if low ≤ x.1 then m.setCell x.1 x.2 else m) m).cells k ≠ m.cells k →
        low ≤ k ∧ k ∈ l.map (·.1) from this _ _
    intro l
    induction l with
    | nil => exact fun m h ↦ absurd rfl h
    | cons x l ih =>
      intro m h
      rw [List.foldl_cons] at h
      by_cases h1 : (if low ≤ x.1 then m.setCell x.1 x.2 else m).cells k = m.cells k
      · obtain ⟨h2, h3⟩ := ih _ fun e ↦ h (e.trans h1)
        exact ⟨h2, List.mem_cons_of_mem _ h3⟩
      · by_cases hl : low ≤ x.1
        · by_cases hx : k = x.1
          · subst hx
            exact ⟨hl, List.mem_cons_self⟩
          · exact absurd (by simp only [hl, ↓reduceIte, Execute.Mem.cells_setCell, hx]) h1
        · exact absurd (by simp only [hl, ↓reduceIte]) h1

/-- **A segment's end holds of the next frame** what `NextOk` says: it starts with that frame
unwritten and enters it as such, so a cell of it written since lies below its `used`. -/
theorem nextOk_of_walk {plan : Plan} {stop : Stop} {si si' : WalkState T} {p : Prediction Arg}
    {bs : List Nat} {c : Nat} {g : SegOut} {b : Bool}
    (hw : Walk (segInterp plan) stop (segInit si p bs c) (.ok (b, (si', g)))) :
    NextOk p (bs.getD (c + 1) 0) g := by
  have hO := segWalk_overFrom hw
  have hK := segWalk_keep hw (segInit_LB si bs c)
  have hn : g.2.1.next = (toSegMem (segInit si p bs c)).seg.next := congrArg Prod.snd hO.fixed
  have hn' : g.2.1.next = (max (p.start (bs.getD (c + 1) 0)).fp low,
    (p.start (bs.getD (c + 1) 0)).fp + p.stride) := hn
  refine ⟨hn', fun k o ho hin hwr ↦ ?_⟩
  have hown0 : (toSegMem (segInit si p bs c)).own k = false := (hO.new k o ho rfl).1
  have hown : (toSegMem (si', g)).own k = false := by rw [hO.own_eq]; exact hown0
  have hv : (toSegMem (si', g)).view k = o.cell := by
    simp only [SegMem.view, hown, Bool.false_eq_true, ↓reduceIte]
    show ((g.2.1.overlay k).map (·.cell)).getD _ = _
    rw [ho]; rfl
  rcases hK.newW k (by rw [hv]; exact hwr) with h | h
  · -- At the start the next frame is unwritten.
    exfalso
    have hlow : low ≤ k := by
      rw [hn'] at hin
      simp only [inRange, Bool.and_eq_true, Nat.ble_eq] at hin
      omega
    have hi : inRange (toSegMem (segInit si p bs c)).seg.next k = true := by rw [← hn]; exact hin
    have hs : (toSegMem (segInit si p bs c)).seg.seeds.find? (·.1 == k) = none :=
      List.find?_eq_none.2 fun x hx ↦ by
        have hx' : x ∈ (predArgs p (bs.getD c 0)).filter (·.1 < low) := hx
        have hl := of_decide_eq_true (List.mem_filter.1 hx').2
        simp only [beq_iff_eq]
        omega
    have hf : (toSegMem (segInit si p bs c)).view k = .unwritten := by
      simp only [SegMem.view, hown0, Bool.false_eq_true, ↓reduceIte]
      show (toSegMem (segInit si p bs c)).fresh k = _
      unfold SegMem.fresh
      simp only [hs, Option.map_none, hi, Bool.true_or, ↓reduceIte]
    rw [hf] at h
    change CellState.unwritten = CellState.written at h
    cases h
  · exact h

/-- **The segments' runs change memory** only below an output's `used` or at a later segment's
arguments; an output for each segment. -/
theorem runSegs_dirty {plan : Plan} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    {s s' : WalkState T} {gs : List SegOut}
    (h : RunSegs (segMachine (T := T) plan) p bs c s (some (s', gs))) :
    bs.length ≤ c + gs.length + 1 ∧
    ∀ k, s'.1.cells k ≠ s.1.cells k → (∃ g ∈ gs, k < g.2.1.used) ∨
      ∃ j, c ≤ j ∧ 0 < j ∧ j + 1 < bs.length ∧ ArgAt p (bs.getD j 0) k := by
  generalize hx : (some (s', gs) : Option (WalkState T × List SegOut)) = x at h
  induction h generalizing s' gs with
  | done hle =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨hle, fun k hk ↦ absurd rfl hk⟩
  | failed => cases hx
  | @ran c s s1 g r rest hlt hw ho _ ih =>
    rcases rest with _ | ⟨s2, gs2⟩
    · cases hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨hr, -⟩ := segOut_some ho
    subst hr
    have hw0 : Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c)
      (.ok (true, (s1, g))) := hw
    have hK := segWalk_keep hw0 (segInit_LB s bs c)
    obtain ⟨hl, hc⟩ := ih rfl
    refine ⟨by rw [List.length_cons]; omega, fun k hk ↦ ?_⟩
    by_cases e : s'.1.cells k = s1.1.cells k
    · by_cases e1 : s1.1.cells k = (segInit s p bs c).1.1.cells k
      · obtain ⟨h1, h2⟩ := segInit_cells_arg (p := p) (bs := bs) (c := c) (s := s) (k := k)
          fun e2 ↦ hk (e.trans (e1.trans e2))
        exact .inr ⟨c, le_rfl, h1, hlt, h2⟩
      · exact .inl ⟨g, List.mem_cons_self, hK.cells k e1⟩
    · rcases hc k e with ⟨g', hg', hu⟩ | ⟨j, hj, h0, hjl, ha⟩
      · exact .inl ⟨g', List.mem_cons_of_mem _ hg', hu⟩
      · exact .inr ⟨j, by omega, h0, hjl, ha⟩

/-! ## The merges -/

/-- **The merges of `CleanBut` memory end clean.** -/
theorem mergeAll_clean {plan : Plan} {p : Prediction Arg} {bs : List Nat} {w : WalkState T}
    (hargs : ∀ b, ∀ x ∈ predArgs p b, (p.start b).fp ≤ x.1 ∧ x.1 < (p.start b).fp + p.stride ∧
      x.2.state = .written) (gs : List SegOut) :
    ∀ (c : Nat) (m : WalkState T), CleanBut p bs c m.1 gs → bs.length ≤ c + gs.length + 1 →
      (∀ i g, gs[i]? = some g → NextOk p (bs.getD (c + i + 1) 0) g) →
      mergeAll (segMachine (T := T) plan) p bs (bs.length - 1) c m gs = some w → w.1.Clean := by
  induction gs with
  | nil =>
    intro c m hC hl _ hm
    cases hm
    intro k hk
    by_contra hne
    rcases hC k hne with h | ⟨g, hg, -⟩ | ⟨j, hj, hjl, -⟩
    · omega
    · cases hg
    · simp only [List.length_nil] at hl
      omega
  | cons g gs ih =>
    intro c m hC hl hN hm
    obtain ⟨m1, h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    have h1' : segMerge m g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) (bs.length - 1)) = some m1 := h1
    obtain ⟨hA, hu⟩ := segMerge_above h1'
    rw [List.length_cons] at hl
    refine ih (c + 1) m1 (fun k hk ↦ ?_) (by omega) (fun i g' hg ↦ ?_) h2
    · by_cases hku : k < m1.1.used
      · exact .inl hku
      rw [hA.cells k (Nat.le_of_not_lt hku)] at hk
      rcases hC k hk with h | ⟨g', hg', h⟩ | ⟨j, hj, hjl, ha⟩
      · exact absurd (lt_of_lt_of_le h hA.used) hku
      · rcases List.mem_cons.1 hg' with rfl | hg'
        · exact absurd (lt_of_lt_of_le h hu) hku
        · exact .inr (.inl ⟨g', hg', h⟩)
      · by_cases e : j = c + 1
        · subst e
          have hlast : Nat.beq (c + 1) (bs.length - 1) = false := by
            cases hb : Nat.beq (c + 1) (bs.length - 1)
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) (by omega)
          rw [hlast] at h1'
          have := arg_lt_used (hargs _) (hN 0 g rfl) h1' ha
          exact absurd (lt_of_lt_of_le this hu) hku
        · exact .inr (.inr ⟨j, by omega, hjl, ha⟩)
    · have := hN (i + 1) g' hg
      rwa [show c + (i + 1) + 1 = c + 1 + i + 1 by omega] at this

/-- **A merged dispatch keeps memory clean**: nothing past `used` at the loop's head, nothing past
`used` where the next pass starts. -/
theorem clean_dispatch {plan : Plan} {threads : Nat} {s v yp w : WalkState T} {p : Prediction Arg}
    {n : Nat} (hs : s.1.Clean) (hq : prep (execDriver plan) threads s (.ready p n v))
    (hy : yp = (execDriver plan).prepare v (reach p n))
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) yp (some w)) :
    w.1.Clean := by
  have hv : v.1.Clean := reaches_clean (plan := plan) (prep_serial hq) hs
  have hyc : yp.1.Clean := by rw [hy]; exact hv
  have hargs : ∀ b, ∀ x ∈ predArgs p b, (p.start b).fp ≤ x.1 ∧ x.1 < (p.start b).fp + p.stride ∧
      x.2.state = .written := by
    intro b x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := prep_args hq a ha
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left h1 _, h2⟩
  generalize hx : (some w : Option (WalkState T)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    obtain ⟨-, hoff, hget⟩ := runSegs_get hr
    obtain ⟨hl, hdirty⟩ := runSegs_dirty hr
    have hused : s'.1.used = yp.1.used :=
      (show s'.1.used = ({ s'.1 with cells := yp.1.cells } : Mem T).used from rfl).trans
        (congrArg Mem.used hoff.2)
    have hC : CleanBut p (bounds n (segmentCount n threads)) 0 s'.1 gs := by
      intro k hk
      by_cases e : s'.1.cells k = yp.1.cells k
      · left
        by_contra hku
        rw [e] at hk
        exact hk (hyc k (by omega))
      · exact .inr ((hdirty k e).imp_right fun ⟨j, _, h0, hjl, ha⟩ ↦ ⟨j, h0, hjl, ha⟩)
    have hmc : m.1.Clean := mergeAll_clean hargs gs 0 s' hC hl (fun i g hg ↦ by
      obtain ⟨si, si', hw, -⟩ := hget i g hg
      exact nextOk_of_walk hw) hm
    exact hmc

end

#guard_axioms clean_dispatch

end ProverAsm.Model.Segments
