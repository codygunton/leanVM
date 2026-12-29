module

public import ProverAsm.Model.Execute.Arms
public import ProverAsm.Model.Segments.CountBound
public import ProverAsm.Model.Segments.CountsSeen
public import ProverAsm.Model.Segments.OverFrom
public import ProverAsm.Model.Segments.UsedBoundDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Room
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Room
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBDef

/-!
# `segments::run`'s merge (x86-64): its words fit (`Fits`)

An op raises a cell's count at most `cellBumps` (`10`) times and `walk` takes at most `maxSteps`
steps, so counts stay below `2 ^ 32`:

- `Prep.CountsBy x`: the run took at most `maxSteps` steps and each cell counts at most `cellBumps`
  a step. The serial run keeps it (`CountsBy.reaches`), and so does a merged dispatch
  (`countsBy_dispatch`).
- From a `CountsBy` dispatch, each output's counts are its start's and at most `cellBumps` a step of
  its own (`SegFit`), and memory's count at `k`, before the merge of the outputs `gs`, is at most
  `cellBumps` for each step of the run and of the outputs whose own cell `k` is (`MergeFit`,
  `ownSteps`; two segments own no common cell). A merge keeps it (`MergeFit.step`): it adds to a
  count what the segment added to its overlay cell, and the segment's steps to the run's.
- So every merge's words fit (`MergeFit.fits`, `fits_of_countsBy`): at most three times
  `cellBumps * maxSteps`, below `2 ^ 32`.

Open hypothesis: `CountsBy` at the loop's head. Producers: `segments::run`'s caller (a fresh run:
`CountsBy.of_zero`), then `CountsBy.reaches` and `countsBy_dispatch` along the loop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell maxSteps maxCells cellBumps cellBumps_eq
  walkStepM walkStepM_steps walkStep_steps arms GPowTable MachineM)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)

open ProverX64V3Clmul.Execute.SegWalk.Loop (Grow GrowS runHintS_grow runOpS_grow)

@[expose] public section

/-- **What a dispatch's head has of the counts and of the links' lengths**, both by the steps taken. -/
def HeadBy (s : WalkState GPow) : Prop := CountsBy s ∧ LinksBy s

/-- The steps of the outputs whose own cell `k` is. -/
def ownSteps (gs : List SegOut) (k : Nat) : Nat :=
  (gs.map fun g ↦ if g.2.1.ownIn k then g.1.steps else 0).sum

/-- **An output's counts**: its steps, its `used`, its `counts`, and each overlay cell not its own,
its count at most `cellBumps` a step above the count it entered at. -/
structure SegFit (g : SegOut) : Prop where
  steps : g.1.steps ≤ maxSteps
  used : g.2.1.used ≤ maxCells
  counts : g.2.1.counts ≤ 10 * (3 * maxSteps)
  over : ∀ x o, g.2.1.overlay x = some o →
    g.2.1.ownIn x = false ∧ o.cell.count ≤ o.init + 10 * g.1.steps ∧ o.init ≤ 10 * (2 * maxSteps)

/-- **The counts before the merge of the outputs `gs` into `w`.** -/
structure MergeFit (w : WalkState GPow) (gs : List SegOut) : Prop where
  steps : w.2.1.steps ≤ maxSteps
  cells : ∀ k, (w.1.cells k).count ≤ 10 * (w.2.1.steps + ownSteps gs k)
  own : ∀ k, ownSteps gs k ≤ maxSteps
  segs : ∀ g ∈ gs, SegFit g

end

public section

theorem maxSteps_le : maxSteps ≤ 134217728 := Nat.min_le_left _ _

theorem ownSteps_cons (g : SegOut) (gs : List SegOut) (k : Nat) :
    ownSteps (g :: gs) k = (if g.2.1.ownIn k then g.1.steps else 0) + ownSteps gs k := rfl

theorem memCell_count_le (m : Mem GPow) (k : Nat) : (memCell m k).count ≤ (m.cells k).count := by
  unfold memCell Mem.covered
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-! ## The serial run -/

/-- A serial piece takes no step back. -/
theorem reaches_steps {plan : Plan} {x t : WalkState GPow} (h : Reaches (execInterp plan) x t) :
    x.2.1.steps ≤ t.2.1.steps := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step x t u _ hs _ ih =>
    have hs' : ProverAsm.Model.Execute.walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    have h1 := (walkStep_steps hs').1
    omega

/-- **A dispatch's start and predicted arguments, from a `CountsBy` head**: the arguments' counts by
the steps to that start (`Prep.prep_args_count` bounds them by the step limit). -/
theorem countsBy_prep {plan : Plan} {threads : Nat} {s v : WalkState GPow} {p : Prediction Arg}
    {n : Nat} (hs : CountsBy s)
    (h : ProverAsm.Model.Segments.prep (execDriver plan) threads s (.ready p n v)) :
    CountsBy v ∧ ∀ a ∈ p.args, a.2.1.count ≤ cellBumps * v.2.1.steps := by
  unfold ProverAsm.Model.Segments.prep at h
  split at h
  · exact h.elim
  · rcases walkThen_cases h with ⟨e, he⟩ | ⟨t, ht⟩ | ⟨t, hw, ht⟩
    · cases he
    · cases ht
    simp only [] at ht
    split at ht
    · cases ht
    rcases walkThen_cases ht with ⟨e, he⟩ | ⟨u, hu⟩ | ⟨u, hwu, hu⟩
    · cases he
    · cases hu
    split at hu
    · cases hu
    · rename_i p' hp
      split at hu
      · cases hu
      · rcases checks_cases _ u _ hu with ⟨o, ho⟩ | ⟨v', hr, hk, -⟩
        · cases ho
        · split at hk
          · simp only [Prep.ready.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            obtain ⟨ha, -⟩ := predict_args hp
            have hcu : CountsBy u := .reaches (plan := plan) (hw.reaches.trans hwu.reaches) hs
            exact ⟨.reaches (plan := plan) hr hcu, fun a haa ↦
              (predictArgs_count_le (x := u) hcu.1 ha a haa).trans
                (Nat.mul_le_mul_left _ (reaches_steps (plan := plan) hr))⟩
          · cases hk

/-! ## A segment's walk -/

/-- A pass of the segment's walk raises each count at most `cellBumps` times. -/
theorem walkStepM_grow {plan : Plan} {ks : Array LeanVM.Semantics.KeccakState} {m : SegMem GPow}
    {r : Run} {y : SegMem GPow × Run × Array LeanVM.Semantics.KeccakState}
    (h : walkStepM plan ks m r = .ok y) : Grow cellBumps m y.1 := by
  unfold walkStepM at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i r' ks' m' heq
      cases h
      have hs : GrowS cellBumps (ProverAsm.Model.Execute.stepAtS plan ks r :
          MachineM (SegMem GPow) (Run × Array LeanVM.Semantics.KeccakState)) := by
        unfold ProverAsm.Model.Execute.stepAtS
        exact GrowS.bind0 (GrowS.foldlM0 (fun _ _ ↦ runHintS_grow _ _ _) _ _) fun _ ↦
          GrowS.bind0 (GrowS.gGrowS _) fun _ ↦ runOpS_grow _ _ _ _
      exact hs m _ m' heq

/-- **A segment's walk raises each count at most `cellBumps` times a step.** -/
theorem segWalk_grow {plan : Plan} {stop : Stop} {x y : WalkState GPow × SegOut} {b : Bool}
    (h : Walk (segInterp plan) stop x (.ok (b, y))) (hx : x.2.1.steps ≤ maxSteps) :
    x.2.1.steps ≤ y.2.1.steps ∧ y.2.1.steps ≤ maxSteps ∧
      ∀ k, ((toSegMem y).view k).count ≤
        ((toSegMem x).view k).count + 10 * (y.2.1.steps - x.2.1.steps) := by
  generalize hr : (Except.ok (b, y) :
    Except ProverAsm.Model.Execute.ExecError (Bool × (WalkState GPow × SegOut))) = r at h
  induction h with
  | halt => cases hr; exact ⟨Nat.le_refl _, hx, fun _ ↦ Nat.le_add_right _ _⟩
  | fault => cases hr
  | stopped => cases hr; exact ⟨Nat.le_refl _, hx, fun _ ↦ Nat.le_add_right _ _⟩
  | fail => cases hr
  | next _ _ hst _ ih =>
    obtain ⟨y', hw, hz, -⟩ := segStep_eq hst
    obtain ⟨h1, h2⟩ := walkStepM_steps hw
    obtain ⟨h3, h4, h5⟩ := ih (by omega) hr
    refine ⟨by omega, h4, fun k ↦ ?_⟩
    have h6 := walkStepM_grow hw k
    have h7 := h5 k
    rw [hz] at h7
    rw [cellBumps_eq] at h6
    dsimp only at h6
    omega

/-! ## The segments' runs -/

/-- **The segments' runs, from memory whose count at `k` is at most `D k`**: each cell's count at
most `10` a step of its owners above `D k`, and every output's counts (`SegFit`). -/
theorem runSegs_fit {plan : Plan} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    {s s' : WalkState GPow} {gs : List SegOut} {A : Nat} {D : Nat → Nat}
    (h : RunSegs (segMachine plan) p bs c s (some (s', gs)))
    (hargs : ∀ a ∈ p.args, a.2.1.count ≤ A) (hA : ∀ k, A ≤ D k)
    (hs : ∀ k, (s.1.cells k).count ≤ D k)
    (hcap : ∀ k, D k + 10 * ownSteps gs k ≤ 10 * (2 * maxSteps)) :
    (∀ k, (s'.1.cells k).count ≤ D k + 10 * ownSteps gs k) ∧ ∀ g ∈ gs, SegFit g := by
  generalize hx : (some (s', gs) : Option (WalkState GPow × List SegOut)) = x at h
  induction h generalizing s' gs D with
  | done =>
    cases hx
    exact ⟨fun k ↦ (hs k).trans (Nat.le_add_right _ _), fun _ h ↦ (List.not_mem_nil h).elim⟩
  | failed => cases hx
  | @ran c s s1 g r rest hc hw ho _ ih =>
    rcases rest with _ | ⟨s2, gs2⟩
    · cases hx
    cases hx
    obtain ⟨rfl, -⟩ := segOut_some ho
    have hw' : Walk (segInterp plan) (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c)
        (.ok (true, (s1, g))) := hw
    obtain ⟨-, hst, hgrow⟩ := segWalk_grow hw' (Nat.zero_le _)
    have h0 : (segInit s p bs c).2.1.steps = 0 := rfl
    rw [h0] at hgrow
    simp only [Nat.sub_zero] at hgrow
    have hcap : ∀ k, D k + 10 * ownSteps (g :: gs2) k ≤ 10 * (2 * maxSteps) := hcap
    have hDmax : ∀ k, D k ≤ 10 * (2 * maxSteps) := fun k ↦ by have := hcap k; omega
    -- the counts it starts from
    have hview : ∀ k, ((toSegMem (segInit s p bs c)).view k).count ≤ 10 * (2 * maxSteps) :=
      segInit_view_count_le (fun k ↦ (hs k).trans (hDmax k))
        fun a ha ↦ (hargs a ha).trans ((hA 0).trans (hDmax 0))
    have hcell : ∀ k, ((segInit s p bs c).1.1.cells k).count ≤ D k := fun k ↦ by
      rcases segInit_cells_cases s p bs c k with e | ⟨a, ha, e⟩
      · rw [e]; exact hs k
      · rw [e]; exact (predArgs_count_le_of hargs _ a ha).trans (hA k)
    have hkeep := segWalk_frame hw'
    have hown : ∀ k, (toSegMem (segInit s p bs c)).own k = g.2.1.ownIn k := fun k ↦ by
      show ownIn (segInit s p bs c).2.2.1.own k = ownIn g.2.1.own k
      rw [hkeep.1]
    -- memory after the segment
    have hs1 : ∀ k, (s1.1.cells k).count ≤ D k + 10 * (if g.2.1.ownIn k then g.1.steps else 0) :=
      fun k ↦ by
        by_cases hk : g.2.1.ownIn k = true
        · have h1 := hgrow k
          rw [SegMem.view_of_own ((hown k).trans hk),
            SegMem.view_of_own (y := toSegMem (s1, g)) hk] at h1
          rw [ite_eq_left hk]
          exact h1.trans (Nat.add_le_add_right (hcell k) _)
        · rw [ite_eq_right hk]
          have h1 : s1.1.cells k = (segInit s p bs c).1.1.cells k :=
            hkeep.2.1.1 k fun h ↦ hk ((hown k).symm.trans h)
          rw [h1]
          exact hcell k
    obtain ⟨h1, h2⟩ := ih (D := fun k ↦ D k + 10 * (if g.2.1.ownIn k then g.1.steps else 0))
      (fun k ↦ (hA k).trans (Nat.le_add_right _ _)) hs1
      (fun k ↦ by have := hcap k; rw [ownSteps_cons] at this; omega) rfl
    show (∀ k, (s2.1.cells k).count ≤ D k + 10 * ownSteps (g :: gs2) k) ∧
      ∀ g' ∈ g :: gs2, SegFit g'
    refine ⟨fun k ↦ ?_, fun g' hg' ↦ ?_⟩
    · have : (s2.1.cells k).count ≤ _ := h1 k
      rw [ownSteps_cons]
      omega
    rcases List.mem_cons.mp hg' with e | hg'
    · rw [e]
      refine ⟨hst, segWalk_used hw' (Nat.zero_le _), ?_, fun x o hxo ↦ ?_⟩
      · rcases segWalk_countsSeen hw' with e | ⟨k, hk⟩
        · exact (Nat.le_of_eq e).trans (Nat.zero_le _)
        · have h3 := hgrow k
          have h4 := hview k
          have h6 : g.1.steps ≤ maxSteps := hst
          have h5 : g.2.1.counts ≤ ((toSegMem (s1, g)).view k).count := hk
          omega
      · obtain ⟨ho0, hi, -⟩ := (segWalk_overFrom hw').new x o hxo rfl
        have h3 := hgrow x
        have h4 := hview x
        have hox : (toSegMem (s1, g)).own x = false := ((hown x).symm.trans ho0 : _)
        rw [SegMem.view_of_none ho0 rfl] at h3 h4
        rw [SegMem.view_of_over (y := toSegMem (s1, g)) hox hxo, ← hi] at h3
        rw [← hi] at h4
        exact ⟨hox, h3, h4⟩
    · exact h2 g' hg'

theorem ownSteps_zero {k : Nat} : ∀ {gs : List SegOut}, (∀ g ∈ gs, g.2.1.ownIn k = false) →
    ownSteps gs k = 0
  | [], _ => rfl
  | g :: gs, h => by
    rw [ownSteps_cons, h g List.mem_cons_self,
      ownSteps_zero fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')]
    rfl

/-- At most one owner: at most one output's steps. -/
theorem ownSteps_le {k : Nat} : ∀ {gs : List SegOut},
    gs.Pairwise (fun g g' ↦ ¬ (g.2.1.ownIn k = true ∧ g'.2.1.ownIn k = true)) →
    (∀ g ∈ gs, g.1.steps ≤ maxSteps) → ownSteps gs k ≤ maxSteps
  | [], _, _ => Nat.zero_le _
  | g :: gs, hp, hs => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    rw [ownSteps_cons]
    by_cases hk : g.2.1.ownIn k = true
    · rw [ite_eq_left hk, ownSteps_zero fun g' hg' ↦ Bool.eq_false_iff.mpr fun h ↦ h1 g' hg' ⟨hk, h⟩]
      exact hs g List.mem_cons_self
    · rw [ite_eq_right hk, Nat.zero_add]
      exact ownSteps_le h2 fun g' hg' ↦ hs g' (List.mem_cons_of_mem _ hg')

/-- **Two segments of a dispatch own no common cell.** -/
theorem runSegs_ownSteps {plan : Plan} {threads : Nat} {s0 v s s' : WalkState GPow}
    {p : Prediction Arg} {n : Nat} {gs : List SegOut}
    (hq : prep (execDriver plan) threads s0 (.ready p n v))
    (h : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0 s (some (s', gs)))
    (k : Nat) : ownSteps gs k ≤ maxSteps := by
  have hlen : gs.length = segmentCount n threads := by
    rw [h.length, bounds_length]
    omega
  have hget := (runSegs_get h).2.2
  have hg : ∀ i (hi : i < gs.length), gs[i].1.steps ≤ maxSteps ∧
      gs[i].2.1.own = ProverAsm.Model.Segments.segOwn p (bounds n (segmentCount n threads)) i := fun i hi ↦ by
    obtain ⟨si, si', hw, -, -, -, -, -, hkeep⟩ := hget i gs[i] (List.getElem?_eq_getElem hi)
    refine ⟨(segWalk_grow hw (Nat.zero_le _)).2.1, hkeep.1.trans ?_⟩
    rw [Nat.zero_add]
    rfl
  refine ownSteps_le (List.pairwise_iff_getElem.mpr fun i j hi hj hij ⟨h1, h2⟩ ↦ ?_) fun g hgm ↦ ?_
  · have o1 : ownIn gs[i].2.1.own k = true := h1
    have o2 : ownIn gs[j].2.1.own k = true := h2
    rw [(hg i hi).2] at o1
    rw [(hg j hj).2] at o2
    have hi' : i < segmentCount n threads := hlen ▸ hi
    have hj' : j < segmentCount n threads := hlen ▸ hj
    exact Nat.ne_of_lt hij ((ready_of_prep hq).owns_unique hi' hj' ((ownIn_segOwn hi').1 o1)
      ((ownIn_segOwn hj').1 o2))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hgm
    exact (hg i hi).1

/-! ## The merges -/

/-- **The words of the merges of `gs` into `w` fit.** -/
theorem MergeFit.fits {w : WalkState GPow} {gs : List SegOut} (h : MergeFit w gs) (hl : LinksFit w gs) :
    Fits w.1 w.2.1 gs := by
  intro g hg
  have hs := h.segs g hg
  have hmax := maxSteps_le
  have hw := h.steps
  have h1 := hs.steps
  have h2 := hs.counts
  have hcells : maxCells ≤ 2 ^ 32 := by unfold maxCells; decide
  refine ⟨hs.used.trans hcells, by omega, by omega, fun x o ho ↦ ?_, hl.room hg⟩
  obtain ⟨-, h3, h4⟩ := hs.over x o ho
  have h5 := (memCell_count_le w.1 x).trans (h.cells x)
  have h6 := h.own x
  omega

/-- **Before the first merge.** -/
theorem mergeFit_start {plan : Plan} {threads : Nat} {s v yp s' : WalkState GPow}
    {p : Prediction Arg} {n : Nat} {gs : List SegOut} (hs : CountsBy s)
    (hq : prep (execDriver plan) threads s (.ready p n v))
    (hy : yp = (execDriver plan).prepare v (reach p n))
    (h : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0 yp (some (s', gs))) :
    MergeFit s' gs := by
  obtain ⟨⟨hcv, hv⟩, hargs⟩ := countsBy_prep hs hq
  have hown := runSegs_ownSteps hq h
  have hrun : s'.2 = yp.2 := (runSegs_get h).1
  have hsteps : s'.2.1.steps = v.2.1.steps := by rw [hrun, hy]; rfl
  rw [cellBumps_eq] at hcv hargs
  obtain ⟨h1, h2⟩ := runSegs_fit (D := fun _ ↦ 10 * v.2.1.steps) h hargs (fun _ ↦ Nat.le_refl _)
    (fun k ↦ by rw [hy]; exact hcv k) fun k ↦ by have := hown k; omega
  refine ⟨by rw [hsteps]; exact hv, fun k ↦ ?_, hown, h2⟩
  have := h1 k
  rw [hsteps]
  omega

/-- **A merge keeps the counts' bound**: the run takes the segment's steps, a cell not its own at
most what the segment added to it. -/
theorem MergeFit.step {w w' : WalkState GPow} {g : SegOut} {gs : List SegOut}
    {p : Prediction Arg} {b : Nat} {last : Bool} (h : MergeFit w (g :: gs))
    (hm : segMerge w g p b last = some w') : MergeFit w' gs := by
  obtain ⟨m1, hr, hlim, -, -, -, hinit, rfl⟩ := segMerge_some hm
  have hg := h.segs g List.mem_cons_self
  have hcount : ∀ k, (m1.cells k).count = (w.1.cells k).count := fun k ↦ by
    rw [(CountKeep.replayAll hr).count k]
    show ((mergeUsed w.1 g.2.1).cells k).count = _
    unfold mergeUsed
    split
    · rw [Mem.cells_ensure]
    · rfl
  refine ⟨Nat.le_of_not_lt hlim, fun k ↦ ?_, fun k ↦ ?_, fun g' hg' ↦
    h.segs g' (List.mem_cons_of_mem _ hg')⟩
  · have h1 := h.cells k
    rw [ownSteps_cons] at h1
    show ((g.2.1.overlayKeys.foldl (putCount (mergeSkip g.2.1 last)
      (mergeOverlay w.1 g.2.1 (mergeSkip g.2.1 last))) m1).cells k).count ≤
        10 * (w.2.1.steps + g.1.steps + ownSteps gs k)
    have hold : (m1.cells k).count ≤ 10 * (w.2.1.steps + g.1.steps + ownSteps gs k) := by
      rw [hcount]
      split at h1 <;> omega
    rw [foldl_putCount_cells]
    split
    · rename_i hk
      unfold pcCell
      split
      · -- the overlay's cell, its count made serial
        rename_i n' hn
        unfold putCountN mergeOverlay at hn
        cases ho : g.2.1.overlay k with
        | none => rw [ho] at hn; cases hn
        | some o =>
          rw [ho] at hn
          cases hsk : mergeSkip g.2.1 last k with
          | true => simp [hsk] at hn
          | false =>
            simp only [hsk, Option.map_some, Bool.false_eq_true, ↓reduceIte, and_true] at hn
            split at hn
            · cases hn
              obtain ⟨hno, h2, -⟩ := hg.over k o ho
              have h3 := hinit k hk hsk o ho
              have h4 := memCell_count_le w.1 k
              rw [ite_eq_right (by rw [hno]; decide)] at h1
              dsimp only
              omega
            · cases hn
      · exact hold
    · exact hold
  · have := h.own k
    rw [ownSteps_cons] at this
    omega

/-- **After the first `j` merges.** -/
theorem MergeFit.merged {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ {gs : List SegOut} {j c : Nat} {w w' : WalkState GPow}, MergeFit w gs →
      mergeAll (segMachine plan) p bs segs c w (gs.take j) = some w' → MergeFit w' (gs.drop j)
  | _, 0, _, _, _, h, hm => by
    rw [List.take_zero] at hm
    cases hm
    exact h
  | [], j + 1, _, _, _, h, hm => by
    cases hm
    exact h
  | g :: gs, j + 1, c, w, w', h, hm => by
    rw [List.take_succ_cons] at hm
    unfold mergeAll at hm
    obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    exact (h.step h1).merged h2

/-- **A merged dispatch keeps the counts' bound.** -/
theorem countsBy_dispatch {plan : Plan} {threads : Nat} {s v yp w : WalkState GPow}
    {p : Prediction Arg} {n : Nat} (hs : CountsBy s)
    (hq : ProverAsm.Model.Segments.prep (execDriver plan) threads s (.ready p n v))
    (hy : yp = (execDriver plan).prepare v (reach p n))
    (hd : Dispatch (segMachine plan) p (bounds n (segmentCount n threads)) yp (some w)) :
    CountsBy w := by
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    have h := (mergeFit_start hs hq hy hr).merged (j := gs.length) (by
      rw [List.take_length]; exact hm)
    rw [List.drop_length] at h
    refine ⟨fun k ↦ ?_, h.steps⟩
    rw [cellBumps_eq]
    exact h.cells k

/-! ## At the cuts -/

variable [Kraken.Labels] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}

/-- **The merges' words fit** after the first `j`, for a dispatch from a `HeadBy` head: `Fits` as
`MergeHead j` holds it, and at `j = 0` what `ran_merge` asks (`hF`). -/
theorem fits_of_countsBy {s' w : WalkState GPow} {gs : List SegOut} {j segs : Nat} (hs : HeadBy s)
    (hP : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n))
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) segs 0 s' (gs.take j) = some w) :
    Fits w.1 w.2.1 (gs.drop j) := by
  obtain ⟨v, hP, hy⟩ := hP
  have hc := hs.1.reaches (plan := c.plan) hP.walk.reaches
  exact ((mergeFit_start hc hP.prep hy hr).merged hm).fits
    ((linksFit_start (hs.2.reaches (plan := c.plan) hP.walk.reaches) hc.2 hP.prep hy hr).merged hm)

end

#guard_axioms fits_of_countsBy

#guard_axioms countsBy_dispatch

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
