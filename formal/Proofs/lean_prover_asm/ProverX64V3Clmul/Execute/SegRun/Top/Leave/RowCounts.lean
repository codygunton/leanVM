module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Counts
public import ProverAsm.Model.Segments.Indep
public import ProverX64V3Clmul.Execute.WalkMem.StepRows
public import ProverAsm.Model.Segments.FinRows
public import ProverAsm.Model.Trace.CountRows
public import ProverAsm.Heavy

/-!
# A merged dispatch's rows have the run's counts (the model)

`dispatchRowCounts`: the rows of a dispatch made serial (`SegsCountRows`: each read's count plus its
fixup, each bytecode count plus its segment's offset) are the rows of their steps counted from the run's
steps before the dispatch (`Trace.countRows`). `finish` writes the first, the `RowSet` holds the second.

As `dispatchCounts`, no serial run is asked for:
- `segRows_fix`: a segment's rows with a fixup `D` and an offset `off` count from the segment's start's
  counts plus `D` and `off`;
- `CntInv.fix`: for a cell the segment reads, its start's count plus the fixup is the count of the steps
  before it;
- `CntInv.rows`: segment by segment.

`finRows_step`: so, for the segments' rows `R` from the dispatch's memory, the rows `finish` leaves
(`finRows`) are on each table what the `RowSet` must hold of their steps (`WalkMem.stepRows`).
-/

namespace ProverAsm.Model.Trace

public section

/-- The rows of steps read only the counts of the cells they name. -/
theorem countRows_congr : ∀ (E : List Emit) {f g : Nat → Nat} (bc : Nat → Nat),
    (∀ k, esCnt E k ≠ 0 → f k = g k) → countRows E f bc = countRows E g bc
  | [], _, _, _, _ => rfl
  | e :: E, f, g, bc, h => by
    have h1 : ∀ k ∈ e.cells, f k = g k := fun k hk ↦ h k (by
      simp only [esCnt, List.flatMap_cons, List.count_append]
      have := List.count_pos_iff.2 hk
      omega)
    unfold countRows
    rw [readCountsN_congr e.cells h1, countRows_congr E (f := cntAdd f e.cells) (g := cntAdd g e.cells) _
      fun k hk ↦ ?_]
    unfold cntAdd
    rw [h k (by simp only [esCnt, List.flatMap_cons, List.count_append] at hk ⊢; omega)]

end

end ProverAsm.Model.Trace

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan GPowTable PassRow walkHead walkStepM_counts walkStepM_bc)
open ProverAsm.Model.Trace (countRows cntAdd cntBump readCountsN_add)

public section

/-- **A segment's rows made serial** by a fixup `D` and an offset `off` are its steps', counted from its
start's counts plus them. -/
theorem segRows_fix {T : Type} [GPowTable T] [SharedGPowTable T] {plan : Plan} {prog : LeanIsaProgram}
    (hsz : plan.prog.size ≤ 2 ^ 32) {stop : Stop} {x : WalkState T × SegOut} {rs : List PassRow}
    (h : SegRows plan prog stop x rs) (D off : Nat → Nat) :
    rs.map (fixRow D off) = countRows (rs.map (·.emit)) (fun k ↦ (toSegMem x).cnt k + D k)
      (fun i ↦ x.2.1.bytecodeCount i + off i) := by
  induction h with
  | done => rfl
  | @next x z rs' hh _ hst _ ih =>
    obtain ⟨y', hw', hz, -⟩ := segStep_eq hst
    have hpc : x.2.1.pc < 2 ^ 32 := by
      have hh' : walkHead plan x.2.1 = .ok false := hh
      unfold walkHead at hh'
      dsimp only at hh'
      split_ifs at hh' <;> omega
    have h1 : ∀ k, y'.cnt k = (toSegMem x).cnt k + (segPassRow plan prog x).emit.cells.count k :=
      walkStepM_counts SegMem.counting prog hw'
    have h3 : ∀ i, z.2.1.bytecodeCount i = x.2.1.bytecodeCount i +
        if (segPassRow plan prog x).emit.pc.toNat = i then 1 else 0 := walkStepM_bc prog hw' hpc
    have hmc : (segPassRow plan prog x).mc = (toSegMem x).cnt := by
      funext k
      show (((toSegMem x).slot k).1).count = _
      rw [SegMem.slot_fst]
      rfl
    have e1 : (fun k ↦ (toSegMem z).cnt k + D k) =
        cntAdd (fun k ↦ (toSegMem x).cnt k + D k) (segPassRow plan prog x).emit.cells := by
      funext k
      unfold cntAdd
      rw [hz, h1 k]
      exact Nat.add_right_comm _ _ _
    have e2 : (fun i ↦ z.2.1.bytecodeCount i + off i) =
        cntBump (fun i ↦ x.2.1.bytecodeCount i + off i) (segPassRow plan prog x).emit.pc.toNat := by
      funext i
      unfold cntBump
      rw [h3 i]
      by_cases hi : i = (segPassRow plan prog x).emit.pc.toNat
      · subst hi
        simp only [↓reduceIte]
        omega
      · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), Nat.add_zero]
    rw [List.map_cons, List.map_cons, ih, e1, e2]
    rw [show ∀ (e : Trace.Emit) (E : List Trace.Emit) (f b : Nat → Nat), countRows (e :: E) f b =
      ⟨e, Trace.readCountsN e.cells f, b e.pc.toNat⟩ :: countRows E (cntAdd f e.cells) (cntBump b e.pc.toNat)
      from fun _ _ _ _ ↦ rfl]
    refine congrArg (fun r ↦ r :: _) ?_
    unfold fixRow
    rw [hmc, readCountsN_add (segPassRow plan prog x).emit.cells (f := (toSegMem x).cnt)
      (g := fun k ↦ (toSegMem x).cnt k + D k) (D := D) fun _ _ ↦ rfl]
    rfl

end

end ProverAsm.Model.Segments

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open ProverAsm.Model.Execute (WalkState Plan Run Mem Cell arms maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow esCnt esBc countRows countRows_append countRows_congr)

/-- Segment `c`'s own ranges. -/
local notation "sOwn" => ProverAsm.Model.Segments.segOwn

public section

variable {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {threads : Nat} {s v si si' : WalkState GPow}
  {p : Prediction Arg} {n c : Nat} {g : SegOut}

/-- **A read's count**: for a cell the segment `c` reads, the count it starts with plus the fixup of its
merge is the count of the steps before the segment. -/
theorem CntInv.fix (hsz : plan.prog.size ≤ 2 ^ 32)
    (hq : prep (execDriver plan) threads s (.ready p n v))
    {s' m m' : WalkState GPow} {E : List Emit} (hc : c < segmentCount n threads)
    (hw : Walk (segInterp plan) (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) (.ok (true, (si', g))))
    (hab : g.2.1.abandoned = false)
    (hsi : MemOff (fun k ↦ ∃ j, j < c ∧ SegCells p (bounds n (segmentCount n threads)) j k)
      (dispatchStart plan v p n).1 si.1)
    {rs : List ProverAsm.Model.Execute.PassRow}
    (hrs : SegRows plan prog (p.stop ((bounds n (segmentCount n threads)).getD (c + 1) 0))
      (segInit si p (bounds n (segmentCount n threads)) c) rs)
    (I : CntInv p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) s' c m E)
    (hm : segMerge m g p ((bounds n (segmentCount n threads)).getD (c + 1) 0)
      (Nat.beq (c + 1) (segmentCount n threads)) = some m') (k : Nat)
    (hk : esCnt (rs.map (·.emit)) k ≠ 0) :
    (toSegMem (segInit si p (bounds n (segmentCount n threads)) c)).cnt k +
        mergeFix m g (Nat.beq (c + 1) (segmentCount n threads)) k =
      ((dispatchStart plan v p n).1.cells k).count + esCnt E k := by
  set N := segmentCount n threads with hN
  set bs := bounds n N with hbs
  set s0 := dispatchStart plan v p n with hs0
  set last := Nat.beq (c + 1) N with hlast
  have hlen : bs.length = N + 1 := bounds_length _ _
  have hcnt := (segWalk_counts hsz hw hrs).1 k
  have hOF := segWalk_overFrom hw
  have hKM := segWalk_keysMax hw
  obtain ⟨m1, -, -, -, -, -, hinit, -⟩ := segMerge_some hm
  have hownE : (toSegMem (si', g)).own k = (toSegMem (segInit si p bs c)).own k := by rw [hKM.own]
  have hfix : g.2.1.ownIn k = ownIn (sOwn p bs c) k := hownE
  unfold mergeFix
  rw [hfix]
  cases ho : ownIn (sOwn p bs c) k with
  | true =>
    -- the segment's own cell
    have hsik : si.1.cells k = s0.1.cells k := hsi.1 k fun ⟨j, hj, hjk⟩ ↦ by
      have := own_unique hq (by omega) hc (segCells_ownIn (ready_of_prep hq) (by omega : j < _) k hjk) ho
      omega
    rw [I.now (by omega) k (.inl ho), ← segInit_cells_congr hsik]
    unfold SegMem.cnt
    rw [SegMem.view_of_own (y := toSegMem (segInit si p bs c)) ho]
    rfl
  | false =>
    have h0 := hcnt
    unfold SegMem.cnt at hcnt
    cases hoo : g.2.1.overlay k with
    | none =>
      exfalso
      rw [SegMem.view_of_none (y := toSegMem (si', g)) (hownE.trans ho) hoo,
        SegMem.view_of_none (y := toSegMem (segInit si p bs c)) ho rfl,
        SegMem.fresh_eq hOF.grows hOF.fixed hOF.parLo ho] at hcnt
      omega
    | some o =>
      have hn := hOF.new k o hoo rfl
      have hst : (toSegMem (segInit si p bs c)).cnt k = o.init := by
        unfold SegMem.cnt
        rw [SegMem.view_of_none (y := toSegMem (segInit si p bs c)) ho rfl, ← hn.2.1]
      rw [hst]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold mergeOverlay
      rw [hoo]
      simp only [Option.map_some, Option.getD_some]
      have hnl : ownIn (sOwn p bs c) k = false → Later p bs c k → ¬ Later p bs (c + 1) k → False := by
        rintro h2 ⟨i, hi, hi', hik⟩ h1
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · rw [segCells_ownIn (ready_of_prep hq) hc k hik] at h2; cases h2
        · exact h1 ⟨i, hi, hi', hik⟩
      cases hs : mergeSkip g.2.1 last k with
      | true =>
        -- an argument of the next segment: nothing counted it yet
        have hL := held_later hc hw k hs
        have h1 := (held_untouched (ready_of_prep hq) hc hw k hs).2
        have h2 := held_overlay_init hw k o hs hoo
        have h3 : esCnt E k = 0 := I.after k hL fun h ↦ by
          rw [segCells_ownIn (ready_of_prep hq) hc k h] at ho; cases ho
        simp only [↓reduceIte]
        rw [hn.2.2, h2, h3]
        exact h1.symm
      | false =>
        have hL : ¬ Later p bs c k := fun h ↦ hnl ho h
          (((hovG_of (ready_of_prep hq) hw hab) k o hoo).resolve_right (by rw [hs]; decide))
        have h1 := I.out k hL
        have h3 := hinit k (hKM.keys k o hoo).2 hs o hoo
        have h4 : (memCell m.1 k).count = (m.1.cells k).count := by
          rw [memCell_count]
          split
          · rfl
          · rw [I.clean k hL (by omega)]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h4] at h3 ⊢
        rw [← h1]
        omega

/-- **The dispatch's rows, segment by segment**, from the steps `E` of the segments before. -/
theorem CntInv.rows (hsz : plan.prog.size ≤ 2 ^ 32)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hvl : v.1.CountsLe) (hvc : v.1.Clean)
    {s' : WalkState GPow} {gs : List SegOut}
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs))) :
    ∀ {c : Nat} {si m : WalkState GPow} {acc : Nat → Nat} {rows : List CountRow},
      SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) c si m
        acc rows →
      ∀ {E : List Emit}, RunSegsAt (segMachine plan) p (bounds n (segmentCount n threads)) 0
        (dispatchStart plan v p n) c si → acc = esBc E →
      CntInv p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) s' c m E →
      rows = countRows (rows.map (·.emit))
        (fun k ↦ ((dispatchStart plan v p n).1.cells k).count + esCnt E k)
        (fun i ↦ (dispatchStart plan v p n).2.1.bytecodeCount i + esBc E i) := by
  intro c si m acc rows h
  induction h with
  | done => intros; rfl
  | @ran c s s1 m m' acc g r rs rest hlt hw ho hrs hm hrest ih =>
    intro E hat hacc I
    have hc : c < segmentCount n threads := by rw [bounds_length] at hlt; omega
    have hgc := runSegs_out hr hat hlt hw ho
    obtain ⟨sj, sj', hw2, hab, -, hsi, -, hoff, -, hat2⟩ := runSegs_getAt hr c g hgc
    simp only [Nat.zero_add] at hw2 hsi hoff
    obtain rfl := RunSegsAt.unique hat hat2
    have hoff' : MemOff (Later p (bounds n (segmentCount n threads)) (c + 1)) sj'.1 s'.1 :=
      hoff.mono fun k ⟨j, hj, hj', hk⟩ ↦ ⟨j, hj, hj', hk⟩
    have hsi' := hsi.mono (Y := fun k ↦ ∃ j, j < c ∧
      SegCells p (bounds n (segmentCount n threads)) j k) fun k ⟨j, _, hj', hk⟩ ↦ ⟨j, hj', hk⟩
    have I' := I.step hsz hq hvl hvc hc hw2 hab hsi' hoff' hrs hm
    obtain ⟨-, hbc⟩ := segWalk_counts hsz hw2 hrs
    have hemit : (rs.map (fixRow (mergeFix m g (Nat.beq (c + 1) (segmentCount n threads))) fun i ↦
        m.2.1.bytecodeCount i + acc i) ++ rest).map (·.emit) = rs.map (·.emit) ++ rest.map (·.emit) := by
      simp only [List.map_append, List.map_map]
      rfl
    have h1 := ih (hat.snoc (M := segMachine plan) (by simpa [segMachine] using hw) ho)
      (E := E ++ rs.map (·.emit)) (by
        funext i
        obtain ⟨b1, -⟩ := hbc i
        have b5 : (segInit s p (bounds n (segmentCount n threads)) c).2.1.bytecodeCount i = 0 := rfl
        rw [b5] at b1
        rw [esBc_append, ← hacc]
        dsimp only at b1
        omega) I'
    have h2 := segRows_fix hsz hrs (mergeFix m g (Nat.beq (c + 1) (segmentCount n threads)))
      fun i ↦ m.2.1.bytecodeCount i + acc i
    rw [hemit, countRows_append, h2]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [countRows_congr (rs.map (·.emit)) (bc := _) fun k hk ↦ I.fix hsz hq hc hw2 hab hsi' hrs hm k hk]
      refine congrArg _ ?_
      funext i
      have b5 : (segInit s p (bounds n (segmentCount n threads)) c).2.1.bytecodeCount i = 0 := rfl
      rw [b5, congrFun I.bc i, hacc, Nat.zero_add]
    · refine h1.trans (congrArg₂ _ ?_ ?_)
      · funext k
        rw [esCnt_append, Nat.add_assoc]
      · funext i
        rw [esBc_append, Nat.add_assoc]

/-- **Before the first merge.** -/
theorem CntInv.start (hvl : v.1.CountsLe) (hc30 : v.1.counts ≤ 30 * v.2.1.steps) (hvc : v.1.Clean)
    {s' : WalkState GPow} {gs : List SegOut}
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs))) :
    CntInv p (bounds n (segmentCount n threads)) (dispatchStart plan v p n) s' 0 s' [] := by
  obtain ⟨hrun, hoff, -⟩ := runSegs_get hr
  obtain ⟨hcells, hrest⟩ := hoff
  have hused : s'.1.used = v.1.used := by
    have := congrArg Mem.used hrest; exact this
  have hcounts : s'.1.counts = v.1.counts := by
    have := congrArg Mem.counts hrest; exact this
  have hcells' : ∀ k, ¬ Later p (bounds n (segmentCount n threads)) 0 k →
      s'.1.cells k = v.1.cells k := fun k hk ↦ hcells k fun ⟨j, h1, h2, h3⟩ ↦ hk ⟨j, h1, h2, h3⟩
  have e0 : ∀ k, esCnt [] k = 0 := fun k ↦ by simp [esCnt]
  exact
    { out := fun k hk ↦ by rw [hcells' k hk, e0]; rfl
      late := fun _ _ ↦ rfl
      lateU := fun _ _ _ ↦ rfl
      clean := fun k hk hu ↦ by rw [hcells' k hk]; exact hvc k (hused ▸ hu)
      now := fun _ k _ ↦ by rw [segInit_zero, e0]; rfl
      nowU := fun _ k _ hu ↦ by rw [segInit_zero]; exact hvc k (hused ▸ hu)
      after := fun k _ _ ↦ e0 k
      used := Nat.le_of_eq hused.symm
      le := fun k hk ↦ by rw [hcells' k hk, hcounts]; exact hvl k
      ge := Nat.le_of_eq hcounts.symm
      bound := by rw [hcounts, hrun]; exact hc30
      bc := by rw [hrun] }

/-- **What `finish` leaves is the dispatch's rows, and the `RowSet`'s of its steps**: `R j` the rows of
segment `j` from the dispatch's memory (`OutRowsRan`), the counts at the dispatch those of the steps `es`. -/
theorem finRows_step (hsz : plan.prog.size ≤ ProverAsm.Model.Execute.maxIndex) (h32 : plan.prog.size ≤ 2 ^ 32)
    (hq : prep (execDriver plan) threads s (.ready p n v)) (hvl : v.1.CountsLe)
    (hc30 : v.1.counts ≤ 30 * v.2.1.steps) (hvc : v.1.Clean) {es : List Emit}
    (hcnt : (dispatchStart plan v p n).1.cnt = esCnt es)
    (hbc : (dispatchStart plan v p n).2.1.bytecodeCount = esBc es)
    {s' w : WalkState GPow} {gs : List SegOut}
    (hr : RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
      (dispatchStart plan v p n) (some (s', gs)))
    (hm : mergeAll (segMachine plan) p (bounds n (segmentCount n threads)) (segmentCount n threads) 0 s' gs =
      some w)
    {R : Nat → List ProverAsm.Model.Execute.PassRow}
    (hR : ∀ j < segmentCount n threads, SegRows plan prog
      (p.stop ((bounds n (segmentCount n threads)).getD (j + 1) 0))
      (segInit (dispatchStart plan v p n) p (bounds n (segmentCount n threads)) j) (R j)) :
    let rows := finRows p (bounds n (segmentCount n threads)) (segmentCount n threads) R 0 s' (fun _ ↦ 0) gs
    SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) 0
      (dispatchStart plan v p n) s' (fun _ ↦ 0) rows ∧
    rows = countRows (rows.map (·.emit)) (esCnt es) (esBc es) ∧
    ∀ t, WalkMem.stepRows t es (rows.map (·.emit)) =
      (rows.filter fun r ↦ WalkMem.tableOf r.emit.ins = t).map WalkMem.cntFields := by
  intro rows
  have hlen : gs.length = segmentCount n threads := by
    rw [hr.length, bounds_length]
    omega
  have hrows : SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) 0
      (dispatchStart plan v p n) s' (fun _ ↦ 0) rows := by
    refine segsCountRows_of hr hm fun i si hi hat ↦ ?_
    rw [Nat.zero_add]
    exact runSegs_rows (ready_of_prep hq) hsz hr (by omega) hat (hR i (by omega))
  suffices hE : rows = countRows (rows.map (·.emit)) (esCnt es) (esBc es) from
    ⟨hrows, hE, WalkMem.stepRows_of_rows hE⟩
  have h := CntInv.rows h32 hq hvl hvc hr hrows (E := []) .here (by funext i; simp [esBc])
    (CntInv.start hvl hc30 hvc hr)
  refine h.trans (congrArg₂ _ ?_ ?_)
  · rw [← hcnt]
    funext k
    show _ + esCnt [] k = _
    simp [esCnt]
    rfl
  · rw [← hbc]
    funext i
    simp [esBc]

end

#guard_axioms CntInv.rows
#guard_axioms finRows_step

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
