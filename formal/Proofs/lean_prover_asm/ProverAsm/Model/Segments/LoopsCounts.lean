module

public import ProverAsm.Model.Segments.LoopsEmits
public import ProverAsm.Model.Execute.EmitBc

/-!
# The rows of a run with segments, with their counts

`LoopsRows`: the rows of a run with segments (`segments::run`, `Loops`) as `finish` leaves them,
over `Nat` (`Trace.CountRow`): each serial piece's as `walk::<Mem>` pushes them (`serialRow`: its
reads' counts from memory's, its pc's bytecode count), and each merged dispatch's segments' rows,
each made serial by its merge's deltas and the bytecode counts before its segment
(`SegsCountRows`), in order.

`loopsRows_eq`: they are the serial run's rows from the start's counts: `Trace.countRows` of the
serial emits (`walkEmits`) from memory's access counts and the run's bytecode counts. A serial
pass's row is its emit's (`serialRow_step`), its reads advance the counts (`walkStep_cnt`) and its
pc's bytecode count (`walkStep_bc`); a dispatch's rows are the serial piece's (`dispatch_countRows`).
With zero counts at the start and `Trace.record_eq_countRows`, they are `Trace.record`'s rows.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError Arms
  maxIndex maxSteps StRelG MemRel walkStep walkHead walkEmits stepEmit GInj PlanRel)
open ProverAsm.Model.Trace (CountRow countRows cntAdd cntBump esCnt esBc readCountsN)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-! ## A serial pass -/

section Pass

variable {plan : Plan} {prog : LeanIsaProgram}

omit [SharedGPowTable T] in
/-- **A serial pass's row and counts**: on memory with nothing past `used`, its row is its emit's
(`stepRow`), and its reads and pc advance the counts. -/
theorem serialRow_step (hsz : plan.prog.size ≤ 2 ^ 29) {x t : WalkState T} (hc : x.1.Clean)
    (hh : walkHead plan x.2.1 = .ok false)
    (hs : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2)) :
    serialRow plan prog x = ⟨stepRow plan prog x, readCountsN (stepRow plan prog x).cells x.1.cnt,
      x.2.1.bytecodeCount (stepRow plan prog x).pc.toNat⟩ ∧
    t.1.cnt = cntAdd x.1.cnt (stepRow plan prog x).cells ∧
    t.2.1.bytecodeCount = cntBump x.2.1.bytecodeCount (stepRow plan prog x).pc.toNat := by
  have he : memEmit plan prog x = stepRow plan prog x := memEmit_eq_of_clean hc hs
  have hpc : (stepRow plan prog x).pc.toNat = x.2.1.pc := by
    have hlt : x.2.1.pc ≤ plan.prog.size - 1 := by
      unfold walkHead at hh
      dsimp only at hh
      split_ifs at hh <;> omega
    show (stepEmit plan prog x.1 x.2.1).pc.toNat = _
    rw [Execute.stepEmit_pc hs]
    exact UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)
  refine ⟨by simp only [serialRow, he], ?_, ?_⟩
  · funext c
    have := Execute.walkStep_cnt plan prog hs c
    simp only [cntAdd]
    exact this
  · rw [hpc, Execute.walkStep_bc hs]
    funext i
    simp only [cntBump]
    split
    · subst_vars; rfl
    · rfl

omit [SharedGPowTable T] in
/-- **A serial piece's rows** are its emits' rows from the counts at its start, which its emits
advance. -/
theorem reachRows_count (hsz : plan.prog.size ≤ 2 ^ 29) {x t : WalkState T} {rs : List CountRow}
    (h : ReachRows (execInterp plan) (serialRow plan prog) x t rs) (hc : x.1.Clean) :
    ReachRows (execInterp plan) (stepRow plan prog) x t (rs.map (·.emit)) ∧
      rs = countRows (rs.map (·.emit)) x.1.cnt x.2.1.bytecodeCount ∧
      t.1.cnt = (fun c ↦ x.1.cnt c + esCnt (rs.map (·.emit)) c) ∧
      t.2.1.bytecodeCount = fun i ↦ x.2.1.bytecodeCount i + esBc (rs.map (·.emit)) i := by
  induction h with
  | refl => exact ⟨.refl _, rfl, by funext c; simp [esCnt], by funext i; simp [esBc]⟩
  | @step x t u rs hh hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    obtain ⟨hrow, hcnt, hbc⟩ := serialRow_step (prog := prog) hsz hc hh hs'
    obtain ⟨h1, h2, h3, h4⟩ := ih (walkStep_clean hc hs')
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, hrow]; exact .step hh hs h1
    · rw [List.map_cons, hrow, countRows, ← hcnt, ← hbc, ← h2, ← hrow]
    · rw [h3, hcnt]; funext c
      simp only [cntAdd, List.map_cons, hrow, esCnt, List.flatMap_cons, List.count_append]
      omega
    · rw [h4, hbc]; funext i
      rw [Trace.cntBump_add]
      simp only [List.map_cons, hrow, esBc, List.countP_cons, decide_eq_true_eq]

omit [SharedGPowTable T] in
/-- **A serial walk's rows** are its emits' rows from the counts at its start. -/
theorem walkRows_count (hsz : plan.prog.size ≤ 2 ^ 29) {stop : Stop} {x : WalkState T}
    {rs : List CountRow} (h : WalkRows (execInterp plan) (serialRow plan prog) stop x rs)
    (hc : x.1.Clean) :
    WalkRows (execInterp plan) (stepRow plan prog) stop x (rs.map (·.emit)) ∧
      rs = countRows (rs.map (·.emit)) x.1.cnt x.2.1.bytecodeCount := by
  induction h with
  | done hd => exact ⟨.done hd, rfl⟩
  | @next x t rs hh hr hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    obtain ⟨hrow, hcnt, hbc⟩ := serialRow_step (prog := prog) hsz hc hh hs'
    obtain ⟨h1, h2⟩ := ih (walkStep_clean hc hs')
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, hrow]; exact .next hh hr hs h1
    · rw [List.map_cons, hrow, countRows, ← hcnt, ← hbc, ← h2, ← hrow]

omit [SharedGPowTable T] in
/-- **A serial walk's final bytecode counts**: its start's plus its emits'. -/
theorem walk_bc (hsz : plan.prog.size ≤ 2 ^ 29) {stop : Stop} {x y : WalkState T} {b : Bool}
    (hw : Walk (execInterp plan) stop x (.ok (b, y))) {rs : List CountRow}
    (h : WalkRows (execInterp plan) (serialRow plan prog) stop x rs) (hc : x.1.Clean) :
    y.2.1.bytecodeCount = fun i ↦ x.2.1.bytecodeCount i + esBc (rs.map (·.emit)) i := by
  revert hc
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × WalkState T)) = r at hw
  induction hw generalizing rs with
  | @halt x hh =>
    intro _
    cases hr
    cases h with
    | done => funext i; simp [esBc]
    | next hh' _ _ _ => rw [hh] at hh'; cases hh'
  | fault => cases hr
  | @stopped x hh hrc =>
    intro _
    cases hr
    cases h with
    | done => funext i; simp [esBc]
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | fail => cases hr
  | @next x z res hh hrc hs _ ih =>
    intro hc
    cases h with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hrs =>
      rw [hs] at hs'; cases hs'
      have hs2 : walkStep plan x.2.2 x.1 x.2.1 = .ok (z.1, z.2.1, z.2.2) := hs
      obtain ⟨hrow, -, hbc⟩ := serialRow_step (prog := prog) hsz hc hh hs2
      rw [ih hrs hr (walkStep_clean hc hs2), hbc]
      funext i
      rw [Trace.cntBump_add]
      simp only [List.map_cons, hrow, esBc, List.countP_cons, decide_eq_true_eq]

omit [SharedGPowTable T] in
/-- **A serial walk's final access counts**: its start's plus its emits' reads. -/
theorem walk_cnt (hsz : plan.prog.size ≤ 2 ^ 29) {stop : Stop} {x y : WalkState T} {b : Bool}
    (hw : Walk (execInterp plan) stop x (.ok (b, y))) {rs : List CountRow}
    (h : WalkRows (execInterp plan) (serialRow plan prog) stop x rs) (hc : x.1.Clean) :
    y.1.cnt = fun c ↦ x.1.cnt c + esCnt (rs.map (·.emit)) c := by
  revert hc
  generalize hr : (Except.ok (b, y) : Except ExecError (Bool × WalkState T)) = r at hw
  induction hw generalizing rs with
  | @halt x hh =>
    intro _
    cases hr
    cases h with
    | done => funext c; simp [esCnt]
    | next hh' _ _ _ => rw [hh] at hh'; cases hh'
  | fault => cases hr
  | @stopped x hh hrc =>
    intro _
    cases hr
    cases h with
    | done => funext c; simp [esCnt]
    | next _ hr' _ _ => rw [hrc] at hr'; cases hr'
  | fail => cases hr
  | @next x z res hh hrc hs _ ih =>
    intro hc
    cases h with
    | done hd =>
      rcases hd with hd | hd | ⟨e, he⟩
      · exact absurd hh hd
      · rw [hrc] at hd; cases hd
      · rw [hs] at he; cases he
    | next _ _ hs' hrs =>
      rw [hs] at hs'; cases hs'
      have hs2 : walkStep plan x.2.2 x.1 x.2.1 = .ok (z.1, z.2.1, z.2.2) := hs
      obtain ⟨hrow, hcnt, -⟩ := serialRow_step (prog := prog) hsz hc hh hs2
      rw [ih hrs hr (walkStep_clean hc hs2), hcnt]
      funext c
      simp only [List.map_cons, hrow, cntAdd, esCnt, List.flatMap_cons, List.count_append, Nat.add_assoc]

end Pass

/-! ## The rows of a run with segments -/

/-- **The rows of a run with segments** (`segments::run`, `Loops`) from `s` that returns `y`, as
`finish` leaves them: each serial piece's, as `walk::<Mem>` pushes them (`serialRow`), and each
merged dispatch's segments' rows made serial (`SegsCountRows`), in order. -/
inductive LoopsRows (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) :
    WalkState T → WalkState T → List CountRow → Prop
  /-- The walk to a marked pc halts. -/
  | done {s y : WalkState T} {rs : List CountRow} :
      Walk (execInterp plan) .first s (.ok (false, y)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      LoopsRows plan prog threads s y rs
  /-- It stops at a marked pc, and the tests before a dispatch walk on to the program's end. -/
  | brk {s t u : WalkState T} {rs rs' : List CountRow} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.exit (.brk u)) →
      WalkRows (execInterp plan) (serialRow plan prog) .never t rs' →
      LoopsRows plan prog threads s u (rs ++ rs')
  /-- It stops at a marked pc, the tests go on to `u` without a dispatch, and the run goes on. -/
  | cont {s t u y : WalkState T} {rs rs' rs'' : List CountRow} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.exit (.cont u)) →
      ReachRows (execInterp plan) (serialRow plan prog) t u rs' →
      LoopsRows plan prog threads u y rs'' → LoopsRows plan prog threads s y (rs ++ rs' ++ rs'')
  /-- It stops at a marked pc, the tests go on to a dispatch from `v`, whose segments' runs leave
  `s'` and outs `gs`, which merges into `w`, and the run goes on from `w`. -/
  | dispatch {s t v w y s' : WalkState T} {p : Prediction Arg} {n : Nat} {gs : List SegOut}
      {rs rs' rs'' rows : List CountRow} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (serialRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.ready p n v) →
      ReachRows (execInterp plan) (serialRow plan prog) t v rs' →
      Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
        ((execDriver plan).prepare v (reach p n)) (some w) →
      RunSegs (segMachine plan) p (bounds n (segmentCount n threads)) 0
        ((execDriver plan).prepare v (reach p n)) (some (s', gs)) →
      SegsCountRows plan prog p (bounds n (segmentCount n threads)) (segmentCount n threads) 0
        ((execDriver plan).prepare v (reach p n)) s' (fun _ ↦ 0) rows →
      LoopsRows plan prog threads w y rs'' →
      LoopsRows plan prog threads s y (rs ++ rs' ++ rows ++ rs'')

variable [LawfulGPowTable T] [LawfulSharedGPowTable T] {names : Array String} {C : Exec.Ctx}
  {plan : Plan} (hg : GInj) (A : Arms T) (hP : PlanRel names plan C)
  (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size)

include hg A hP hsz hpos

omit [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- A serial piece from a tracked state whose run succeeds ends in one. -/
private theorem reaches_ok' {x t : WalkState T} (h : Reaches (execInterp plan) x t) {σ : Exec.St}
    (hσ : StRelG names C x.1 x.2.1 σ) (hok : ∃ σf, specRun C σ = .ok σf) :
    ∃ σ', StRelG names C t.1 t.2.1 σ' ∧ ∃ σf, specRun C σ' = .ok σf := by
  obtain ⟨σ', he, ht⟩ := reaches_tracks hg A hP hsz hpos h (K := x.2.2.size + specKeccaks C σ)
    (.inl ⟨hσ, rfl⟩)
  rcases ht with ⟨ht, _⟩ | ⟨_, e', he', _⟩
  · exact ⟨σ', ht, he ▸ hok⟩
  · obtain ⟨σf, hf⟩ := hok; rw [he, he'] at hf; cases hf

omit hg A hP hsz hpos [LawfulGPowTable T] [SharedGPowTable T] [LawfulSharedGPowTable T] in
private theorem reaches_steps_le' {x t : WalkState T} (h : Reaches (execInterp plan) x t)
    (hx : x.2.1.steps ≤ maxSteps) : t.2.1.steps ≤ maxSteps := by
  induction h with
  | refl => exact hx
  | @step x t u _ hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    have := Execute.walkStep_steps hs'
    exact ih (by omega)

omit hg A hP hsz hpos [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
  [LawfulSharedGPowTable T] in
/-- Two serial pieces' rows, chained, from the counts at the first's start. -/
private theorem countRows_chain {x t : WalkState T} {E1 E2 : List Trace.Emit}
    {rs1 rs2 : List CountRow} (h1 : rs1 = countRows E1 x.1.cnt x.2.1.bytecodeCount)
    (hc : t.1.cnt = fun c ↦ x.1.cnt c + esCnt E1 c)
    (hb : t.2.1.bytecodeCount = fun i ↦ x.2.1.bytecodeCount i + esBc E1 i)
    (h2 : rs2 = countRows E2 t.1.cnt t.2.1.bytecodeCount) :
    rs1 ++ rs2 = countRows (E1 ++ E2) x.1.cnt x.2.1.bytecodeCount := by
  rw [Trace.countRows_append, h1, h2, hc, hb]

omit hg A hP hsz hpos [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
  [LawfulSharedGPowTable T] in
/-- Two pieces' bytecode counts, chained. -/
private theorem bc_chain {f g h : Nat → Nat} {E1 E2 : List Trace.Emit}
    (h1 : g = fun i ↦ f i + esBc E1 i) (h2 : h = fun i ↦ g i + esBc E2 i) :
    h = fun i ↦ f i + esBc (E1 ++ E2) i := by
  subst h1 h2
  funext i
  simp only [esBc, List.countP_append]
  omega

omit hg A hP hsz hpos [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T]
  [LawfulSharedGPowTable T] in
/-- Two pieces' access counts, chained. -/
private theorem cnt_chain {f g h : Nat → Nat} {E1 E2 : List Trace.Emit}
    (h1 : g = fun c ↦ f c + esCnt E1 c) (h2 : h = fun c ↦ g c + esCnt E2 c) :
    h = fun c ↦ f c + esCnt (E1 ++ E2) c := by
  subst h1 h2
  funext c
  simp only [esCnt, List.flatMap_append, List.count_append]
  omega

/-- **The run with segments pushes the serial run's rows**, with their counts, and its rows'
emits are the run's emits (`LoopsEmits`). From a state the
statement's run tracks, with nothing past `used` and serial counts and links (`SerialOk`), where
the statement's run succeeds, the rows of a run with segments that returns `y`, as `finish` leaves
them, are the serial run's: `Trace.countRows` of its emits from the start's counts; the end's bytecode counts and
its cells' access counts are the start's plus the emits'. -/
theorem loopsRows_eq (prog : LeanIsaProgram) {threads : Nat} {s y : WalkState T}
    {rows : List CountRow} (h : LoopsRows plan prog threads s y rows) :
    ∀ {σ : Exec.St}, StRelG names C s.1 s.2.1 σ → s.1.SerialOk → (∃ σf, specRun C σ = .ok σf) →
      s.2.1.steps ≤ maxSteps →
      rows = countRows (walkEmits plan prog .never s.2.2 s.1 s.2.1) s.1.cnt
        s.2.1.bytecodeCount ∧
      y.2.1.bytecodeCount =
        (fun i ↦ s.2.1.bytecodeCount i + esBc (walkEmits plan prog .never s.2.2 s.1 s.2.1) i) ∧
      y.1.cnt = (fun c ↦ s.1.cnt c + esCnt (walkEmits plan prog .never s.2.2 s.1 s.2.1) c) ∧
      LoopsEmits plan prog threads s y (rows.map (·.emit)) := by
  have hsz' : plan.prog.size ≤ maxIndex := le_trans hsz (Nat.pow_le_pow_right (by decide) (by decide))
  induction h with
  | done hw hrs =>
    intro _ _ hc _ _
    obtain ⟨h1, h2⟩ := walkRows_count hsz hrs hc.1
    have he := LoopsEmits.done (threads := threads) hw h1
    rw [walkRows_halt hw h1]
    exact ⟨h2, walk_bc hsz hw hrs hc.1, walk_cnt hsz hw hrs hc.1, he⟩
  | brk hw hrs hq hrs' =>
    intro σ hσ hc _ _
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    obtain ⟨h1, h2, h3, h4⟩ := reachRows_count hsz (hrs.reach hw) hc.1
    have hct := walk_clean hw hc.1
    obtain ⟨h5, h6⟩ := walkRows_count hsz hrs' hct
    have he : LoopsEmits plan prog _ _ _ _ := LoopsEmits.brk hw (walkRows_count hsz hrs hc.1).1 hq h5
    rw [List.map_append]
    rw [reachRows_walkEmits h1, walkRows_halt hq' h5]
    exact ⟨countRows_chain h2 h3 h4 h6, bc_chain h4 (walk_bc hsz hq' hrs' hct),
      cnt_chain h3 (walk_cnt hsz hq' hrs' hct), he⟩
  | @cont s t u y rs rs' rs'' hw hrs hq hrr _ ih =>
    intro σ hσ hc hok hst
    have hr : Reaches (execInterp plan) s u := hw.reaches.trans hrr.reaches
    obtain ⟨σu, hu, hoku⟩ := reaches_ok' hg A hP hsz hpos hr hσ hok
    obtain ⟨h1, h2, h3, h4⟩ := reachRows_count hsz (hrs.reach hw) hc.1
    have hct := walk_clean hw hc.1
    obtain ⟨h5, h6, h7, h8⟩ := reachRows_count hsz hrr hct
    obtain ⟨ih1, ih2, ihc, ih3⟩ := ih hu (reaches_serialOk hr hc) hoku (reaches_steps_le' hr hst)
    have he := LoopsEmits.cont hw (walkRows_count hsz hrs hc.1).1 hq h5 ih3
    rw [List.map_append, List.map_append]
    rw [reachRows_walkEmits h1, reachRows_walkEmits h5]
    simp only [List.append_assoc] at he ⊢
    exact ⟨countRows_chain h2 h3 h4 (countRows_chain h6 h7 h8 ih1),
      bc_chain h4 (bc_chain h8 ih2), cnt_chain h3 (cnt_chain h7 ihc), he⟩
  | @dispatch s t v w y s' p n gs rs rs' rs'' rows hw hrs hq hrr hd hrsg hsr _ ih =>
    intro σ hσ hc hok hst
    have hrv : Reaches (execInterp plan) s v := hw.reaches.trans hrr.reaches
    obtain ⟨σv, hv, hokv⟩ := reaches_ok' hg A hP hsz hpos hrv hσ hok
    have hcv := reaches_serialOk hrv hc
    obtain ⟨t', ht', hwr, hgw, hrows⟩ := dispatch_countRows hsz' prog hv hcv (ready_of_prep hq) hd hrsg hsr
    obtain ⟨σt, htr, hokt⟩ := reaches_ok' hg A hP hsz hpos ht' hv hokv
    have hwrel : StRelG names C w.1 w.2.1 σt := StRelG.of_rel htr hwr hgw
    have hcw : w.1.SerialOk := Mem.SerialOk.of_rel (reaches_serialOk ht' hcv) hwr
    have hstt : t'.2.1.steps ≤ maxSteps := reaches_steps_le' (hrv.trans ht') hst
    have hstw : w.2.1.steps ≤ maxSteps := by rw [hwr.2]; exact hstt
    have hσt : σt.steps ≤ maxSteps := by rw [← htr.1.steps]; exact hstt
    obtain ⟨σf, hf⟩ := hokt
    have hcongr := walkEmits_congr hg A hP hsz hpos prog (maxSteps - σt.steps) (ks := t'.2.2)
      (ks' := w.2.2) htr hwrel (by omega) ⟨σf, hf⟩
    obtain ⟨h1, h2, h3, h4⟩ := reachRows_count hsz (hrs.reach hw) hc.1
    have hct := walk_clean hw hc.1
    obtain ⟨h5, h6, h7, h8⟩ := reachRows_count hsz hrr hct
    obtain ⟨h9, h10, h11, h12⟩ := reachRows_count hsz hrows hcv.1
    obtain ⟨ih1, ih2, ihc, ih3⟩ := ih hwrel hcw ⟨σf, hf⟩ hstw
    obtain ⟨prs, hprs, hpe⟩ := hsr.segsRows
    have he := LoopsEmits.dispatch hw (walkRows_count hsz hrs hc.1).1 hq h5 hd hprs ih3
    -- `w` is `t'` but for its links and Keccak steps: the same counts and run.
    have hwc : w.1.cnt = t'.1.cnt := by funext c; unfold Mem.cnt; rw [hwr.1.cells]
    have hwb : w.2.1.bytecodeCount = t'.2.1.bytecodeCount := by rw [hwr.2]
    rw [reachRows_walkEmits h1, reachRows_walkEmits h5, reachRows_walkEmits h9]
    rw [hwc, hwb, ← hcongr] at ih1
    rw [hwb, ← hcongr] at ih2
    rw [hwc, ← hcongr] at ihc
    rw [← hpe] at he
    rw [List.map_append, List.map_append, List.map_append]
    simp only [List.append_assoc] at he ⊢
    exact ⟨countRows_chain h2 h3 h4 (countRows_chain h6 h7 h8 (countRows_chain h10 h11 h12 ih1)),
      bc_chain h4 (bc_chain h8 (bc_chain h12 ih2)), cnt_chain h3 (cnt_chain h7 (cnt_chain h11 ihc)), he⟩

end

end ProverAsm.Model.Segments
