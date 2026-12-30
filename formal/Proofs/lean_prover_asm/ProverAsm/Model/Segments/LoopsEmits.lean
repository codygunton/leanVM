module

public import ProverAsm.Model.Segments.DispatchRows

/-!
# The run with segments pushes the serial run's emits

`segments::run` (`Loops`) walks the serial run in pieces: walks to a marked pc, the tests before a
dispatch, and dispatches, whose segments' rows `finish` appends in serial order. `LoopsEmits`
records the emits of such a run: each serial piece's (`stepEmit`, what `walk::<Mem>` pushes) and
each dispatch's segments' (`SegsRows`).

**`loopsEmits_eq`**: from a state the statement's run tracks, where the statement's run succeeds,
the emits of a run with segments are the serial run's, `walkEmits` to `Stop::Never`. A dispatch's
rows are the serial piece's (`dispatch_rows`), and after it the serial run from the merged state
and from the serial state it is related to push the same emits (`walkEmits_congr`): an emit reads
the memory only through the statement's state (`stepRow_congr`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- **`derefFrom` reads the table only through its discrete logarithms**: on two good tables it
names the same cell. The searches below `MAX_CELLS` stay opaque (`D`, `N`): nothing may evaluate
one, the kernel included. -/
theorem derefFrom_congr {m m' : Mem T} (hi : LawfulGPowTable.Inv m.g)
    (hi' : LawfulGPowTable.Inv m'.g) (p : E) (o2 : Nat) : derefFrom m p o2 = derefFrom m' p o2 := by
  cases hb : asBase p with
  | none => simp only [derefFrom, hb]
  | some p =>
    simp only [derefFrom, hb]
    have hN : maxCells ≤ maxIndex := maxCells_le_maxIndex
    have h1 := LawfulGPowTable.logBelow_fst (x := p) hi hN
    have h1' := LawfulGPowTable.logBelow_fst (x := p) hi' hN
    have hi1 := LawfulGPowTable.inv_logBelow (x := p) hi hN
    have hi1' := LawfulGPowTable.inv_logBelow (x := p) hi' hN
    unfold Mem.gLogBelow
    generalize GPowTable.logBelow m.g p maxCells = q at h1 hi1 ⊢
    generalize GPowTable.logBelow m'.g p maxCells = q' at h1' hi1' ⊢
    obtain ⟨k, t⟩ := q
    obtain ⟨k', t'⟩ := q'
    dsimp only at h1 h1' hi1 hi1'
    have hk : k = k' := h1.trans h1'.symm
    subst hk
    have h2 := LawfulGPowTable.logBelow_fst (x := p * g ^ o2) hi1 hN
    have h2' := LawfulGPowTable.logBelow_fst (x := p * g ^ o2) hi1' hN
    have hr : (GPowTable.logBelow t (p * g ^ o2) maxCells).1 =
        (GPowTable.logBelow t' (p * g ^ o2) maxCells).1 := by
      generalize (dlogBelow : K → Nat → Option Nat) = D at h2 h2'
      exact h2.trans h2'.symm
    rcases k with _ | b
    · exact congrArg (Option.getD · 0) hr
    · dsimp only
      split
      · rfl
      · exact congrArg (Option.getD · 0) hr

/-- **`DEREF`'s second cell reads the memory only through its words**, on good tables. -/
theorem derefTarget_congr {m m' : Mem T} (hw : ∀ c, (m.cells c).word = (m'.cells c).word)
    (hi : LawfulGPowTable.Inv m.g) (hi' : LawfulGPowTable.Inv m'.g) (a o : Nat) :
    derefTarget m a o = derefTarget m' a o := by
  show derefFrom (m.read a).2.2 (m.read a).1 o = derefFrom (m'.read a).2.2 (m'.read a).1 o
  rw [read_fst, read_fst, hw]
  exact derefFrom_congr (by rw [read_g]; exact hi) (by rw [read_g]; exact hi') _ _

omit [LawfulGPowTable T] in
/-- **An emit reads the memory only through its words and `DEREF`'s second cells.** -/
theorem emitOf_congr {prog : LeanIsaProgram} {m m' : Mem T} {r r' : Run}
    (hw : m.word = m'.word) (hd : ∀ a o, derefTarget m a o = derefTarget m' a o)
    (hpc : r.pc = r'.pc) (hfp : r.fp = r'.fp) (op : Op) :
    emitOf prog m r op = emitOf prog m' r' op := by
  cases op <;> simp only [emitOf, hw, hd, hpc, hfp]

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable ExecError Arms
  maxIndex maxSteps StRelG MemRel GInj PlanRel walkStep walkHead interpHead stepSplit walkStep_split
  walkStep_sim walkEmits walkEmits_eq_step emitOf_congr derefTarget_congr)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T] {names : Array String} {C : Exec.Ctx}
  {plan : Plan}

section Congr

variable (hg : GInj) (A : Arms T) (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29)

include hg A hP hsz

/-- **Two states the statement relates to the same state push the same emit.** -/
theorem stepRow_congr (prog : LeanIsaProgram) {x x' y y' : WalkState T} {s : Exec.St}
    (h : StRelG names C x.1 x.2.1 s) (h' : StRelG names C x'.1 x'.2.1 s)
    (hpc : x.2.1.pc < plan.prog.size) {u v : Exec.St} (hsp : stepSplit C s = .ok (u, v))
    (hw : walkStep plan x.2.2 x.1 x.2.1 = .ok y) (hw' : walkStep plan x'.2.2 x'.1 x'.2.1 = .ok y') :
    stepRow plan prog x = stepRow plan prog x' := by
  have hpc' : x'.2.1.pc < plan.prog.size := by rw [h'.1.pc, ← h.1.pc]; exact hpc
  obtain ⟨m1, r1, op, -, -, hop, -, -, h1, -, -, he⟩ :=
    walkStep_split (prog := prog) hg A hP hsz h hpc hw hsp
  obtain ⟨m1', r1', op1, -, -, hop', -, -, h1', -, -, he'⟩ :=
    walkStep_split (prog := prog) hg A hP hsz h' hpc' hw' hsp
  have hr : r1.pc = r1'.pc := h1.1.pc.trans h1'.1.pc.symm
  rw [hr, hop'] at hop
  cases hop
  unfold stepRow
  rw [he, he']
  have hcw : ∀ c, (m1.cells c).word = (m1'.cells c).word := fun c ↦
    (h1.1.mem.word c).trans (h1'.1.mem.word c).symm
  refine emitOf_congr ?_ (derefTarget_congr hcw h1.2 h1'.2) hr (h1.1.fp.trans h1'.1.fp.symm) _
  funext c
  rw [Execute.Mem.word_eq_cells h1.1.mem.zeroAbove, Execute.Mem.word_eq_cells h1'.1.mem.zeroAbove,
    hcw]

variable (hpos : 0 < plan.prog.size)
include hpos

/-- **The serial run's emits depend only on the statement's state**: from two states related to
the same statement state, whose run succeeds, the serial runs push the same emits. -/
theorem walkEmits_congr (prog : LeanIsaProgram) : ∀ (n : Nat) {ks ks' : Array KeccakState}
    {m m' : Mem T} {r r' : Run} {s : Exec.St},
    StRelG names C m r s → StRelG names C m' r' s → s.steps + n = maxSteps →
    (∃ sf, Exec.loop C n s = .ok sf) →
    walkEmits plan prog .never ks m r = walkEmits plan prog .never ks' m' r'
  | n, ks, ks', m, m', r, r', s, h, h', hn, ⟨sf, hsf⟩ => by
    have hsize := hP.size
    have hreach : ∀ r : Run, plan.reached .never r = false := fun _ ↦ by
      unfold Plan.reached; split <;> rfl
    by_cases hhalt : s.pc = C.ops.size - 1 ∧ s.fp = 0
    · have hR : ∀ {ks : Array KeccakState} {m : Mem T} {r : Run}, StRelG names C m r s →
          walkEmits plan prog .never ks m r = [] := fun h ↦ by
        rw [walkEmits]; unfold walkHead
        simp only [hsize, h.1.pc, h.1.fp, hhalt, and_self, ↓reduceIte]; rfl
      rw [hR h, hR h']
    by_cases hout : C.ops.size - 1 < s.pc
    · unfold Exec.loop at hsf; simp only [hhalt, hout, ↓reduceIte] at hsf; cases hsf
    have hH : ∀ {r : Run}, r.pc = s.pc → r.fp = s.fp → walkHead plan r = .ok false :=
      fun hpc hfp ↦ by unfold walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
    have hpc : r.pc < plan.prog.size := by rw [hsize, h.1.pc]; omega
    cases n with
    | zero =>
      unfold Exec.loop at hsf; simp only [hhalt, hout, ↓reduceIte] at hsf; cases hsf
    | succ n =>
      have hL : Exec.loop C (n + 1) s = (Exec.step C s).bind (Exec.loop C n) := by
        unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
      rw [hL] at hsf
      rcases hstep : Exec.step C s with e | s1 <;> rw [hstep] at hsf
      · cases hsf
      have hst : r.steps < maxSteps := by rw [h.1.steps]; omega
      have hst' : r'.steps < maxSteps := by rw [h'.1.steps]; omega
      have hpc' : r'.pc < plan.prog.size := by rw [hsize, h'.1.pc]; omega
      have hS := walkStep_sim hg A hP hsz (ks := ks) h hpc hst
      have hS' := walkStep_sim hg A hP hsz (ks := ks') h' hpc' hst'
      rw [hstep] at hS hS'
      obtain ⟨⟨m1, r1, ks1⟩, hw, hrel⟩ := hS
      obtain ⟨⟨m1', r1', ks1'⟩, hw', hrel'⟩ := hS'
      rw [Execute.step_eq_split] at hstep
      rcases hsp : stepSplit C s with e | ⟨u, v⟩ <;> rw [hsp] at hstep
      · cases hstep
      rw [walkEmits_eq_step (hH h.1.pc h.1.fp) (hreach r) hw,
        walkEmits_eq_step (hH h'.1.pc h'.1.fp) (hreach r') hw']
      have he := stepRow_congr hg A hP hsz prog (x := (m, r, ks)) (x' := (m', r', ks')) h h' hpc hsp
        hw hw'
      unfold stepRow at he
      rw [he]
      have hs1 : s1.steps = s.steps + 1 := by
        rw [← hrel.1.steps, (Execute.walkStep_steps hw).1, h.1.steps]
      rw [walkEmits_congr prog n hrel hrel' (by omega) ⟨sf, hsf⟩]

variable [SharedGPowTable T]

/-- **Along a serial piece from a tracked state whose run succeeds, the generic interpreter's
emits are `stepEmit`'s.** -/
theorem reachRows_toStep (prog : LeanIsaProgram) {x t : WalkState T} {rs : List Trace.Emit}
    (h : ReachRows (execInterp plan) (memEmit plan prog) x t rs) :
    ∀ {σ : Exec.St}, StRelG names C x.1 x.2.1 σ → (∃ σf, specRun C σ = .ok σf) →
      ReachRows (execInterp plan) (stepRow plan prog) x t rs := by
  induction h with
  | refl => intro _ _ _; exact .refl _
  | @step x t u rs hh hs _ ih =>
    intro σ hσ hok
    have hpc : x.2.1.pc < plan.prog.size := by
      rcases head_cases hP hσ with ⟨h1, _⟩ | ⟨e, h1, _⟩ | ⟨_, hhalt, hout⟩
      · rw [show interpHead plan x = .ok false from hh] at h1; cases h1
      · rw [show interpHead plan x = .ok false from hh] at h1; cases h1
      · rw [hP.size, hσ.1.pc]; rw [hP.size] at hpos; omega
    rw [show memEmit plan prog x = stepRow plan prog x from memEmit_eq_stepRow hg hP hσ hpc hs]
    obtain ⟨σ', he, ht⟩ := step_tracks hg A hP hsz hpos hσ rfl hh hs
    rcases ht with ⟨ht, _⟩ | ⟨_, e', he', _⟩
    · exact .step hh hs (ih ht (he ▸ hok))
    · obtain ⟨σf, hf⟩ := hok; rw [he, he'] at hf; cases hf

end Congr

/-! ## The emits of a run with segments -/

variable [SharedGPowTable T]

/-- **The emits of a run with segments** (`segments::run`, `Loops`) from `s` that returns `y`: each
serial piece's, as `walk::<Mem>` pushes them (`stepRow`), and each merged dispatch's segments'
(`SegsRows`), in order. -/
inductive LoopsEmits (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) :
    WalkState T → WalkState T → List Trace.Emit → Prop
  /-- The walk to a marked pc halts. -/
  | done {s y : WalkState T} {rs : List Trace.Emit} :
      Walk (execInterp plan) .first s (.ok (false, y)) →
      WalkRows (execInterp plan) (stepRow plan prog) .first s rs → LoopsEmits plan prog threads s y rs
  /-- It stops at a marked pc, and the tests before a dispatch walk on to the program's end. -/
  | brk {s t u : WalkState T} {rs rs' : List Trace.Emit} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (stepRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.exit (.brk u)) →
      WalkRows (execInterp plan) (stepRow plan prog) .never t rs' →
      LoopsEmits plan prog threads s u (rs ++ rs')
  /-- It stops at a marked pc, the tests go on to `u` without a dispatch, and the run goes on. -/
  | cont {s t u y : WalkState T} {rs rs' rs'' : List Trace.Emit} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (stepRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.exit (.cont u)) →
      ReachRows (execInterp plan) (stepRow plan prog) t u rs' →
      LoopsEmits plan prog threads u y rs'' → LoopsEmits plan prog threads s y (rs ++ rs' ++ rs'')
  /-- It stops at a marked pc, the tests go on to a dispatch from `v`, which merges into `w`, and
  the run goes on from `w`. -/
  | dispatch {s t v w y : WalkState T} {p : Prediction Arg} {n : Nat}
      {rs rs' rs'' : List Trace.Emit} {rows : List Execute.PassRow} :
      Walk (execInterp plan) .first s (.ok (true, t)) →
      WalkRows (execInterp plan) (stepRow plan prog) .first s rs →
      prep (execDriver plan) threads t (.ready p n v) →
      ReachRows (execInterp plan) (stepRow plan prog) t v rs' →
      Dispatch (segMachine plan) p (bounds n (segmentCount n threads))
        ((execDriver plan).prepare v (reach p n)) (some w) →
      SegsRows plan prog p (bounds n (segmentCount n threads)) 0
        ((execDriver plan).prepare v (reach p n)) rows →
      LoopsEmits plan prog threads w y rs'' →
      LoopsEmits plan prog threads s y (rs ++ rs' ++ rows.map (·.emit) ++ rs'')

variable [LawfulSharedGPowTable T] (hg : GInj) (A : Arms T) (hP : PlanRel names plan C)
  (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size)

include hg A hP hsz hpos

omit [SharedGPowTable T] [LawfulSharedGPowTable T] in
/-- A serial piece from a tracked state whose run succeeds ends in one. -/
private theorem reaches_ok {x t : WalkState T} (h : Reaches (execInterp plan) x t) {σ : Exec.St}
    (hσ : StRelG names C x.1 x.2.1 σ) (hok : ∃ σf, specRun C σ = .ok σf) :
    ∃ σ', StRelG names C t.1 t.2.1 σ' ∧ ∃ σf, specRun C σ' = .ok σf := by
  obtain ⟨σ', he, ht⟩ := reaches_tracks hg A hP hsz hpos h (K := x.2.2.size + specKeccaks C σ)
    (.inl ⟨hσ, rfl⟩)
  rcases ht with ⟨ht, _⟩ | ⟨_, e', he', _⟩
  · exact ⟨σ', ht, he ▸ hok⟩
  · obtain ⟨σf, hf⟩ := hok; rw [he, he'] at hf; cases hf

omit [LawfulGPowTable T] [SharedGPowTable T] [LawfulSharedGPowTable T] hg A hP hsz hpos in
/-- A serial state's steps stay within the limit. -/
private theorem reaches_steps_le {x t : WalkState T} (h : Reaches (execInterp plan) x t)
    (hx : x.2.1.steps ≤ maxSteps) : t.2.1.steps ≤ maxSteps := by
  induction h with
  | refl => exact hx
  | @step x t u _ hs _ ih =>
    have hs' : walkStep plan x.2.2 x.1 x.2.1 = .ok (t.1, t.2.1, t.2.2) := hs
    have := Execute.walkStep_steps hs'
    exact ih (by omega)

/-- **The run with segments pushes the serial run's emits.** From a state the statement's run tracks,
with nothing past `used` and serial counts and links (`SerialOk`), where the statement's run
succeeds, the emits of a run with segments that returns `y` are those of the serial run from the
same state, `walkEmits` to `Stop::Never`. -/
theorem loopsEmits_eq (prog : LeanIsaProgram) {threads : Nat} {s y : WalkState T}
    {es : List Trace.Emit} (h : LoopsEmits plan prog threads s y es) :
    ∀ {σ : Exec.St}, StRelG names C s.1 s.2.1 σ → s.1.SerialOk → (∃ σf, specRun C σ = .ok σf) →
      s.2.1.steps ≤ maxSteps → es = walkEmits plan prog .never s.2.2 s.1 s.2.1 := by
  have hsz' : plan.prog.size ≤ maxIndex := le_trans hsz (Nat.pow_le_pow_right (by decide) (by decide))
  induction h with
  | done hw hrs => intro _ _ _ _ _; exact (walkRows_halt hw hrs).symm
  | brk hw hrs hq hrs' =>
    intro σ hσ _ _ _
    have hq' := prep_serial hq
    rw [execDriver_toInterp] at hq'
    rw [reachRows_walkEmits (hrs.reach hw), walkRows_halt hq' hrs']
  | @cont s t u y rs rs' rs'' hw hrs hq hrr _ ih =>
    intro σ hσ hc hok hst
    have hr : Reaches (execInterp plan) s u := hw.reaches.trans hrr.reaches
    obtain ⟨σu, hu, hoku⟩ := reaches_ok hg A hP hsz hpos hr hσ hok
    rw [reachRows_walkEmits (hrs.reach hw), reachRows_walkEmits hrr,
      ih hu (reaches_serialOk hr hc) hoku (reaches_steps_le hr hst), List.append_assoc]
  | @dispatch s t v w y p n rs rs' rs'' rows hw hrs hq hrr hd hsr _ ih =>
    intro σ hσ hc hok hst
    have hrv : Reaches (execInterp plan) s v := hw.reaches.trans hrr.reaches
    obtain ⟨σv, hv, hokv⟩ := reaches_ok hg A hP hsz hpos hrv hσ hok
    have hcv := reaches_serialOk hrv hc
    obtain ⟨t', ht', hwr, hgw, hrows⟩ := dispatch_rows hsz' prog hv hcv (ready_of_prep hq) hd hsr
    have hrows' := reachRows_toStep hg A hP hsz hpos prog hrows hv hokv
    obtain ⟨σt, htr, hokt⟩ := reaches_ok hg A hP hsz hpos ht' hv hokv
    have hwrel : StRelG names C w.1 w.2.1 σt := StRelG.of_rel htr hwr hgw
    have hcw : w.1.SerialOk := Mem.SerialOk.of_rel (reaches_serialOk ht' hcv) hwr
    have hstt : t'.2.1.steps ≤ maxSteps := reaches_steps_le (hrv.trans ht') hst
    have hstw : w.2.1.steps ≤ maxSteps := by rw [hwr.2]; exact hstt
    have hσt : σt.steps ≤ maxSteps := by rw [← htr.1.steps]; exact hstt
    obtain ⟨σf, hf⟩ := hokt
    have hcongr := walkEmits_congr hg A hP hsz hpos prog (maxSteps - σt.steps) (ks := t'.2.2)
      (ks' := w.2.2) htr hwrel (by omega) ⟨σf, hf⟩
    rw [reachRows_walkEmits (hrs.reach hw), reachRows_walkEmits hrr, reachRows_walkEmits hrows',
      ih hwrel hcw ⟨σf, hf⟩ hstw, ← hcongr]
    simp only [List.append_assoc]

end

end ProverAsm.Model.Segments
