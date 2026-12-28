module

public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Model.Trace.Tables

/-!
# The trace of a run

`execute_once` returns an `Execution` with its `Trace` (`execute.rs:867-916`): the six tables' rows,
each instruction's execution count (`bytecode_count`) and `counts`, one past the largest count of the
run. `RunTrace` says which trace that is, for a run without segments or with them:

- `stepsTables es`: the tables' rows of the steps `es`, each with its reads' access counts and its pc's
  bytecode count before it, from zero (`Trace.countRows`, pushed by `Trace.pushRow`), as the instruction
  tables read them (`RowSet.toTables`);
- `runTrace n y es`: with the bytecode counts of the `n` instructions and `counts` at the run's end `y`;
- `RunSteps`: the run ends in `y` with the steps `es`: the serial walk's (`walkEmits`), or the rows' of a
  run with segments (`LoopsRows`);
- `RunTrace`: the run `r` has the trace `tr`.

`RunTrace.serial`: where the statement's executor halts, both runs have the serial walk's steps, and each
pc's count is its number of steps; `counts` stays the run's own.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Mem GPowTable LawfulGPowTable Execution walk walkEmits
  PlanRel StRelG StreamRel MemRel ExecError maxCells)

@[expose] public section

/-- **The tables' rows of the steps `es`**, in order, their counts from zero. -/
def stepsTables (es : List Trace.Emit) : Witness.Tables.Trace :=
  ((Trace.countRows es (fun _ ↦ 0) fun _ ↦ 0).foldl Trace.pushRow Trace.RowSet.new).toTables

variable {T : Type}

/-- **`counts`** of a run of `n` instructions that ends in `y` (`execute.rs`' `let counts`): one past the largest
of its cells' and its pcs' counts. -/
def runCounts (n : Nat) (y : WalkState T) : Nat :=
  max y.1.counts (((List.range n).map y.2.1.bytecodeCount).foldl max 0) + 1

/-- **The trace of a run** of `n` instructions that ends in `y` with the steps `es`: the tables' rows,
each instruction's execution count, and `counts`. -/
def runTrace (n : Nat) (y : WalkState T) (es : List Trace.Emit) :
    Witness.Tables.Trace × Array Nat × Nat :=
  (stepsTables es, Array.ofFn fun i : Fin n ↦ y.2.1.bytecodeCount i, runCounts n y)

variable (T) [GPowTable T] [SharedGPowTable T]

/-- **A run of `execute_once` ends in `y` with the steps `es`**, on the plan `plan` of the program `prog`
and the public input `input`: without segments the serial walk's, with them those of the rows of
`segments::run` on `threads` threads. -/
def RunSteps (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (segments : Bool) (input : E × E)
    (y : WalkState T) (es : List Trace.Emit) : Prop :=
  ∃ m, startMem T plan input = .ok m ∧
    if segments then
      ∃ rows, LoopsRows plan prog threads (m, run0 plan, #[]) y rows ∧ es = rows.map (·.emit)
    else
      (∃ b, walk plan .never #[] m (run0 plan) = .ok (b, y)) ∧
        es = walkEmits plan prog .never #[] m (run0 plan)

/-- **The run `r` has the trace `tr`**: `r` is the execution of a run's end, `tr` the trace of its
steps. -/
def RunTrace (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (segments : Bool) (input : E × E)
    (r : Execution) (tr : Witness.Tables.Trace × Array Nat × Nat) : Prop :=
  ∃ y es, RunSteps T plan prog threads segments input y es ∧ r = toExecution y ∧
    tr = runTrace plan.prog.size y es

end

public section

variable {T} [GPowTable T] [SharedGPowTable T]

/-- A run's trace has one count per instruction. -/
theorem RunTrace.size {plan : Plan} {prog : LeanIsaProgram} {threads : Nat} {segments : Bool}
    {input : E × E} {r : Execution} {tr : Witness.Tables.Trace × Array Nat × Nat}
    (h : RunTrace T plan prog threads segments input r tr) : tr.2.1.size = plan.prog.size := by
  obtain ⟨y, es, -, -, rfl⟩ := h
  exact Array.size_ofFn

variable [LawfulGPowTable T]

omit [SharedGPowTable T] in
/-- **`execute_once` starts tracked**: where the statement's executor halts, its start's memory and run
are related to a state of the statement's from which its run succeeds; the memory has serial counts
and links, and no cell is read yet. -/
theorem start_tracks {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String}
    {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {e : LeanVM.Semantics.Execution prog}
    (hex : Exec.execute prog pi adv = .ok e) {m : Mem T}
    (hm : startMem T plan (pi.word0, pi.word1) = .ok m) :
    ∃ σ, StRelG names C m (run0 plan) σ ∧ m.SerialOk ∧ m.cnt = (fun _ ↦ 0) ∧
      ∃ σf, specRun C σ = .ok σf ∧ (⟨σf.mem.image.1, σf.mem.image.2, σf.steps⟩ : LeanVM.Semantics.Execution prog) = e := by
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hM : ¬ Exec.maxCells ≤ adv.mainFrame := fun hM ↦ by
    unfold Exec.execute at hex
    simp only [hC, bind, Except.bind, hM, ↓reduceIte] at hex
    cases hex
  have hM' : ¬ maxCells ≤ adv.mainFrame := hM
  have hN : max (plan.prog.size + 2) adv.mainFrame < Execute.maxIndex := by
    unfold Execute.maxIndex; unfold maxCells at hM'; omega
  have h0 := MemRel.init (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)
    (n0 := max adv.mainFrame 2) (by omega)
  have hstart : startMem T plan (pi.word0, pi.word1) =
      ((((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 pi.word0).mapError (⟨0, ·⟩)) >>=
        fun m ↦ (m.put 1 pi.word1).mapError (⟨0, ·⟩) := by
    rw [startMem, initMem, hmf]
  rw [hstart] at hm
  rcases h1 : ((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
      (max adv.mainFrame 2 - 1)).put 0 pi.word0 with e1 | m1
  · rw [h1] at hm; cases hm
  rw [h1] at hm
  change Except.mapError _ (m1.put 1 pi.word1) = Except.ok m at hm
  have h2 : m1.put 1 pi.word1 = .ok m := Execute.mapError_eq_ok hm
  rw [Execute.execute_bind hC hM] at hex
  rcases hs1 : Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0 with err | sm1 <;>
    rw [hs1] at hex
  · cases hex
  rcases hs2 : sm1.put 1 pi.word1 with err | sm <;> simp only [Except.bind, hs2] at hex
  · cases hex
  simp only [bind, Except.bind, Except.mapError] at hex
  have p1 := Execute.put_rel h0 0 pi.word0
  rw [hs1] at p1
  obtain ⟨rm1, hr1, r1, hg1⟩ := p1
  rw [h1] at hr1
  cases hr1
  have p2 := Execute.put_rel r1 1 pi.word1
  rw [hs2] at p2
  obtain ⟨rm2, hr2, r2, hg2⟩ := p2
  rw [h2] at hr2
  cases hr2
  have hInv : LawfulGPowTable.Inv m.g := by
    rw [hg2, hg1, Execute.Mem.g_ensure]; exact LawfulGPowTable.inv_new hN
  have hdl : Execute.Dlog.Good (Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame)) :=
    Execute.Dlog.good_grow Execute.Dlog.good_empty
      (by have := hP.size; unfold maxCells at hM'; omega)
  refine ⟨⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩,
    ⟨⟨r2, hdl, rfl, rfl, hmf, rfl, hstr, show 0 < maxCells from Nat.two_pow_pos 28,
      show adv.mainFrame ≤ maxCells by omega⟩, hInv⟩,
    ((Mem.serialOk_new _).ensure _).put h1 |>.put h2, ?_, ?_⟩
  · rw [Mem.cnt_put h2, Mem.cnt_put h1, Mem.cnt_ensure]
    rfl
  · rcases hsf : Exec.loop C Exec.maxSteps ⟨sm, Exec.Dlog.empty.grow (max (C.ops.size + 2)
        adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ with err | sf <;> rw [hsf] at hex
    · cases hex
    · refine ⟨sf, ?_, Except.ok.inj hex⟩
      show Exec.loop C (Execute.maxSteps - 0) _ = _
      rw [Nat.sub_zero, ← Execute.maxSteps_eq]
      exact hsf

omit [SharedGPowTable T] [LawfulGPowTable T] in
/-- A walk to the program's end does not stop before it. -/
theorem never_stops {plan : Plan} {x y : WalkState T} :
    ¬ Walk (execInterp plan) .never x (.ok (true, y)) := fun h ↦ by
  generalize hr : (Except.ok (true, y) : Except ExecError (Bool × WalkState T)) = r at h
  induction h with
  | halt => cases hr
  | fault => cases hr
  | @stopped x hh hrc =>
    rw [← reached_exec plan .never x] at hrc
    revert hrc
    unfold Plan.reached
    split <;> simp [toExecStop]
  | fail => cases hr
  | next _ _ _ _ ih => exact ih hr

variable [LawfulSharedGPowTable T]

/-- **The steps and the counts of a run are the serial run's**, with segments or without them, where the statement's
executor halts: the steps are `walkEmits`' from the start, each pc's count its number of steps, each cell's its number
of reads. -/
theorem RunSteps.serial {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String}
    {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {e : LeanVM.Semantics.Execution prog}
    (hex : Exec.execute prog pi adv = .ok e) {threads : Nat} {segments : Bool} {y : WalkState T} {es : List Trace.Emit}
    (h : RunSteps T plan prog threads segments (pi.word0, pi.word1) y es) :
    ∃ m : Mem T, startMem T plan (pi.word0, pi.word1) = .ok m ∧ es = walkEmits plan prog .never #[] m (run0 plan) ∧
      y.2.1.bytecodeCount = Trace.esBc es ∧ y.1.cnt = Trace.esCnt es := by
  obtain ⟨m, hm, hrun⟩ := h
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  obtain ⟨σ, hσ, hso, hc0, hok⟩ := start_tracks hlog hC hP hstr hmf hex hm
  replace hok : ∃ σf, specRun C σ = .ok σf := hok.imp fun _ h ↦ h.1
  have hg := Execute.gInj
  have A := Execute.arms T
  suffices H : es = walkEmits plan prog .never #[] m (run0 plan) ∧ y.2.1.bytecodeCount =
      Trace.esBc (walkEmits plan prog .never #[] m (run0 plan)) ∧
      y.1.cnt = Trace.esCnt (walkEmits plan prog .never #[] m (run0 plan)) by
    exact ⟨m, hm, H.1, by rw [H.1]; exact H.2.1, by rw [H.1]; exact H.2.2⟩
  have hst : (run0 plan).steps ≤ Execute.maxSteps := Nat.zero_le _
  cases segments with
  | true =>
    obtain ⟨rows, hrows, rfl⟩ := hrun
    obtain ⟨-, hbc, hcnt, he⟩ := loopsRows_eq hg A hP hsz hpos prog hrows hσ hso hok hst
    refine ⟨loopsEmits_eq hg A hP hsz hpos prog he hσ hso hok hst, hbc.trans ?_, hcnt.trans ?_⟩
    · funext i
      exact Nat.zero_add _
    · funext c
      show m.cnt c + _ = _
      rw [hc0]
      exact Nat.zero_add _
  | false =>
    obtain ⟨⟨b, hw⟩, he⟩ := hrun
    have hW := walk_never (T := T) plan #[] m (run0 plan)
    rw [hw] at hW
    change Walk _ _ _ (.ok (b, y)) at hW
    cases b with
    | true => exact absurd hW never_stops
    | false =>
      obtain ⟨rs, hrs⟩ := hW.rows (serialRow plan prog)
      have hE := walkRows_halt hW (walkRows_count hsz hrs hso.1).1
      refine ⟨he, (walk_bc hsz hW hrs hso.1).trans ?_, (walk_cnt hsz hW hrs hso.1).trans ?_⟩ <;> rw [← hE]
      · funext i
        exact Nat.zero_add _
      · funext c
        show m.cnt c + _ = _
        rw [hc0]
        exact Nat.zero_add _

/-- **The rows and the bytecode counts of a run's trace are the serial run's** (`RunSteps.serial`). The third part,
`counts`, is `runCounts` of the run's own end `y`: this does not say that it is the serial run's (`build` needs only
that the counts are below it). -/
theorem RunTrace.serial {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String}
    {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {e : LeanVM.Semantics.Execution prog}
    (hex : Exec.execute prog pi adv = .ok e) {threads : Nat} {segments : Bool} {r : Execution}
    {tr : Witness.Tables.Trace × Array Nat × Nat}
    (h : RunTrace T plan prog threads segments (pi.word0, pi.word1) r tr) :
    ∃ (m : Mem T) (y : WalkState T), startMem T plan (pi.word0, pi.word1) = .ok m ∧ r = toExecution y ∧
      y.2.1.bytecodeCount = Trace.esBc (walkEmits plan prog .never #[] m (run0 plan)) ∧
      y.1.cnt = Trace.esCnt (walkEmits plan prog .never #[] m (run0 plan)) ∧
      tr = runTrace plan.prog.size y (walkEmits plan prog .never #[] m (run0 plan)) := by
  obtain ⟨y, es, hrun, hr, htr⟩ := h
  obtain ⟨m, hm, rfl, h1, h2⟩ := hrun.serial hlog hC hP hstr hmf hex
  exact ⟨m, y, hm, hr, h1, h2, htr⟩

end

end ProverAsm.Model.Segments
