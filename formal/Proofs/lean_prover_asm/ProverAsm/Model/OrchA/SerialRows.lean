module

public import ProverAsm.Model.Execute.EmitRun
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Trace.Tables
public import ProverAsm.Model.Witness.Tables.Entries
public import ProverAsm.Model.OrchA.MuStackLog
public import ProverAsm.Model.OrchA.Fits
public import ProverAsm.Model.End.Bytes

/-!
# The run's rows, from the serial run's trace

`cpu::prove` reads the run's trace through `Trace::row_counts` (`Callees.rowCounts`), whose rows
lane B's SegRowsModel shows are the serial run's: the rows `Trace.record` makes of the steps
`execute_once`'s serial walk hands the trace (`walkEmits`), from empty rows and zero counters
(`serialInit`). This module goes from that trace to the specification's sizes.

* `rowCounts_countsOf`: the run's row counts are the opcodes' counts of the specification's replay
  of the execution (`countsOf`), with no witness: the serial walk's steps match the replay's one
  to one (`Execute.executeOnce_emits`), each pushes one row on its opcode's table
  (`record_rowsAt`), and a step and its match have the same opcode.
* `rowCounts_eq_rows`: so they are the witness's rows (`RunA.rows`, `RunARest.rows`).
* `keccakRows_of_rows`: so `cpu::build`'s `tr.keccak.len()` is the specification's `KECCAK` rows
  (`RunAgrees.keccakRows`, hence `KeccakBuildEnds.steps_eq`).
* `muIsStackLog_of`: `prove_execution`'s `mu` is the statement's stack log-size (`MuIsStackLog`,
  `proveBytes_spec`'s `hMu`), from `mu_stackLog` at those counts.

Named hypotheses, each a statement of its owner:

* `TraceIsSerial` (lane B, SegRowsModel: `loopsEmits_eq` and the rows `finish` holds): the run's
  trace, read by `traceData` (`ExecRepr.traceData`), holds the rows and the bytecode counts of
  `Trace.record` of the serial walk's steps from `serialInit`;
* `RowCountsOf` (the owner of the trace's type, lane B's `ExecRepr`): `Trace::row_counts` counts
  the rows `traceData` reads;
* `StepsFacts` (`lean_vm`, `execute_sound`; the composition `Proofs/prover_end` discharges it):
  each step of the statement's loop is the replay's step (`Execute.PartFacts`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction
open LeanVM.Protocol.Verifier ProverAsm.Model.Orch ProverAsm.Model.End

@[expose] public section

/-! ## The rows a record holds -/

/-- The rows of opcode `op`'s table that `rs` holds. -/
def rowsAt (rs : Trace.RowSet) : Opcode → Nat
  | .xor => rs.xor.toList.length
  | .mulNative => rs.mul.toList.length
  | .setConstant => rs.set.toList.length
  | .deref => rs.deref.toList.length
  | .jump => rs.jump.toList.length
  | .keccak => rs.keccak.toList.length

/-- **A step pushes one row**, on its opcode's table, and keeps each buffer holding its rows. -/
theorem rowsAt_step {s : Trace.Rec} (h : s.rows.WF) (e : Trace.Emit) :
    (s.step e).rows.WF ∧ ∀ op, rowsAt (s.step e).rows op =
      rowsAt s.rows op + if e.ins.opcode = op then 1 else 0 := by
  obtain ⟨rows, bc, mc⟩ := s
  obtain ⟨pc, fp, ins, cells, fill, placed⟩ := e
  simp only at h
  cases ins with
  | xor =>
    exact ⟨{ h with xor := (Trace.holds_push h.xor _).1 }, fun op ↦ by
      cases op <;> simp [Trace.Rec.step, rowsAt, (Trace.holds_push h.xor _).2,
        LeanIsaInstruction.opcode]⟩
  | mulNative =>
    exact ⟨{ h with mul := (Trace.holds_push h.mul _).1 }, fun op ↦ by
      cases op <;> simp [Trace.Rec.step, rowsAt, (Trace.holds_push h.mul _).2,
        LeanIsaInstruction.opcode]⟩
  | setConstant =>
    exact ⟨{ h with set := (Trace.holds_push h.set _).1 }, fun op ↦ by
      cases op <;> simp [Trace.Rec.step, rowsAt, (Trace.holds_push h.set _).2,
        LeanIsaInstruction.opcode]⟩
  | deref =>
    exact ⟨{ h with deref := (Trace.holds_push h.deref _).1 }, fun op ↦ by
      cases op <;> simp [Trace.Rec.step, rowsAt, (Trace.holds_push h.deref _).2,
        LeanIsaInstruction.opcode]⟩
  | jump =>
    exact ⟨{ h with jump := (Trace.holds_push h.jump _).1 }, fun op ↦ by
      cases op <;> simp [Trace.Rec.step, rowsAt, (Trace.holds_push h.jump _).2,
        LeanIsaInstruction.opcode]⟩
  | keccak =>
    exact ⟨{ h with keccak := (Trace.holds_push h.keccak _).1 }, fun op ↦ by
      cases op <;> simp [Trace.Rec.step, rowsAt, (Trace.holds_push h.keccak _).2,
        LeanIsaInstruction.opcode]⟩

/-- **A record holds a row per step**, on each step's opcode's table. -/
theorem rowsAt_record : ∀ (es : List Trace.Emit) {s : Trace.Rec}, s.rows.WF →
    (Trace.record es s).rows.WF ∧ ∀ op, rowsAt (Trace.record es s).rows op =
      rowsAt s.rows op + es.countP fun e ↦ e.ins.opcode = op
  | [], _, h => ⟨h, fun _ ↦ by simp [Trace.record]⟩
  | e :: es, s, h => by
    obtain ⟨h1, h2⟩ := rowsAt_step h e
    obtain ⟨h3, h4⟩ := rowsAt_record es h1
    have hr : Trace.record (e :: es) s = Trace.record es (s.step e) := rfl
    refine ⟨hr ▸ h3, fun op ↦ ?_⟩
    rw [hr, h4, h2, List.countP_cons]
    simp only [decide_eq_true_eq]
    split <;> omega

/-- Steps that match one to one have the same opcodes. -/
theorem countP_matches {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {prog : LeanIsaProgram} {code : Array Witness.Tables.Op} :
    ∀ {steps : List Step} {es : List Trace.Emit},
      List.Forall₂ (Trace.Matches memIdx img prog code) steps es → ∀ op,
        (es.countP fun e ↦ e.ins.opcode = op) = steps.countP fun st ↦ st.ins.opcode = op
  | _, _, .nil, _ => rfl
  | _, _, .cons hm hr, op => by
    rw [List.countP_cons, List.countP_cons, hm.ins, countP_matches hr op]

/-! ## The specification's rows -/

/-- **Each of the specification's tables has a row per step of its opcode.** -/
theorem rowsOf_counts (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (logSize : Nat) (steps : Array Step) :
    (rowsOf memIdx img logSize steps).tabs.toList.map (·.size) = countsOf steps := by
  have hsize (op : Opcode) :
      ((rowsOf memIdx img logSize steps).tabs.getD (opTableIdx op) #[]).size =
        opCount steps op := by
    rw [Witness.Tables.rowsOf_tabs, ← entriesOf_size memIdx img logSize steps op]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases (Witness.Tables.entriesOf memIdx img logSize steps).tabs[opTableIdx op]? <;> simp
  have h6 : (rowsOf memIdx img logSize steps).tabs.size = 6 := by
    rw [Witness.Tables.rowsOf_tabs, Array.size_map]
    unfold Witness.Tables.entriesOf
    rw [← Array.foldl_toList]
    suffices h : ∀ (l : List Step) (acc : Witness.Tables.Entries), acc.tabs.size = 6 →
        (l.foldl (Witness.Tables.stepEntries memIdx img) acc).tabs.size = 6 from h _ _ (by simp)
    intro l
    induction l with
    | nil => exact fun _ h ↦ h
    | cons st l ih =>
      intro acc h
      exact ih _ (by simp only [Witness.Tables.stepEntries, Array.size_modify]; exact h)
  generalize hT : (rowsOf memIdx img logSize steps).tabs = tabs at hsize h6
  obtain ⟨l⟩ := tabs
  match l, h6 with
  | [a0, a1, a2, a3, a4, a5], _ =>
    simp only [Array.getD_eq_getD_getElem?] at hsize
    have e0 := hsize .xor
    have e1 := hsize .mulNative
    have e2 := hsize .setConstant
    have e3 := hsize .deref
    have e4 := hsize .jump
    have e5 := hsize .keccak
    simp only [opTableIdx, List.getElem?_toArray, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at e0 e1 e2 e3 e4 e5
    simp [countsOf, e0, e1, e2, e3, e4, e5]

/-! ## The serial run's trace -/

/-- The trace's state before the first step (`Trace::new`, `walk`'s counters): no rows, every
bytecode slot's and every cell's count zero. -/
def serialInit (logSize κ : Nat) : Trace.Rec :=
  ⟨Trace.RowSet.new, Array.replicate (2 ^ logSize) 0, Array.replicate (2 ^ κ) 0⟩

/-- **The run's trace is the serial run's** (owner: lane B, SegRowsModel: `loopsEmits_eq`, the
run's steps are the serial walk's, and the rows `finish` holds are those pushed at the serial
counts): read by `traceData` (`ExecRepr.traceData`: the rows, `bytecode_count`, `counts`), the
trace `tr` holds the rows and the bytecode counts that `Trace.record` makes of the steps `es` from
`serialInit`. -/
def TraceIsSerial {Tr : Type} (traceData : Tr → Witness.Tables.Trace × Array Nat × Nat)
    (tr : Tr) (es : List Trace.Emit) (logSize κ : Nat) : Prop :=
  (traceData tr).1 = (Trace.record es (serialInit logSize κ)).rows.toTables ∧
    (traceData tr).2.1 = (Trace.record es (serialInit logSize κ)).bytecodeCount.map (·.toNat)

/-- **`Trace::row_counts` counts the rows `traceData` reads** (owner: the trace's representation,
lane B's `ExecRepr`): table by table, in the ensemble's order. -/
def RowCountsOf {T : Types} (C : Callees T)
    (traceData : T.Trace → Witness.Tables.Trace × Array Nat × Nat) : Prop :=
  ∀ tr, C.rowCounts tr = [(traceData tr).1.xor.size, (traceData tr).1.mul.size,
    (traceData tr).1.set.size, (traceData tr).1.deref.size, (traceData tr).1.jump.size,
    (traceData tr).1.keccak.size]

/-- **The statement's loop steps through the replay** (owner: `lean_vm`, `execute_sound`'s
`step_spec`, `loop_spec`, `final_image`; discharged in `Proofs/prover_end`): its steps `parts`,
split at their hints, are the steps of the specification's replay of `t`, one to one
(`Execute.PartFacts`). -/
def StepsFacts (prog : LeanIsaProgram) (C : Exec.Ctx) (t : Execution prog)
    (parts : List (Exec.St × Exec.St)) : Prop :=
  ∀ steps, runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps →
    List.Forall₂
      (fun p st ↦ Execute.PartFacts prog C (powIndex t.logMemorySize) t.memory p.1 p.2 st)
      parts steps.toList

variable {T : Types}

/-- **The run's rows are the replay's opcode counts.** On a valid input whose execution `t`
`Exec.execute` gives, where the run's trace is the serial run's (`TraceIsSerial`, of the walk
`execute_once` starts from its starting memory `rm` and its first state `run0`; SegRowsModel's
`executeOnceSeg_emits`) and `Trace::row_counts` counts its rows
(`RowCountsOf`), given `lean_vm`'s steps (`StepsFacts`), the run's row counts are the opcodes'
counts of the specification's replay of `t`. No witness is needed: this holds where the stack does
not fit too. -/
theorem rowCounts_countsOf (C : Callees T)
    {traceData : T.Trace → Witness.Tables.Trace × Array Nat × Nat} (hrc : RowCountsOf C traceData)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {t : Execution prog} (he : Exec.execute prog input adv = .ok t) {exec : Orch.Execution T}
    (hser : ∀ rm : Execute.Mem G, Segments.startMem G plan (input.word0, input.word1) = .ok rm →
      TraceIsSerial traceData exec.trace
        (Execute.walkEmits plan prog .never #[] rm (Segments.run0 plan)) prog.logSize
        t.logMemorySize)
    (hfacts : ∀ sm parts,
      (Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 input.word0).bind
        (·.put 1 input.word1) = .ok sm →
      Execute.loopParts Cx Exec.maxSteps ⟨sm, Exec.Dlog.empty.grow (max (Cx.ops.size + 2)
        adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ = .ok parts →
      StepsFacts prog Cx t parts)
    {steps : Array Step}
    (hs : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps) :
    C.rowCounts exec.trace = countsOf steps := by
  have hsz : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  obtain ⟨rm, sm, parts, hrm, hsm, hparts, hm⟩ := Execute.executeOnce_emits Execute.gInj
    (Execute.arms G) hC hP hstr (by rw [hsz]; exact Nat.pow_le_pow_right (by decide) (by omega))
    (by rw [hsz]; exact Nat.two_pow_pos _) he
  have hmatch := hm (hfacts sm parts hsm hparts steps hs)
  have hstart : Segments.startMem G plan (input.word0, input.word1) = .ok rm := by
    rw [Segments.startMem, Segments.initMem, hmf]
    rcases h1 : ((Execute.Mem.new (Execute.GPowTable.new (max (plan.prog.size + 2)
        adv.mainFrame) : G)).ensure (max adv.mainFrame 2 - 1)).put 0 input.word0 with e | m1 <;>
      rw [h1] at hrm
    · cases hrm
    · rcases h2 : m1.put 1 input.word1 with e | m2 <;> simp only [Except.bind, h2] at hrm
      · cases hrm
      · cases hrm
        simp [bind, Except.bind, Except.mapError, h2]
  obtain ⟨hrows, -⟩ := hser rm hstart
  rw [show Segments.run0 plan = ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩ by
    rw [← hmf]; rfl] at hrows
  generalize Execute.walkEmits plan prog .never #[] rm
    ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩ = es at hmatch hrows
  obtain ⟨-, hlen⟩ := rowsAt_record es (s := serialInit prog.logSize t.logMemorySize)
    Trace.RowSet.wf_new
  have hop (op : Opcode) :
      rowsAt (Trace.record es (serialInit prog.logSize t.logMemorySize)).rows op =
        opCount steps op := by
    rw [hlen op, countP_matches hmatch op, opCount, ← Array.countP_toList]
    cases op <;> simp [rowsAt, serialInit, Trace.RowSet.new, Trace.Rows.new, Trace.Rows.toList]
  rw [hrc, hrows]
  simp only [Trace.RowSet.toTables, List.size_toArray, List.length_map]
  have h0 := hop .xor
  have h1 := hop .mulNative
  have h2 := hop .setConstant
  have h3 := hop .deref
  have h4 := hop .jump
  have h5 := hop .keccak
  simp only [rowsAt] at h0 h1 h2 h3 h4 h5
  rw [h0, h1, h2, h3, h4, h5]
  rfl

/-- **The run's rows are the witness's** (`RunA.rows`): `rowCounts_countsOf` against the
specification's rows, which `witness?` keeps (`build_witness`). -/
theorem rowCounts_eq_rows (C : Callees T)
    {traceData : T.Trace → Witness.Tables.Trace × Array Nat × Nat} (hrc : RowCountsOf C traceData)
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {t : Execution prog} (he : Exec.execute prog input adv = .ok t) {exec : Orch.Execution T}
    (hser : ∀ rm : Execute.Mem G, Segments.startMem G plan (input.word0, input.word1) = .ok rm →
      TraceIsSerial traceData exec.trace
        (Execute.walkEmits plan prog .never #[] rm (Segments.run0 plan)) prog.logSize
        t.logMemorySize)
    (hfacts : ∀ sm parts,
      (Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 input.word0).bind
        (·.put 1 input.word1) = .ok sm →
      Execute.loopParts Cx Exec.maxSteps ⟨sm, Exec.Dlog.empty.grow (max (Cx.ops.size + 2)
        adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ = .ok parts →
      StepsFacts prog Cx t parts)
    {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) :
    C.rowCounts exec.trace = W.rows := by
  obtain ⟨steps, hs, hWrows, -⟩ := Witness.Columns.build_witness hW
  rw [rowCounts_countsOf C hrc hlog hC hP hstr hmf he hser hfacts hs, hWrows, rowsOf_counts]

/-- **The run's `KECCAK` steps are the specification's** (`RunAgrees.keccakRows`, hence
`KeccakBuildEnds.steps_eq` through `build_of`): where `cpu::build`'s `tr.keccak.len()` is the run's
`KECCAK` row count and the run's rows are the witness's (`rowCounts_eq_rows`), it is the number of
the specification's `KECCAK` rows. -/
theorem keccakRows_of_rows {r : Witness.Columns.Run} {rows : List Nat}
    (hk : r.keccakRows = rows.getD opKeccak 0) {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W)
    (hrows : rows = W.rows) {steps : Array Step}
    (hs : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps) :
    r.keccakRows =
      ((rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs.getD 5 #[]).size := by
  obtain ⟨steps', hs', hWrows, -⟩ := Witness.Columns.build_witness hW
  rw [hs] at hs'
  cases hs'
  rw [hk, hrows, hWrows]
  simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_map,
    Array.getElem?_toList]
  rw [show opKeccak = 5 from rfl]
  cases (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs[5]? <;> rfl

/-- **`prove_execution`'s `mu` is the statement's stack log-size** (`MuIsStackLog`): the
orchestration's `layout_of` being lane A's model, the bytecode's and the memory's log-sizes the
execution's, and the run's rows the replay's opcode counts (`rowCounts_countsOf`). -/
theorem muIsStackLog_of (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) {program : T.Program} {exec : Orch.Execution T}
    {prog : LeanIsaProgram} {t : Execution prog} {steps : Array Step}
    (hlb : C.logBytecode program = prog.logSize) (hlm : C.logMemLen exec.mem = t.logMemorySize)
    (hrows : C.rowCounts exec.trace = countsOf steps) :
    MuIsStackLog C program exec prog t steps :=
  mu_stackLog C blk hlayout hlb hlm hrows (by simp [countsOf])

end

end ProverAsm.Model.OrchA
