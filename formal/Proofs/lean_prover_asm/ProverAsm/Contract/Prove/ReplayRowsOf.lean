module

public import ProverAsm.Contract.Prove.RunRowsOf
public import ProverAsm.Contract.Prove.CommitSizes
public import ProverAsm.Model.Segments.RunBounds
public import ProverAsm.Model.Shim.AdviceCtx
public import ProverAsm.Model.Hints.GPow
import ProverAsm.Heavy

/-!
# The build's rows and span from the serial observation of the run

`SerialRun x program y es`: `execute_once`'s serial walk on `start`'s program ends in `y` and passes the steps `es`. From it, for the arguments that hold what the run
publishes (`Publishes`):

- **`span_small`**: the span of `g_powers` is at most `2^32`. It needs no execution of the statement's executor and no replay;
- **`rows_of_serial`**: `RunRows`, and the words that `layout_of` reads, where the statement's executor succeeds and its replay has the parts of its loop.
-/

namespace ProverAsm.Contract.Prove

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Contract.Layout
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (ReplayFacts)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState Op planNew maxCells)
open ProverAsm.Model.Segments (Walk WalkRows execInterp memEmit startMem run0 toExecution stepsTables runCounts RunSteps)
open ProverAsm.Model.Trace (Emit RowSet record esCnt esBc)

@[expose] public section

/-- `Plan::new`'s plan of `start`'s program. -/
abbrev onePlan (program : ProverAsm.Model.Shim.Program) : ProverAsm.Model.Execute.Plan :=
  (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1

/-- **The serial walk of `execute_once`** on `program` and the public input of `x` ends in `y` and passes the steps `es`. -/
structure SerialRun (x : Input) (program : ProverAsm.Model.Shim.Program) (m : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit) : Prop where
  frame : (onePlan program).mainFrame < maxCells
  start : startMem GPow (onePlan program) (x.input.word0, x.input.word1) = .ok m
  walk : Walk (execInterp (onePlan program)) .never (m, run0 (onePlan program), #[]) (.ok (false, y))
  rows : WalkRows (execInterp (onePlan program)) (memEmit (onePlan program) x.prog) .never (m, run0 (onePlan program), #[]) es

/-- The instructions' counts, as `execute_once` publishes them. -/
abbrev bcCounts (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) : Array Nat :=
  Array.ofFn (n := program.decoded.prog.length) fun i ↦ y.2.1.bytecodeCount i.val

/-- The memory of the published run, with `P` pages. A run with segments reserves pages up to the cell after the loop's last allocation (`Mem::reserve`), so it can have a
page that the serial run has not, with no cell touched. -/
abbrev pagedMem (y : WalkState GPow) (P : Nat) : ProverAsm.Model.Execute.Memory := { (toExecution y).mem with pages := P }

/-- **The build's arguments hold what the run publishes**, with `P` pages of memory. -/
structure Publishes (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (P : Nat) (a : BuildArgs) : Prop where
  pages : y.1.pages ≤ P
  mem : a.mem = imageOf (pagedMem y P)
  memUsed : a.memUsed = (toExecution y).memUsed
  trace : a.trace = (record es ⟨RowSet.new, Array.replicate program.decoded.prog.length 0, Array.replicate (toExecution y).mem.len 0⟩).rows.toTables
  bytecodeCount : a.bytecodeCount = bcCounts program y
  counts : a.counts = 1 + max ((bcCounts program y).foldl max 0) y.1.counts
  prog : a.prog = (program.decoded.prog.map Op.toTables).toArray
  blocks : a.blocks = y.2.2

end

public section

variable {x : Input} {program : ProverAsm.Model.Shim.Program} {m : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit} {a : BuildArgs} {P : Nat}

/-- The program's length. -/
theorem prog_size (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) :
    (onePlan program).prog.size = program.decoded.prog.length ∧ program.decoded.prog.length = 2 ^ x.prog.logSize ∧ (onePlan program).prog.size ≤ 2 ^ 29 := by
  obtain ⟨-, henc, -⟩ := hsp.context hv
  have h1 : (onePlan program).prog.size = program.decoded.prog.length := by
    rw [show (onePlan program).prog = program.decoded.prog.toArray from rfl, List.size_toArray]
  have h2 : program.decoded.prog.length = 2 ^ x.prog.logSize := by
    rw [← List.size_toArray]
    exact henc.size
  have := hv.1
  exact ⟨h1, h2, by rw [h1, h2]; exact Nat.pow_le_pow_right (by decide) (by omega)⟩

/-- A fold of `max` is at most a bound of its members. -/
theorem foldl_max_le {l : List Nat} {b n : Nat} (hb : b ≤ n) (h : ∀ v ∈ l, v ≤ n) : l.foldl max b ≤ n := by
  induction l generalizing b with
  | nil => exact hb
  | cons v l ih => exact ih (max_le hb (h v List.mem_cons_self)) fun u hu ↦ h u (List.mem_cons_of_mem _ hu)

/-- **`g_powers`' span is small.** `span` counts powers: at most the cells that the run covers (`2^28`), the instructions (`2^29`) and one past the highest access or
execution count (`30 * 2^27 + 1`). -/
theorem span_small (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) (hused : a.memUsed = (toExecution y).memUsed)
    (hcounts : a.counts = 1 + max ((bcCounts program y).foldl max 0) y.1.counts) (hprog : a.prog.size = program.decoded.prog.length) : a.run.span ≤ 2 ^ 32 := by
  obtain ⟨h1, h2, h3⟩ := prog_size hv hsp
  obtain ⟨b1, -, b2, b3⟩ := ProverAsm.Model.Segments.walk_end_bounds x.prog h3 h.frame h.start h.walk
  have hb : (bcCounts program y).foldl max 0 ≤ 2 ^ 27 := by
    rw [← Array.foldl_toList]
    refine foldl_max_le (Nat.zero_le _) fun v hv ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    simpa using b3 i
  have hu : a.memUsed ≤ 2 ^ 28 := hused ▸ b1
  have hc : a.counts ≤ 2 ^ 32 := by rw [hcounts]; omega
  show max (max a.memUsed a.prog.size) a.counts ≤ 2 ^ 32
  rw [hprog, ← h1]
  omega

/-- `RunRows` reads the memory's length and cells only. -/
theorem RunRows.changeMem {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (h : RunRows prog img steps a)
    {mem : ProverAsm.Model.Witness.Columns.Memory} (hlen : mem.len = a.mem.len) (hc : ∀ i, mem.cell i = a.mem.cell i) :
    RunRows prog img steps { a with mem := mem } :=
  ⟨h.logSize, h.memGe, h.memLe, h.stepsLe, h.size, h.code, h.trace,
    ⟨hlen.trans h.agrees.memLen, fun i ↦ (congrArg (·.word) (hc i)).trans (h.agrees.memWord i), fun i hi ↦ by
      have := h.agrees.memCount i hi
      rw [show a.run.mem = a.mem from rfl, ← hc i] at this
      exact this, h.agrees.bcCount, h.agrees.keccakRows, h.agrees.blocksSize, h.agrees.blocks⟩⟩

/-- **More pages with no cell touched** change no cell of the image. -/
theorem imageOf_pages {y : WalkState GPow} (hP : y.1.pages ≤ P) (hc : ∀ i, y.1.pages * ProverAsm.Model.Execute.page ≤ i → y.1.cells i = .unwritten) (i : Nat) :
    (imageOf (pagedMem y P)).cell i = (imageOf (toExecution y).mem).cell i := by
  have hp : 0 < ProverAsm.Model.Execute.page := by decide
  have key : ∀ {α : Type} (f : ProverAsm.Model.Execute.Cell → α) (z : α), f .unwritten = z →
      (if i / ProverAsm.Model.Execute.page < P then f (y.1.cells i) else z) = if i / ProverAsm.Model.Execute.page < y.1.pages then f (y.1.cells i) else z :=
    fun f z hz ↦ by
      by_cases h : i / ProverAsm.Model.Execute.page < y.1.pages
      · rw [ite_eq_left h, ite_eq_left (h.trans_le hP)]
      · rw [ite_eq_right h, hc i ((Nat.le_div_iff_mul_le hp).1 (Nat.le_of_not_lt h)), hz, ite_self]
  have ext : ∀ {c c' : ProverAsm.Model.Witness.Columns.Cell}, c.word = c'.word → c.count = c'.count → c = c' := fun {c c'} h1 h2 ↦ by
    cases c; cases c'; cases h1; cases h2; rfl
  refine ext ?_ ?_
  · rw [imageOf_word, imageOf_word]
    exact key (·.word) 0 rfl
  · rw [imageOf_count, imageOf_count]
    exact key (·.count) 0 rfl

/-- **The build's rows from the serial run.** -/
theorem rows_of_serial (hv : ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (h : SerialRun x program m y es) (hp : Publishes program y es P a)
    {t : Execution x.prog} (hex : Exec.execute x.prog x.input x.adv = .ok t) (R : ReplayFacts x.prog x.input t)
    (hparts : ReplayParts x.prog x.input x.adv t R.steps) : RunRows x.prog t.memory R.steps a := by
  obtain ⟨hgood, henc, hwit, hmf, hctx, hexe⟩ := hsp.context hv
  obtain ⟨h1, h2, h3⟩ := prog_size hv hsp
  have hw : (program.decoded.witness.map (·.1)).Nodup := by rw [hwit]; exact hv.2.2.2.2
  obtain ⟨C, hC⟩ := ProverAsm.Model.Execute.ctxOf_ok ProverAsm.Model.Execute.gInj hgood henc program.decoded.witness
  obtain ⟨hP, hS, hmf'⟩ := ProverAsm.Model.Execute.planNew_rel ProverAsm.Model.Execute.gInj hgood henc hw hC
  have hex' := hexe.trans hex
  -- the parts, on the program's advice
  have hparts' : ReplayParts x.prog x.input ((program.decoded.compiled program.decoded.hints).advice program.decoded.witness) t R.steps := fun C' sm parts g1 g2 g3 ↦ by
    rw [hmf] at g2 g3
    exact hparts C' sm parts (hctx ▸ g1) g2 g3
  obtain ⟨hso, -⟩ := ProverAsm.Model.Segments.startMem_facts h.frame h.start
  have hrun : RunSteps GPow (onePlan program) x.prog 1 false (x.input.word0, x.input.word1) y es :=
    ProverAsm.Model.Segments.runSteps_of_walk h3 h.start hso.1 h.walk h.rows 1
  have hbc : bcCounts program y = Array.ofFn fun i : Fin (onePlan program).prog.size ↦ y.2.1.bytecodeCount i :=
    Array.ext (by simp [h1]) fun i _ _ ↦ by simp
  have hcnt : a.counts = runCounts (onePlan program).prog.size y := by
    have e : (bcCounts program y).foldl max 0 = ((List.range program.decoded.prog.length).map y.2.1.bytecodeCount).foldl max 0 := by
      rw [← Array.foldl_toList]
      congr 1
      exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
    rw [hp.counts, e]
    unfold runCounts
    rw [h1]
    omega
  have hprog : a.prog = (onePlan program).prog.map Op.toTables := by
    rw [hp.prog]
    exact Array.ext (by simp [h1]) fun i _ _ ↦ by simp [show (onePlan program).prog = program.decoded.prog.toArray from rfl]
  -- the rows with the tables of `stepsTables`
  obtain ⟨r, -, -⟩ := runRows_of_run (a := { a with trace := stepsTables es, mem := imageOf (toExecution y).mem }) hv.1 hC hP hS hmf' (fun i hi _ ↦ henc.ops i hi) hex' R hparts' hrun rfl rfl
    (hp.bytecodeCount.trans hbc) hcnt hprog hp.blocks
  -- the recorded tables are those
  have htr : a.trace = stepsTables es := by
    have hlen : (toExecution y).mem.len = 2 ^ t.logMemorySize := by
      exact r.agrees.memLen
    obtain ⟨⟨m', -, hes⟩, -⟩ := hrun.ends hv.1 hC hP hS hmf' hex'
    obtain ⟨k1, k2⟩ := run_small hv.1 hC hP hS hmf' hex' hrun
    obtain ⟨g1, g2⟩ := cells_of_run hv.1 hC hP hS hmf' hex' R hparts' hrun
    rw [hp.trace, hlen, h2, (ProverAsm.Model.Trace.record_zero es x.prog.logSize t.logMemorySize g1 g2 k1 fun i ↦ List.countP_le_length.trans_lt k2).1]
    rfl
  -- a page more changes no cell
  obtain ⟨-, -, -, -, -, σ, hσ, -⟩ := hrun.ends hv.1 hC hP hS hmf' hex'
  have hcell : ∀ i, a.mem.cell i = (imageOf (toExecution y).mem).cell i := fun i ↦ by
    rw [hp.mem]
    exact imageOf_pages hp.pages (fun j hj ↦ ProverAsm.Model.Segments.walk_clean h.walk hso.1 j (hσ.1.mem.pages.trans hj)) i
  have hr : a = { ({ a with trace := stepsTables es, mem := imageOf (toExecution y).mem } : BuildArgs) with mem := a.mem } := by rw [← htr]
  rw [hr]
  exact r.changeMem (by rw [hp.mem]; rfl) hcell

end

end ProverAsm.Contract.Prove

#guard_axioms ProverAsm.Contract.Prove.span_small
#guard_axioms ProverAsm.Contract.Prove.rows_of_serial
